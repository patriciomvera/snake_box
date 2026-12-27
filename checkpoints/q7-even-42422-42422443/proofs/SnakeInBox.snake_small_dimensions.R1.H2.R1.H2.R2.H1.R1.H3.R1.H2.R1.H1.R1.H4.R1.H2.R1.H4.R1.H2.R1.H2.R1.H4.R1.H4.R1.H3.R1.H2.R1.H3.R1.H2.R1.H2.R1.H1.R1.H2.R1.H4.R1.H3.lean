import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s25175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 8265123215508996046876) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076883) (lf 747687704472633380) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 9002956945263654748180) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885902347) (lf 105564055535656) (lf 2885902347) (lf 2885902347)) (node (lf 11289668611578869858322) (lf 1117010363385823272) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241869853) (lf 945864779774967878) (lf 6241869853) (lf 6241869853)) (node (lf 8389615675) (lf 8707809048879858073636) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 864770297587630096) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 7896071250339426730030) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 738665109706276872) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 990889780731117618) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 1008892084880736284) (lf 1319055) (lf 1319055)) (node (lf 1646791) (lf 8265105225299742343240) (lf 1646791) (lf 1646791)) (node (lf 1941613) (lf 8707809033486695284744) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9003002010946742485066) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 94563637493800) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 135804116066455) (lf 1062972118612672548) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114419) (lf 8117315080136474017828) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 16443187365) (lf 7379517379178834346028) (lf 16443187365) (lf 16443187365)) (node (lf 138553499295962) (lf 990902975072010314) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792889672658419804) (lf 8707691956389057855526) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416458901) (lf 783705505637187600) (lf 12416458901) (lf 12416458901)) (node (lf 532543) (lf 1116992771199762486) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 8560199078488010473528) (lf 3293443) (lf 3293443))) (node (node (lf 4362346513) (lf 9297933718055750565916) (lf 4362346513) (lf 4362346513)) (node (lf 119860593516682) (lf 9298167939321234718810) (lf 119860593516682) (lf 119860593516682)) (node (lf 9298240007368016167084) (lf 7748371182666264117268) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260743))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (node (lf 15906218149) (lf 900819985864507432) (lf 15906218149) (lf 15906218149)) (node (lf 103972048137830297584173128) (lf 1044926379995160614) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16577880247) (lf 801730899531415588) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 1135009371618508858) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 8855301941074556616748) (lf 135802102669479) (lf 135802102669479)) (node (lf 70925010313305) (lf 120952655151192) (lf 70925010313305) (lf 70925010313305)) (node (lf 1153060609204256988) (lf 9003056034351061729318) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550643867) (lf 8043645186436697161744) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 9298276008120105762874) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 828737102253850632) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391773) (lf 1044950569250865212) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 7084387479601361141788) (lf 1351843) (lf 1351843)) (node (lf 16174932169) (lf 122604674023432) (lf 16174932169) (lf 16174932169)) (node (lf 16040943791) (lf 7305712375291212873748) (lf 16040943791) (lf 16040943791)) (lf 3293523))) (node (node (node (lf 1122313) (lf 774708756574732316) (lf 1122313) (lf 1122313)) (node (lf 11745468561) (lf 109956800512040) (lf 11745468561) (lf 11745468561)) (node (lf 138003542139035) (lf 1004411580903374904) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554745) (lf 1044925280483246116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 6420169578360718196752) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 1008900880974118956) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 6124985639985762959368) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 1044932977064640562) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682645) (lf 9150548910053085855760) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 8855401031261475225664) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664621465800) (lf 1098953083654209544) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162411) (lf 990900775847395398) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120682653817520134) (lf 9298023790048298139676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618231379) (lf 1004411578487455764) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 891794094777925652) (lf 16175177961) (lf 16175177961)) (lf 3408225)))) (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 8855446047466539712540) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 1004411579561197604) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 1098959680724205588) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 123156241842216) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 1135030259721961512) (lf 12550856883) (lf 12550856883)) (node (lf 53332555767837) (lf 990900776048754758) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 1062939679261392932) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237127) (lf 1008885487810969616) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 981880382318870574) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 738665111585325064) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 9003001997752602951730) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 6420241642551826022428) (lf 1269903) (lf 1269903)) (node (lf 1908937) (lf 9298167929425630068808) (lf 1908937) (lf 1908937)) (node (lf 7584194661) (lf 1062924286098604040) (lf 7584194661) (lf 7584194661)) (node (lf 3277117) (lf 1044950569250914386) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 3020251173) (lf 1080958476085461032) (lf 3020251173) (lf 3020251173)) (node (lf 1108007568553853078) (lf 1004400584578973734) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114405) (lf 6789167521225479897124) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301985295) (lf 95668451049518) (lf 5301985295) (lf 5301985295)) (node (lf 134152768077988) (lf 9150404810258172526636) (lf 134152768077988) (lf 134152768077988)) (node (lf 138553297944732) (lf 1044957722653294666) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792886373586534460) (lf 1044926379994873894) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87970997764232) (lf 9150368766067990708240) (lf 87970997764232) (lf 87970997764232)) (node (lf 1581247) (lf 864793388674187322) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 7453250292487068925960) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 990893079266000952) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 783712102706954268) (lf 10805813393) (lf 10805813393)) (node (lf 761931) (lf 122605479125012) (lf 761931) (lf 761931)) (node (lf 1135039063399366828) (lf 9002749779680795328532) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424585))) (node (node (node (lf 4764852231) (lf 783715955024183312) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810471) (lf 864793387331960872) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 1098969576328912934) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 828752495416639524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319057) (lf 981890282822516800) (lf 1319057) (lf 1319057)) (node (lf 7010591510958326464662) (lf 900814489111822380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517664) (lf 129749620613208) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 974959) (lf 8560118005998136262698) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 9298023783451228373008) (lf 12550627467) (lf 12550627467)) (node (lf 1638532) (lf 8855337980866691924032) (lf 1638532) (lf 1638532)) (node (lf 66527500509225) (lf 828737104132898824) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 129749620555836) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 8264979100320919928860) (lf 1351717) (lf 1351717)) (node (lf 16174932113) (lf 1062924286098661384) (lf 16174932113) (lf 16174932113)) (node (lf 8855513644349823500462) (lf 8117369114535909539860) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424599))) (node (node (node (lf 79791760605864921497911300) (lf 864776894657355804) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174669969) (lf 1117002666804314152) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675162) (lf 1044936275599810616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 7748524313849688014884) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243008891726479364) (lf 7379400270195359711248) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711688377) (lf 8265105209906579554348) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 7305577260705321746440) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 891810588660383794) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 120957017759898) (lf 9298167898639304491024) (lf 120957017759898) (lf 120957017759898)) (node (lf 1035945575865450695) (lf 9150566950839874437184) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7315742763) (lf 8117459179931387346952) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 8560280150977884684358) (lf 3326251) (lf 3326251))) (node (node (lf 819750800901554310) (lf 9298059818845317169180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438020456222141603906) (lf 1004418175557320724) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974505) (lf 1062930883168141332) (lf 1974505) (lf 1974505)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3178869) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 9298239962830412316700) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327403610133) (lf 1004418176631062564) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 6272640672762163413028) (lf 2007157) (lf 2007157))) (node (node (lf 1946296331) (lf 837764099630121004) (lf 1946296331) (lf 1946296331)) (node (lf 8929061901273685835922) (lf 6862972516317008347180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369941) (lf 1062972120894373958) (lf 8389369941) (lf 8389369941)) (node (lf 16846119099) (lf 8707908128071660404772) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 7084324422609508073488) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 1135002771931168814) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241445) (lf 9002749773083725561864) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 101160975827000) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 7379472334386467536924) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 1008926169741606996) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 8707908112678497615880) (lf 8389500973) (lf 8389500973)) (node (lf 3440961) (lf 1044956066809086040) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 7315234859) (lf 837765192095219752) (lf 7315234859) (lf 7315234859)) (node (lf 66526426882133) (lf 891817740720455718) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 765702102512386084) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 134152767963284) (lf 837764094328520748) (lf 134152767963284) (lf 134152767963284)) (node (lf 778331) (lf 1099000918181838922) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 8707755006783841157158) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101165808386184) (lf 7084387473004291375120) (lf 101165808386184) (lf 101165808386184)) (node (lf 11806492703664705601592) (lf 9298023806540972556346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 801715504489578504) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 8560280143281303289912) (lf 3490065) (lf 3490065))) (node (node (lf 1581217) (lf 9297942725255005323292) (lf 1581217) (lf 1581217)) (node (lf 12322920488879339945998) (lf 74773166522376) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 747678907909849108) (lf 7584211023) (lf 7584211023)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 864770297789153296) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 1135009369000722472) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357961290) (lf 105014769680426) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528305946681) (lf 8560118002699601379364) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 1135012670153392192) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 9150485875051465343020) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 1062972122370768988) (lf 17248821469) (lf 17248821469)) (node (lf 2105583) (lf 1062942977796046890) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 9298086833846011674640) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 9150512907644345892928) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 9002839845076273135624) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227941) (lf 1099005860212703292) (lf 3227941) (lf 3227941))) (node (node (lf 10773348921001831055364) (lf 7379562406379015110684) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079569) (lf 860278798225293332) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323242088) (lf 7305739396888977145876) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277145))) (node (node (node (lf 13490004103) (lf 1080953531236483100) (lf 13490004103) (lf 13490004103)) (node (lf 16174817425) (lf 119852807913512) (lf 16174817425) (lf 16174817425)) (node (lf 53332555817045) (lf 122609103093820) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284664) (lf 9002902910864219226148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981046450943836164) (lf 8043483056850111528976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 8855446056262632734764) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 8117233999950018412552) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 7748542335944778924082) (lf 8658067553) (lf 8658067553))) (node (node (lf 270351) (lf 774704900767809564) (lf 270351) (lf 270351)) (node (lf 1035945575865442438) (lf 9150666030031676768320) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726091) (lf 7748542312855034740744) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 945866978328461386) (lf 3506479) (lf 3506479))) (node (node (lf 31338833174565) (lf 981870486714220572) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361377491) (lf 990873288258060308) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 8707754996888236507156) (lf 7852679219) (lf 7852679219)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3342709) (lf 1204357) (lf 1204357)) (node (lf 102816082649227) (lf 837764092583575592) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587207) (lf 990882084351082532) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724918087124272316500) (lf 7305658340891777351716) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3020136465) (lf 981879287706239020) (lf 3020136465) (lf 3020136465)) (node (lf 12013838485) (lf 8264925065921484406828) (lf 12013838485) (lf 12013838485)) (node (lf 139103322218715) (lf 1004418179181199434) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366109) (lf 828753594928267302) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10134659209) (lf 9150359758868735950864) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311917) (lf 864791189650931766) (lf 68723839311917) (lf 68723839311917)) (node (lf 2007269) (lf 7453232278088559411208) (lf 2007269) (lf 2007269)) (node (lf 3187075) (lf 1098979471933276216) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627507527822) (lf 8043555121041219354652) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 1135030259721961556) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 6789140490831622602772) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 1099008059235991640) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 7315365933) (lf 981880382318559272) (lf 7315365933) (lf 7315365933)) (node (lf 53332287332425) (lf 105014501244966) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 801730897652367396) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1008906383028650038) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 7600923344060025405484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 1044950569250971730) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975724) (lf 1044926379995103270) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3959644179) (lf 7379562399781945344016) (lf 3959644179) (lf 3959644179)) (node (lf 12953526433) (lf 8855446063959214129210) (lf 12953526433) (lf 12953526433)) (node (lf 1908841) (lf 801715506368626696) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 990900775847247932) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 8043600157037493141532) (lf 303139) (lf 303139)) (node (lf 13893197967) (lf 945830694914506760) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 6789167512429386874900) (lf 16175194343) (lf 16175194343)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 16040452239) (lf 1080969471201902632) (lf 16040452239) (lf 16040452239)) (node (lf 138003542139091) (lf 1004411580500721714) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950812216) (lf 909817289648865316) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013707411) (lf 1080987066810892384) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 8043708252224643252268) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 1099005860212703327) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 1062942977796276266) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 1116971880478834704) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 1116998268757901376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 74772696760328) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162407) (lf 8707773038774536716358) (lf 3162407) (lf 3162407))) (node (node (lf 1026915284114751620) (lf 8043645193033766928412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131956429406352) (lf 801722101760671764) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200706664) (lf 8117396136133673811988) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3473755))) (node (node (node (lf 900799099506311300) (lf 95668450738216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281660560) (lf 138546787287080) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241869909) (lf 127556167467068) (lf 6241869909) (lf 6241869909)) (node (lf 2056315) (lf 8560199067492894195748) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 9297861653864642740240) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 9298276000423524368428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 945853784188928050) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 864776894657396764) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 1008916274136907848) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 8707773004689676255240) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 1044946171204403274) (lf 3277107) (lf 3277107))) (node (node (lf 57728185999399) (lf 1134992876326518812) (lf 57728185999399) (lf 57728185999399)) (node (lf 119861130453138) (lf 1062972117538930708) (lf 119861130453138) (lf 119861130453138)) (node (lf 8255332403) (lf 8707773011286746021908) (lf 8255332403) (lf 8255332403)) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 8855419025868775440412) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327403610195) (lf 105014366797860) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 990873288056700948) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 109962102112296) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 1008926169741606952) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605853) (lf 1004418178912763974) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 9002956954059747770404) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659603) (lf 900799095143464976) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078634) (lf 900815588623450158) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258149) (lf 7305649318299359805448) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 1044932977064869938) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 1080949679992406044) (lf 1564833) (lf 1564833)) (node (lf 13490512009) (lf 9150548940839411433544) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930667) (lf 9002956938666584981512) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391803) (lf 8707908148962381332554) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 963864884028997672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951430) (lf 1098968476817285156) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549875) (lf 8560036937906308562980) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973575) (lf 837765199141748782) (lf 1140973575) (lf 1140973575)) (node (lf 16443187349) (lf 819749695819005996) (lf 16443187349) (lf 16443187349)) (node (lf 123160135155868) (lf 1004423676739420234) (lf 123160135155868) (lf 123160135155868)) (node (lf 114852675792889672658419772) (lf 9002839861568947552294) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416360585) (lf 7895990169053459496976) (lf 12416360585) (lf 12416360585)) (node (lf 516155) (lf 9150593966940080570422) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 8707773031077955321912) (lf 3326211) (lf 3326211))) (node (node (lf 6509830161) (lf 6862972507520915324956) (lf 6509830161) (lf 6509830161)) (node (lf 128656686538890) (lf 9298276025712291807322) (lf 128656686538890) (lf 128656686538890)) (node (lf 1080994218402152620) (lf 738671708655091732) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3293511))) (node (node (node (lf 1105927) (lf 734172510832263184) (lf 1105927) (lf 1105927)) (node (lf 129753983303844) (lf 1008906378532012072) (lf 129753983303844) (lf 129753983303844)) (node (lf 12691792317210438565960) (lf 1062954526560845862) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577781975) (lf 8117369123332002562084) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 927847087293972544) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 9150449846254446313516) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555800609) (lf 122610311200856) (lf 53332555800609) (lf 53332555800609)) (node (lf 1056891) (lf 801734198066298922) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 8265006115321614434320) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 900825484228100160) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 7305739390291907379208) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 1098993765584617532) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 7379535384781250838556) (lf 1368227) (lf 1368227)) (node (lf 13893181585) (lf 990866691188293640) (lf 13893181585) (lf 13893181585)) (node (lf 16040911055) (lf 7453286327881157722132) (lf 16040911055) (lf 16040911055)) (lf 3342675))) (node (node (node (lf 22541129293831) (lf 783715955829489692) (lf 22541129293831) (lf 22541129293831)) (node (lf 16174669997) (lf 963880277192015912) (lf 16174669997) (lf 16174669997)) (node (lf 138003407790235) (lf 105015709204536) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 1062939679261163556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 6715317483540607893520) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 1080958476085788716) (lf 136902151184567) (lf 136902151184567)) (node (lf 942115) (lf 6567707497755597504520) (lf 942115) (lf 942115)) (node (lf 2023615) (lf 1098976173398392882) (lf 2023615) (lf 2023615))) (node (node (lf 87971467575444) (lf 9298122862643030704144) (lf 87971467575444) (lf 87971467575444)) (node (lf 127008023060679) (lf 9150548936441364922432) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621449416) (lf 7453376393276635529224) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244331) (lf 1044943972181147718) (lf 3244331) (lf 3244331))) (node (node (lf 100617059360903) (lf 8265042150715703230492) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834460741651) (lf 909808494965243924) (lf 47834460741651) (lf 47834460741651)) (node (lf 17248952557) (lf 909808493555843092) (lf 17248952557) (lf 17248952557)) (lf 3440993)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 90067113590792198824411146) (lf 9150593952646429409308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 64327135158293) (lf 909817291058266148) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 8707908119275567382548) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 131952334995496) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 1117024657037197352) (lf 12282388627) (lf 12282388627)) (node (lf 8389402717) (lf 1004423676470984774) (lf 8389402717) (lf 8389402717)) (node (lf 16980598971) (lf 1098968476817227812) (lf 16980598971) (lf 16980598971))) (node (node (lf 1499287) (lf 1080943082922639376) (lf 1499287) (lf 1499287)) (node (lf 35738222026797) (lf 1008901980485746734) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 8117306057544056471560) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 8707908135768241799218) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564827) (lf 6715389547731715719196) (lf 1564827) (lf 1564827)) (node (lf 1646729) (lf 9298276015816687157320) (lf 1646729) (lf 1646729)) (node (lf 8389533805) (lf 1098953083654438920) (lf 8389533805) (lf 8389533805)) (node (lf 3350935) (lf 8707854110164899299410) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 59926403964965) (lf 1116987273641295912) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798001593970114710) (lf 860288695038050342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 765702100633337892) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956871) (lf 981880387217866798) (lf 9731956871) (lf 9731956871)) (node (lf 134152768077972) (lf 9297978762848117375020) (lf 134152768077972) (lf 134152768077972)) (node (lf 138553499295900) (lf 1062960569982378058) (lf 138553499295900) (lf 138553499295900)) (node (lf 139105067245805) (lf 7453376409769309945894) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101165808402580) (lf 9297942718657935556624) (lf 101165808402580) (lf 101165808402580)) (node (lf 1564859) (lf 8265006138411358617658) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 8117333079141820743688) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 1044936275599753272) (lf 3326217) (lf 3326217))) (node (node (lf 12953329821) (lf 8264925057125391384604) (lf 12953329821) (lf 12953329821)) (node (lf 893003) (lf 666607518017028104) (lf 893003) (lf 893003)) (node (lf 1957999) (lf 6789149498030877360148) (lf 1957999) (lf 1957999)) (lf 3539273))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 900822184887795752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 1099000915765919782) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 7453313358275015016484) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1008911880586788928) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7896107278036934131756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 134153237332056) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 8707691958588081111082) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 9150485859658302554128) (lf 14698111115) (lf 14698111115)) (node (lf 15302459524) (lf 9150485886046581620800) (lf 15302459524) (lf 15302459524)) (node (lf 108807751488355205487820872) (lf 8117396129536604045320) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 134148203937852) (lf 3490079) (lf 3490079))) (node (node (lf 10773096719422698307588) (lf 8855274910680699322396) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16175079625) (lf 1062972116733624328) (lf 16175079625) (lf 16175079625)) (node (lf 1974385) (lf 8560090972305744085012) (lf 1974385) (lf 1974385)) (lf 3490135))) (node (node (node (lf 9740205152082650513412) (lf 864780749122306076) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953428113) (lf 1135017065582231592) (lf 12953428113) (lf 12953428113)) (node (lf 9224371956933029609626) (lf 1062972119954849848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 891802892078989348) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981046450943836164) (lf 7600761199080276983824) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2039993) (lf 9150548925446248644652) (lf 2039993) (lf 2039993)) (node (lf 1990885) (lf 7453151213295266594824) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 8117459203021131530290) (lf 2105473) (lf 2105473))) (node (node (lf 120956816408724) (lf 9150666003643397701648) (lf 120956816408724) (lf 120956816408724)) (node (lf 963883583378350214) (lf 8855446067257749012544) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7181262891) (lf 8560181037701221892104) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 8707908146763358076998) (lf 3359023) (lf 3359023))) (node (node (lf 1035927981531652258) (lf 9150512887853136592924) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102157552558725185994768402) (lf 105013293285396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105585) (lf 1098959680723976212) (lf 2105585) (lf 2105585)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 9298275991627431346204) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045589) (lf 105014367027236) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306159701) (lf 6567788577942053109796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 139275) (lf 864785697394393132) (lf 139275) (lf 139275)) (node (lf 12416606373) (lf 7084333445201925619756) (lf 12416606373) (lf 12416606373)) (node (lf 6241820701) (lf 1098987168514957382) (lf 6241820701) (lf 6241820701)) (node (lf 9298289549712696230074) (lf 9003056033251550101540) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 7379472327789397770256) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 8264979114614571089974) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 6272640657369000624136) (lf 16443613413) (lf 16443613413)) (node (lf 17248821441) (lf 990893079265771576) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826967) (lf 7600833263271384809500) (lf 1826967) (lf 1826967)) (node (lf 6107553867) (lf 1117012562409111636) (lf 6107553867) (lf 6107553867)) (node (lf 110016824881924623630630956) (lf 9003056017858387312648) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473729) (lf 1098999263142838360) (lf 3473729) (lf 3473729)))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 4094009381) (lf 900815587817930792) (lf 4094009381) (lf 4094009381)) (node (lf 53332287348809) (lf 1004411579695415334) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 8117333094534983532580) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 1135002774548742190) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 8264979109117012951084) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 115461539430482) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 7748542329347709157414) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 837748701165731856) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 9298059835337991585850) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 7305712368694143107080) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 8707854095871248138296) (lf 3522833) (lf 3522833))) (node (node (lf 1843361) (lf 6863008536317934354460) (lf 1843361) (lf 1843361)) (node (lf 12322920488879339913230) (lf 891787499385962504) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 8560036929110215540756) (lf 7584210991) (lf 7584210991)) (lf 3408207))) (node (node (node (lf 13355786375) (lf 927831143100301328) (lf 13355786375) (lf 13355786375)) (node (lf 16040452267) (lf 900825483422728232) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961242) (lf 93464864423978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 8707691955289546227748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 82814444134824463330082835) (lf 109956800512035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 9298059827641410191404) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304993) (lf 1099000919389798492) (lf 15101304993) (lf 15101304993)) (node (lf 2105567) (lf 8707755008982864412714) (lf 2105567) (lf 2105567))) (node (node (lf 6241394717) (lf 963849490866536464) (lf 6241394717) (lf 6241394717)) (node (lf 47834058006599) (lf 963875879145603136) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803303) (lf 891787497708158984) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 909835982286176326) (lf 3260709) (lf 3260709))) (node (node (lf 10773348923200854310916) (lf 7600923335263932383260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131956429406408) (lf 1004393986301149204) (lf 131956429406408) (lf 131956429406408)) (node (lf 1657386792662171752) (lf 7453313349478921994260) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3293529))) (node (node (node (lf 9731907717) (lf 1116982328255512604) (lf 9731907717) (lf 9731907717)) (node (lf 105564794618000) (lf 123151745450024) (lf 105564794618000) (lf 105564794618000)) (node (lf 6510321755) (lf 12818513980) (lf 6510321755) (lf 6510321755)) (node (lf 1121531563521933496) (lf 7748542328248197529636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1243039678521843716) (lf 8264843985735028801552) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 94905178124558541550665754) (lf 9150593961442522431532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 8559955857719852957704) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 909824987169898546) (lf 8658067521) (lf 8658067521))) (node (node (lf 516129) (lf 783712100156768284) (lf 516129) (lf 516129)) (node (lf 1646665) (lf 9298239982621621616704) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 909801897425715208) (lf 15906726059) (lf 15906726059)) (node (lf 3522863) (lf 8117513259410799607882) (lf 3522863) (lf 3522863))) (node (node (lf 22542605918217) (lf 1008892084881096732) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953375891) (lf 1004423673115541524) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896979) (lf 9002902902068126203924) (lf 7986896979) (lf 7986896979)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 864785690750451752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 65426780905495) (lf 1004423674189283364) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936101522781798484) (lf 7453232293481722200100) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 237585) (lf 1008900885470511148) (lf 237585) (lf 237585)) (node (lf 16443138213) (lf 9150368781461153497132) (lf 16443138213) (lf 16443138213)) (node (lf 123709890977949) (lf 111063492919370) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329366077) (lf 828753596807315494) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416376981) (lf 7084333429808762830864) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311901) (lf 8855301946572114755638) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876133) (lf 747672310840082440) (lf 1876133) (lf 1876133)) (node (lf 3195139) (lf 891813887195267128) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 8264916049926136627228) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 1135043453861691476) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104396091565) (lf 738671706776043540) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162439) (lf 8707908158857985982556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 11611234469) (lf 1008901980485435432) (lf 11611234469) (lf 11611234469)) (node (lf 66526963769429) (lf 122606687289382) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 7305712384087305895972) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973577) (lf 1080963977066709046) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 864785692092792876) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 1062972121699680338) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975708) (lf 1098969576328855590) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389979) (lf 7600923328666862616592) (lf 6107389979) (lf 6107389979)) (node (lf 17248559289) (lf 9150593969139103825978) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642343) (lf 8117369107938839773192) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 1044943972181000252) (lf 3293461) (lf 3293461))) (node (node (lf 319523) (lf 8264961085922410414108) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 1004418174752014344) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 765693304540315668) (lf 16175194319) (lf 16175194319)) (lf 3162451))) (node (node (node (lf 13355901063) (lf 1080953530431176720) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 1116998268757737512) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439131) (lf 105015306551346) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445145505848) (lf 945846087204700196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161191059) (lf 1135039058432458864) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 8265069181109560524844) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 1099008059235991647) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 8707854088174666743850) (lf 2056415) (lf 2056415))) (node (node (lf 6241624093) (lf 1134986279256752144) (lf 6241624093) (lf 6241624093)) (node (lf 98531217821732469624815622) (lf 1135012667535818816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 990866690986704904) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211559) (lf 9002920943954426413126) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 8265006121918684200988) (lf 1368103) (lf 1368103)) (node (lf 1080987069697294480) (lf 801722103908155412) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194349) (lf 8560117993903508357140) (lf 16175194349) (lf 16175194349)) (lf 3490139))) (node (node (node (lf 1138699) (lf 95662008287272) (lf 1138699) (lf 1138699)) (node (lf 131954281644176) (lf 981902372551442472) (lf 131954281644176) (lf 131954281644176)) (node (lf 68725718605909) (lf 129757338239036) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 9002920925262728740900) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 774698303698042896) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 819750795330633774) (lf 138001260109995) (lf 138001260109995)) (node (lf 1089999768121016482) (lf 6272631650169745866760) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 8657969249) (lf 8117513246216660074546) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 900805692213231644) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57730333745161) (lf 1080973869248577608) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250155) (lf 9002920909869565952008) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 1062960569982320714) (lf 3326259) (lf 3326259))) (node (node (lf 57727112241161) (lf 8265105201110486532124) (lf 57727112241161) (lf 57727112241161)) (node (lf 133055269986450) (lf 1098983322371915796) (lf 133055269986450) (lf 133055269986450)) (node (lf 7718199347) (lf 9002920916466635718676) (lf 7718199347) (lf 7718199347)) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 10920940888539839889416) (lf 9150566931048665137180) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 48933972369429) (lf 122606552842276) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 1044916484390453268) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 113260637044776) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 1080987063388209192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510321749) (lf 108858027212870) (lf 6510321749) (lf 6510321749)) (node (lf 16980599027) (lf 990882084149723172) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 79170474672144) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 927837186387722286) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 7453223270889304653832) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 1098976173398622258) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 1116978477548240924) (lf 1826977) (lf 1826977)) (node (lf 15638012103) (lf 8855446071655795523656) (lf 15638012103) (lf 15638012103)) (node (lf 7584194667) (lf 990866690986934280) (lf 7584194667) (lf 7584194667)) (node (lf 3506491) (lf 9003056054142271029322) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 981879282806915112) (lf 1417261) (lf 1417261)) (node (lf 999917328870719638) (lf 860280998456541222) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028069) (lf 8707610890496253411364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154255887) (lf 864786796906020910) (lf 3154255887) (lf 3154255887)) (node (lf 16443023509) (lf 7896026213243641315372) (lf 16443023509) (lf 16443023509)) (node (lf 1135030266232520860) (lf 1044946177043005514) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 891803990382575654) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416458889) (lf 8264925050528321617936) (lf 12416458889) (lf 12416458889)) (node (lf 516151) (lf 9298276005921082507318) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 6789167505832317108232) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 945857082723811384) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 7084333436405832597532) (lf 6510092321) (lf 6510092321)) (node (lf 128657491845258) (lf 9150666047623862812768) (lf 128657491845258) (lf 128657491845258)) (node (lf 1135039063399415980) (lf 8560027921910960783380) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 89619861667856) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1080963973643681832) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987498056) (lf 1062972118746890278) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577781943) (lf 8560090981101837107236) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187983) (lf 105564055699520) (lf 1187983) (lf 1187983)) (node (lf 100617327796375) (lf 9298023798844391161900) (lf 100617327796375) (lf 100617327796375)) (node (lf 70925010313249) (lf 127550328922200) (lf 70925010313249) (lf 70925010313249)) (node (lf 1056879) (lf 7453313361573549899818) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 8855301925681393827856) (lf 12550627475) (lf 12550627475)) (node (lf 15369576581) (lf 7896107289032050409536) (lf 15369576581) (lf 15369576581)) (node (lf 66528037642281) (lf 7453313342881852227592) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 120952453791804) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 7600896313666168111132) (lf 1400995) (lf 1400995)) (node (lf 16175079631) (lf 1004423672310235144) (lf 16175079631) (lf 16175079631)) (node (lf 16040911023) (lf 7748434233061047418900) (lf 16040911023) (lf 16040911023)) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 819744752848519196) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953444497) (lf 1008916274136809512) (lf 12953444497) (lf 12953444497)) (node (lf 9224371956933029675210) (lf 122607895248952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 1098968476816998436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 6862891436130552741904) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 1116987273641623596) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 6789068426640514777096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 7453376416366379712562) (lf 1958111) (lf 1958111))) (node (node (lf 990879889489084564) (lf 8855446040869469945872) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118210990497927) (lf 8265123235300205346880) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 7748524298456525225992) (lf 1925227) (lf 1925227)) (node (lf 3260715) (lf 1062958370959065158) (lf 3260715) (lf 3260715))) (node (node (lf 127005875364007) (lf 8855337961075482624028) (lf 127005875364007) (lf 127005875364007)) (node (lf 63228026200147) (lf 1004413777510744084) (lf 63228026200147) (lf 63228026200147)) (node (lf 1974509) (lf 81369766526996) (lf 1974509) (lf 1974509)) (lf 3473761)))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 9298167905236374257692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672078421) (lf 1004413778584485924) (lf 64327672078421) (lf 64327672078421)) (node (lf 16309182643) (lf 9003056024455457079316) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 136350381572136) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 1135039055815114792) (lf 16308953267) (lf 16308953267)) (node (lf 6510321693) (lf 1044943972181205062) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 8560280132286187012132) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 1116971880478474256) (lf 1761431) (lf 1761431)) (node (lf 35738222026781) (lf 1080959575597416494) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 9003056040948131495986) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 6862963500321660567580) (lf 1826971) (lf 1826971)) (node (lf 15638012041) (lf 9298239990318203011150) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 8560280116893024223240) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375425) (lf 8707908153360427843666) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 4094009387) (lf 1135001672419213352) (lf 4094009387) (lf 4094009387)) (node (lf 53332287348821) (lf 1004403883113906214) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982863588) (lf 7305676355290286866468) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745239183) (lf 1008901984982138926) (lf 11745239183) (lf 11745239183)) (node (lf 1098979476094877844) (lf 7084387488397454164012) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1826911) (lf 1062972121162809418) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 891803991590617126) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101165137297544) (lf 7084369458605781860368) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564855) (lf 8855301948771138011194) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 8560054936911655288840) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 1062950674377670712) (lf 3375377) (lf 3375377))) (node (node (lf 15100813469) (lf 8855220867485170778140) (lf 15100813469) (lf 15100813469)) (node (lf 893021) (lf 1004384089891045384) (lf 893021) (lf 893021)) (node (lf 7584211051) (lf 7453232284685629177876) (lf 7584211051) (lf 7584211051)) (lf 3162443))) (node (node (node (lf 9597689991) (lf 864770297587589136) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 102260219002920) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626206978123) (lf 891806191083634730) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077785) (lf 828752497295687716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422724115) (lf 1080969474624847936) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 8265042159511796252716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 1044956066809110620) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 93464394432554) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 9298059812248247402512) (lf 14698373275) (lf 14698373275)) (node (lf 15302459524) (lf 9298059838636526469184) (lf 15302459524) (lf 15302459524)) (node (lf 108807456308923179341512744) (lf 8560117987306438590472) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 1044956066809086012) (lf 3178789) (lf 3178789))) (node (node (lf 10773348923201055662114) (lf 9150422815860589019164) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15101141137) (lf 1098953083654496264) (lf 15101141137) (lf 15101141137)) (node (lf 62129856946281) (lf 9002812830075578630164) (lf 62129856946281) (lf 62129856946281)) (lf 3178841))) (node (node (node (lf 9740205152083120300036) (lf 864776894858919964) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16174817453) (lf 113255335444520) (lf 16174817453) (lf 16174817453)) (node (lf 9224371956382669815962) (lf 108858027065404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 8560181053094384680996) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1243039678521843730) (lf 702640712344371216) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 16711688377) (lf 9298122878036193493036) (lf 16711688377) (lf 16711688377)) (node (lf 1876131) (lf 7748299118475156291592) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 8560181060790966075442) (lf 8658067577) (lf 8658067577))) (node (node (lf 120957017759892) (lf 9298239956233342550032) (lf 120957017759892) (lf 120957017759892)) (node (lf 1035941177416278150) (lf 9150593972437638709312) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235)) (node (lf 3440943) (lf 9003056051943247773766) (lf 3440943) (lf 3440943))) (node (node (lf 1035923583015338118) (lf 9298086840443081441308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438002440724053245970) (lf 81370236518420) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 891794095985967124) (lf 1990771) (lf 1990771)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 783720896249823272) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726248130400632852) (lf 90166329540644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 6789149506826970382372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 237579) (lf 927836092177694764) (lf 237579) (lf 237579)) (node (lf 12416606357) (lf 7379481350381815316524) (lf 12416606357) (lf 12416606357)) (node (lf 68725718556701) (lf 1099000917913403462) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 9003074047650059616292) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 8264916043329066860560) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 9297996782744185028662) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 6789149491433807593480) (lf 1941733) (lf 1941733)) (node (lf 9482761497348356702400) (lf 1044936275599523896) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564815) (lf 774704903452196892) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 1080987063388209236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 9003074032256896827400) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506497) (lf 1062977062656868440) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 927837185984806952) (lf 59927477723173) (lf 59927477723173)) (node (lf 66526963769431) (lf 945860936248999974) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 8560054952304818077732) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 837769597188259894) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 9150422824656682041388) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 115455096979538) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 8560199068592405823526) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 9150422809263519252496) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 9298086856935755857978) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 7453286321284087955464) (lf 15503777959) (lf 15503777959)) (node (lf 3391763) (lf 8707908139066776682552) (lf 3391763) (lf 3391763))) (node (node (lf 12953329809) (lf 7084369465202851627036) (lf 12953329809) (lf 12953329809)) (node (lf 13893198023) (lf 909801897895477256) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 9002758786880050085908) (lf 7449731119) (lf 7449731119)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 89619862028304) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 105558753935400) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357895706) (lf 1044928579018416170) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943320) (lf 9002839860469435924516) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10134659219) (lf 1008919577168183374) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 927836086876094508) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821409) (lf 1062977062656868447) (lf 17248821409) (lf 17248821409)) (node (lf 2105535) (lf 8560199070791429079082) (lf 2105535) (lf 2105535))) (node (node (lf 4093878293) (lf 1008885487811330064) (lf 4093878293) (lf 4093878293)) (node (lf 98531217821735768226848834) (lf 981890277923520576) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915977) (lf 909801896486076424) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 8117477228414757322822) (lf 3309861) (lf 3309861))) (node (node (lf 11611185285) (lf 864776895999770652) (lf 11611185285) (lf 11611185285)) (node (lf 123159128375440) (lf 765693306889125908) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200723052) (lf 7748461254658811691028) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3359067))) (node (node (node (lf 13490004101) (lf 94568939094056) (lf 13490004101) (lf 13490004101)) (node (lf 131954281660588) (lf 131948912214056) (lf 131954281660588) (lf 131954281660588)) (node (lf 68725987057755) (lf 6376063036) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315186360) (lf 909817290588504100) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 8855139796094808195088) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 9298167914032467279916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 8707529810309797806088) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 8560199075189475590194) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 819740897712603164) (lf 221207) (lf 221207)) (node (lf 57730333745223) (lf 9298276011418640646208) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 8117477194329896861704) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 8560235117180634153034) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241189) (lf 1080949679992766492) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605092909203) (lf 1044916484390510612) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896947) (lf 909808494495481876) (lf 7986896947) (lf 7986896947)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 8633913991695816810658) (lf 900814488306286632) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 103367511432038939215151126) (lf 1044925280483532836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936103172250566740) (lf 7748380198661611896868) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 368657) (lf 1080958479508570156) (lf 368657) (lf 368657)) (node (lf 16443138197) (lf 6863008545114027376684) (lf 16443138197) (lf 16443138197)) (node (lf 139103053766813) (lf 111057050468426) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 8117396146029278461990) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416376969) (lf 7379481334988652527632) (lf 12416376969) (lf 12416376969)) (node (lf 68723570745373) (lf 9298023804341949300790) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 8117315064743311228936) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 909828285704781880) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 8855211860285916020764) (lf 4362346525) (lf 4362346525)) (node (lf 129207314768011) (lf 9150666042126304673878) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104127590573) (lf 7305649324896429572116) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211591) (lf 9003074085033454960744) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 15906218155) (lf 1135002771930857512) (lf 15906218155) (lf 15906218155)) (node (lf 66526426865737) (lf 1004423674323501094) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 7453286336677250744356) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731785) (lf 864793393975787578) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 7896071249239915102252) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 1153060609606910172) (lf 8560280133385698639910) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361555) (lf 864770298930003984) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 9298167921729048674362) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454243881) (lf 8560090965708674318344) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326229) (lf 1098989367538040892) (lf 3326229) (lf 3326229))) (node (node (lf 352291) (lf 9150404801462079504412) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 105012487979016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 9002776801278559600660) (lf 16175194287) (lf 16175194287)) (lf 3195219))) (node (node (node (lf 13356032135) (lf 1134996725959720976) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1135012667535654952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 1004423675128807474) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955257345633878072) (lf 90165859549220) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013723795) (lf 702640709391581200) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 9150512896649229615148) (lf 1515703) (lf 1515703)) (node (lf 876647) (lf 1099008066416705644) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 8707908131370195288106) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 8265105194513416765456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 8043744292016778559552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 1044909887320457224) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309863) (lf 945864779305205830) (lf 3309863) (lf 3309863))) (node (node (lf 30239724216359) (lf 8855301932278463594524) (lf 30239724216359) (lf 30239724216359)) (node (lf 131956429357200) (lf 122605479100436) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194345) (lf 8707691946493453205524) (lf 16175194345) (lf 16175194345)) (lf 3318163))) (node (node (node (lf 352267) (lf 100066497314856) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 1008923970718318632) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 909835982755938374) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 945846087607533604) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286293) (lf 783705503087001616) (lf 1286293) (lf 1286293)) (node (lf 138001260109979) (lf 7379562416274619760686) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 6567779555349635563528) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 8560235103986494619698) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 85767544438812) (lf 1319067) (lf 1319067)) (node (lf 1477229061188665352) (lf 1117002666804412488) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 15772246187) (lf 945830694444744712) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 1098989367538155594) (lf 3359031) (lf 3359031))) (node (node (lf 31338833158153) (lf 8855401011470265925660) (lf 31338833158153) (lf 31338833158153)) (node (lf 133055538421906) (lf 1099000914557960212) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577896691) (lf 8560235087493820203028) (lf 16577896691) (lf 16577896691)) (lf 3244397))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 10920940896786378440712) (lf 9298140883638609985564) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327672045651) (lf 891802892548751396) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 1062930883168370708) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 10939433000) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 1117015860944044072) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057749) (lf 122608834773062) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 1044925280483475492) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237139) (lf 963849490866176016) (lf 1237139) (lf 1237139)) (node (lf 1126004372998013082) (lf 963865983540953134) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693605) (lf 7748371176069194350600) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 8560280139982768406578) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 1134992876326158364) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 9150593976835685220424) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 1044909887320686600) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244349) (lf 990907372917162066) (lf 3244349) (lf 3244349)))) (node (node (node (lf 729663413244969092) (lf 3506553) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 33538124898341) (lf 1008900880973791272) (lf 33538124898341) (lf 33538124898341)) (node (lf 1108007568553951382) (lf 860285396503117862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 9002758795676143108132) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301739535) (lf 900815593925050414) (lf 5301739535) (lf 5301739535)) (node (lf 101167016476820) (lf 8264961094718503436332) (lf 101167016476820) (lf 101167016476820)) (node (lf 1135030266232520860) (lf 1044946171204460618) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 91265371176998) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 828750302433935496) (lf 8855220860888101011472) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516143) (lf 7379562422871689527354) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 765686707470549000) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 8560235107285029503032) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 7379481341585722294300) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212746) (lf 9298276037806919712880) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1135037413930598572) (lf 8707601874500905631764) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375433))) (node (node (node (lf 4764803079) (lf 774708755769425936) (lf 4764803079) (lf 4764803079)) (node (lf 25841409253391) (lf 1135007169977434152) (lf 25841409253391) (lf 25841409253391)) (node (lf 12691900407449987481672) (lf 1098983323579875366) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16577650871) (lf 9002812838871671652388) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187977) (lf 963875884313002048) (lf 1187977) (lf 1187977)) (node (lf 135801968418983) (lf 7600959372857044434988) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695256) (lf 129755190755416) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007727) (lf 828755795830571050) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 9150449830861283524624) (lf 14698111123) (lf 14698111123)) (node (lf 1867976) (lf 8265042170506912530496) (lf 1867976) (lf 1867976)) (node (lf 62129453998121) (lf 7748461248061741924360) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 127550328864828) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 837755298235498524) (lf 1466531) (lf 1466531)) (node (lf 15101190289) (lf 1044909887320743944) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 801722103438393364) (lf 16040714415) (lf 16040714415)) (lf 3408215))) (node (node (node (lf 9740205138888510980100) (lf 837759151358033948) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174817455) (lf 1080973869248479272) (lf 16174817455) (lf 16174817455)) (node (lf 8191345281055680184474) (lf 1004423675531460664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283577) (lf 7453376408669798318116) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 7084252365015470014480) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 1135001672419541036) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 666607515668217864) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 7748524321546269409330) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489084564) (lf 9150593946049359642640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007083520135) (lf 8855419045659984740416) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315742795) (lf 891787498916200456) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 1098987168514900038) (lf 3309867) (lf 3309867))) (node (node (lf 127005338427527) (lf 9150485866255372320796) (lf 127005338427527) (lf 127005338427527)) (node (lf 63228026216531) (lf 945837291984273428) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952553) (lf 1044916484390223892) (lf 17248952553) (lf 17248952553)) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (node (lf 90068884532266470469812234) (lf 9150666010240467468316) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076821) (lf 945846088077295652) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 9003074038853966594068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 909820593553129611) (lf 783720904101576748) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16308986035) (lf 1135043453861691432) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 1062958370959122502) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 8707854084876131860516) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 1134986279256391696) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 1116988373153251374) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908965) (lf 8707601867903835865096) (lf 1908965) (lf 1908965)) (node (lf 17248952545) (lf 9003074055346641010738) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 7084324429206577840156) (lf 1237135) (lf 1237135)) (node (lf 15638012041) (lf 1117010363385823316) (lf 15638012041) (lf 15638012041)) (node (lf 7584194605) (lf 8707854069482969071624) (lf 7584194605) (lf 7584194605)) (node (lf 3408193) (lf 9003056058540317540434) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 819750793317302312) (lf 59927477723179) (lf 59927477723179)) (node (lf 48934106603593) (lf 105014501015590) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 7748398213060121411620) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 11745222795) (lf 11745222795)) (node (lf 134152365310100) (lf 7379535393577343860780) (lf 134152365310100) (lf 134152365310100)) (node (lf 794719) (lf 1098989367538212938) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 8560181054193896308774) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101165808402568) (lf 9150404794865009737744) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564847) (lf 9150449853951027707962) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 8707628889501600137224) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 1098979471933505592) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 9150368772665060474908) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 738665112055087112) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 7748380189865518874644) (lf 7584211047) (lf 7584211047)) (lf 3244363))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 1008908577555300392) (lf 11745452199) (lf 11745452199)) (node (lf 51133398212635) (lf 1004411579963850794) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077753) (lf 8117396144929766834212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 1116998271643877440) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 8855337969871575646252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450662432) (lf 1044957723861254236) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105591) (lf 990885382684377130) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 8043708236831480463376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1867908) (lf 7896134310629814681664) (lf 1867908) (lf 1867908)) (node (lf 108807751456828358694338600) (lf 8707691939896383438856) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 1062977062656868412) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 9297996768450533867548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16174882961) (lf 738671709124853780) (lf 16174882961) (lf 16174882961)) (node (lf 70926084186217) (lf 828743699323617300) (lf 70926084186217) (lf 70926084186217)) (lf 3211609))) (node (node (node (lf 9731907719) (lf 927831143905607708) (lf 9731907719) (lf 9731907719)) (node (lf 16174653585) (lf 117653516222504) (lf 16174653585) (lf 16174653585)) (node (lf 1810525) (lf 122608834625596) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 8707755005684329529380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243039678052057092) (lf 7895909104260166680592) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 666607517547266056) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 9002902918560800620594) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 9298275985030361579536) (lf 270359) (lf 270359)) (node (lf 1035945575462789254) (lf 9298167925027583557696) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16846266603) (lf 9002902895471056437256) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 9003074066341757288518) (lf 3457327) (lf 3457327))) (node (node (lf 1035927981061849222) (lf 963856087936303132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020455122562727954) (lf 122605479329812) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 8560181044298291658772) (lf 7852679251) (lf 7852679251)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 819749693805658152) (lf 129205167038635) (lf 129205167038635)) (node (lf 1761367) (lf 122606553071652) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 747687702123823140) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 139269) (lf 963864889196724268) (lf 139269) (lf 139269)) (node (lf 16443187379) (lf 783720898799976492) (lf 16443187379) (lf 16443187379)) (node (lf 8389369885) (lf 945866978798223434) (lf 8389369885) (lf 8389369885)) (node (lf 68727732019261) (lf 8560054953404329705510) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429905047) (lf 8855211853688846254096) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 7379562420672666271798) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676901) (lf 747672308961034248) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 1062950674377441336) (lf 3162371) (lf 3162371))) (node (node (lf 1826959) (lf 7895981168451274506268) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 1117015860944044116) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127639725) (lf 6567779561946705330196) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 1099005860212703320) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 95663149137960) (lf 7315234853) (lf 7315234853)) (node (lf 66526426882121) (lf 1004418176765280294) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130803) (lf 8707628904894762926116) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 864791194952532022) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 7379562415175108132908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 1004423677276291154) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 945847187119161382) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 9297996761853464100880) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 1135009369000935482) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 7748434226463977652232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 9003074058645175894072) (lf 3178773) (lf 3178773))) (node (node (lf 15101075617) (lf 819740899725983772) (lf 15101075617) (lf 15101075617)) (node (lf 16040714443) (lf 1004413776705437704) (lf 16040714443) (lf 16040714443)) (node (lf 16175194347) (lf 6567806583544469602324) (lf 16175194347) (lf 16175194347)) (lf 3490127))) (node (node (node (lf 13355835527) (lf 981874338628845584) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 1008911876090232872) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439179) (lf 1062972119015325738) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 891802890870947876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 1080983768276009050) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 7896134299634698403884) (lf 66524279136297) (lf 66524279136297)) (node (lf 1153045214564941984) (lf 1062977070374420584) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 990885382684606506) (lf 2056439) (lf 2056439))) (node (node (lf 6241361941) (lf 1080943082922999824) (lf 6241361941) (lf 6241361941)) (node (lf 98530627489893313900199942) (lf 1008911876090396736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 945830694041911304) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 8560199086184591867974) (lf 3326245) (lf 3326245))) (node (node (lf 15369347237) (lf 7896071240443822080028) (lf 15369347237) (lf 15369347237)) (node (lf 131955221397648) (lf 1004396185324437524) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200723048) (lf 828743701202665492) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3391835))) (node (node (node (lf 13490069641) (lf 95660598951971) (lf 13490069641) (lf 13490069641)) (node (lf 131953073684624) (lf 136347495596072) (lf 131953073684624) (lf 131953073684624)) (node (lf 53332555816989) (lf 122610311200828) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410180968632) (lf 8117477209723059650596) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1220755) (lf 9150287701274697891856) (lf 1220755) (lf 1220755)) (node (lf 94905178124557991190806554) (lf 9150666019036560490540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925283) (lf 9002677715489687502856) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 9002920932959310135346) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 837755296490520604) (lf 221199) (lf 221199)) (node (lf 48933166964745) (lf 963880277192114248) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 8560199052099731406856) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 990902974870650954) (lf 3227955) (lf 3227955))) (node (node (lf 31338833174537) (lf 1116978477548601372) (lf 31338833174537) (lf 31338833174537)) (node (lf 133055538446547) (lf 1062930883168428052) (lf 133055538446547) (lf 133055538446547)) (node (lf 8255332435) (lf 8560199058696801173524) (lf 8255332435) (lf 8255332435)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 927836086473162792) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215052822) (lf 1062939679261450276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 747687704002871332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 368669) (lf 1135001675037114412) (lf 368669) (lf 368669)) (node (lf 12416491669) (lf 7084369473998944649260) (lf 12416491669) (lf 12416491669)) (node (lf 139103322218653) (lf 122609103208522) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 8560118003799113007142) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805747849) (lf 7600842263873569800208) (lf 10805747849) (lf 10805747849)) (node (lf 11658900734477227884572) (lf 9150485880549023481910) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 8117477220718175928376) (lf 3285391) (lf 3285391))) (node (node (lf 6509830173) (lf 9150359765465805717532) (lf 6509830173) (lf 6509830173)) (node (lf 128657491869899) (lf 9298276023513268551766) (lf 128657491869899) (lf 128657491869899)) (node (lf 1135039063399416036) (lf 7453223277486374420500) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227975))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 130303739125925) (lf 837769590141796392) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769417) (lf 1044940128051331110) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880279) (lf 7748434241857140441124) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 1008908582051905594) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 8265006130714777223212) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 120959097602136) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 8707908129171172032550) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537361547) (lf 7896071233846752313360) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 9298239979323086733370) (lf 581699) (lf 581699)) (node (lf 66527500755017) (lf 9002812823478508863496) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375389) (lf 115454627168316) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 9297978754052024352796) (lf 417827) (lf 417827)) (node (lf 15101190345) (lf 74773166751752) (lf 15101190345) (lf 15101190345)) (node (lf 16040943823) (lf 6789203541226405904404) (lf 16040943823) (lf 16040943823)) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 89620666974236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953444525) (lf 927851479636181032) (lf 12953444525) (lf 12953444525)) (node (lf 121510733373595) (lf 1062972119552196658) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 990882084149493796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 6346382602065745772560) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 963864884029325356) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 6051198663690790535176) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 828760193877082162) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 8855401004873196158992) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 8265105220901695832128) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 1062924286098374664) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424553) (lf 8560235114981610897478) (lf 3424553) (lf 3424553))) (node (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 891794096455729172) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 9002839851673342902292) (lf 1974511) (lf 1974511)) (lf 3375457))) (node (node (node (lf 614411) (lf 102265520603176) (lf 614411) (lf 614411)) (node (lf 63225878470707) (lf 1080981565829988392) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369947) (lf 1004413780866187334) (lf 8389369947) (lf 8389369947)) (node (lf 8389615707) (lf 8560235096289913225252) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220741) (lf 819734300642836496) (lf 1220741) (lf 1220741)) (node (lf 138001260044443) (lf 864786791604420654) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 9002956961756329164850) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 963856087935942684) (lf 1319063) (lf 1319063)) (node (lf 1477237858288345096) (lf 1135017065582329928) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 9224444023324234301610) (lf 8560235080896750436360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 8560280153176907939914) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999397) (lf 9150548916650155622428) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970954113170) (lf 860278799299035172) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846332147) (lf 8707809040083765051412) (lf 16846332147) (lf 16846332147)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p25175 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41f668b815519c141ee020834ea0f3036c1fe50778522009c10c8149060d41d602881eea0e712e425d83f6a0e314cc29786e8a0df08441814285837e0a12836c1a7024d41ae1888317165d41a606d83faa0cf1a2c18250018e06400219ec7070679419628f80470a9e01ac831c7f90e531f743944fa58dc61b847d2506182160b3a7e5c32903620cf23b5cfcb0ed5417e052824c860f0cac183505d86561a2c183505b8afa023411050598b8a170427d4fff837a3ffa82bc6d70d9a19d282ac6ef0d49414e0868426a0a305f40c38128a09f06f4041820ea09b05f40c3812ea097033c01a840b1fca41267ee80ee8e771f7439d473d8f161cf2823c04103b1256629a8958a08b142c295902483cf1b7436c81e704b9410e21d84caa0830ca438981b7067940fe2d98327014a092a81ec6f3066540ee25786fb099940e62838569037a01f4802820d1f8a1d32335c4bd09760dc2331c6630cd61ba281bc41101dd1dd6041820c826320ac3ba412d825a05fc098503581ca0ffa15bc325056d403e190900e83db070c02e825703d940ce15d8958a063050c09f83a0a05f1e34816c83b0ed51d064198740a05706c4814c10d025d409e7e587b0a04b1a1c34284faa047070c0f6495983862562810c3290679407e28686690ab94076344849d0d79406e09b8454a03316cc2eb50178b6607741265015895e069480784cd20271e543f3c7e90fcd404619282d3201f069419b500d821606c4170812ea0130cac34790018b6e1ba21a5c4b906561a44374416d807e0d2a0b5c16b02fa05b27fec50303a13fe6291804b06b53fce0d7812e9fe301a47f7c74f0e4f20b4393471d846a074a0e7c1cf0a1e3caa38cc04700d5073e0e78d490e3a145479687191fc30eac78e47bf82a211243cdc69509511d862f283d68eb302e413b46778d161ba2339c6770d9e19ca38ec02f20011c6638e84e90e320cfc78d83b507451c6638e81cf1a9213f4274851b0a2a3934796820107461c6411b8fa28e331d3438c879b1ffa0ed41bc8f1a8e3f08047d1471d839e3524015808d1d8e3fe40de8023003a146479784fd09ce146c28a8e4d1e5a08042b48fa30e9a1c643f683ad1e521c7479283430bde139428f8f1b07023fba38ec4eb1fe9073e0e7838b1fd9073e28c8f2f09fa13b4274871d0a3639340dc851500763cb401387591bae00d47f887611d3614840e7874d0ea61c6438f87ed0f7e0d042b384e48ec31464797871d09da146c726803b004e3fc43ac8dd7006a145479681b909fa13a42738fe11fe607b476382450ad208ac0e9874d0ea61c6438f8761041a020c3dfc7bf1e393fc62f785f11e4a039476f46998d32104c30d4fe18a3639343ac8dd7006a146479781b909fa07443a687190fda1d4c38f803b0a2a3cb47f08ec70ad23fc478e834109ca147c8064ff189fa13a43dfc7bf07493f8638e84ed09ce3fc23acc71d09da1464797851b1c9a00ec01380cb0a2a3cb40dc84fd09d2036476f85f11fc2401c3a687190eea0a1c17790091d8e088c3ac824f1d351d6627485191e5e1c7428d8e4d09da00ec01380d91dbe032c0dc85f109fa14547968fe1200e1d3438c8775050e0bbc8048ec7044609143ac852103be012c806cf1b20170e0c1a450098a3639340dc85191e5e1c74276803b004e036476f85f1019613f428a8f2d1fc2401c3a687190eea0a1415980db1e4a1fb41a184e70ad2139429081ef1d35401e0dc823703993f8628d8e4d0e3a13b42738c6318ca07d474d81ed04aa3f82802c1b9006608dc0e950038372089c0e9471d9e22014474d81bb09fa146c72681f50a2a3cb438e823503991ff640d87fc839f06ec27e851b0a2a393479681f5039d400628d8e4c9fff01f4107471d80a23a6c0fa801509fa1c741b983488feb1a6c30d471d8e9e1c743fa874d0e321e6c0298f1b0a3e0cfc02183590a9a0ebc2e5838b018e0f5a7f0c4ed006e3f820e7c237039d3fce27684e703ea3fca7fec3af076a3c6c28f804706b13f86013811f01a91efe3df841308163ca422b8f248f7f1efc40a8fe10c361a647944ffb8c8e045c1664ff9846208a479685171c993fde06380789feb115c1fe4ff39d363fc612781ec9fdf0ed41b64fed802e0d227f5c01d002e01e27f4c11f023206627f3c40b019e03c27f2c50903a53f8e3238117084d3f8622484571e4a0d0c2f780cf07dd3f7e0788fdd8ea61ce640087389fb7197c33286e89fb31a242344fd78242046c0cc4fd58afa02341d14fd39bd60a846e740d78d1e0c0a06ac0d701aa06627e8c50f0a2a3a427e7c4bd0b8e0ef2360c22f1c651afe35f86cd0d813f3608582dd024d1e8e3ee87a29f9720ec40147ad90561eb27e4c7190f353f1e28d834e9f8b20ac3b04fc38a2a0d3a003c007000615a41064fc1821a06627dfc71f0f7d3ef628f83589f771c743fa4fb98a9e137c30b47798e3e1de23cec71d0f393ede28881d88eb720b43ad4fb58a1e3ece1c4834a9f6314641a74faf8bd2157a0ecc1c103b11dde41587588ec71ddc40d87629f5b14842a7472f8fca16a6405872e8b4b044408a8026822716a427485a4821f044c08780269f57042408380269f531a240a184689f4f029405f495980ba07ba19ac3210669254e4ac8955086a254a7d2c15f02c206627d1c1b9039d3e8601580310066337a7cfc1a50665) (q (ReplayFast.packedGroup 6 0x16d41d851158d1a0c14303c6070dd1092e2da824aa227153c888cfbb0e9d443e3ca87e7099d40fe816903ea21b1a3c183510b8dae109a884c68909321af2883c5810d794416073812aa2071c5c3a681d2a1bf0c6c86f5101891e1bc41ad50ff8fca20242d487df205a02942d99019064e07ec05f42f58d020bd287ec57304393f0625d8fc0a1f71bcc87cc3350d4e43de400878e81eb03ec07a8026a07b069481e50bba1761752875c6fd21d51cbe39784cea1eb02a41d950f3833a123c81e50f18d2211b2877c4ab08d543b608582cca19716c486550eba1a643a686285d4a1cf08dc76c50e58302063c09450e380a2408a870c515068d437e3798334a1bb050c23550db8b620ec286cc065017d435e29a836e88ab19fc22a50d5814e16c405f82010bad176636f84288ba7176436285d2a1a70674868c6fd0669433e3988794a19b1bfc19a503d8dfe40f2865c0a7076143262d480bea18f20242eb50c58f2e203a85dd061099d42d60278078a0ef028405f506f8b62175a832c35b20c31f9c406505f8f621cb2825c5b5049941162959074a02b02fc80a85d688a719fc2295043831e04ba81ec3350f2a1f9c1ad50398ed21cd2027c04d009e066281bc50b0ab9406e0bd87eea02b1ccc40750118a164242801c35f0851400633f881a9ffb029c05f4fe5838e41da7dcc5011f711f1e31887c69f7b0cb48304fa786f241927cfc1c3216921060169036907f1bdc82146998a0a1a6241ec5090fe920ee190901490730cac85d413b896204ea343c68720010c9e193905e90670cbc837483183864112416c321207920ae0dc904a904708dc81c47758ad61dd240dc4b12035205619f8fbc901700d47f247e98a12400a3eec1b91ff91f6e37f9010850306fc14041cb8372072a19bc321066d092e193824a841f06f4107420d837a08321cac341072913360d08fa686b712bc2664355867e0d5215cc33f06b5078619282b8837706ec0f041df8376077a126c327049907460dc81d0839b06e40e6420b837a082a0e9c1b903a50a1e0df8286850706fc141479986423e7a199c32106650cc6190833087db0d0c1f64357867e0d5a1acc33f06b10d7619f835c87d30d0c1f443eb86860faa22ac4b108a90ec625a83b088a312c422847978f321e5a3b9c7990ee51cce3cc873282f71fa40bd47438fd21d0a3dbc7e90f6d1e2e3f487da8e631fa439840138f16004a3abc78b0ead1cae3c5872a8ef71e2c3bd47218fba1c823e9c7dd0fa51f063ee87c09013202c40447b590161ed23b7c80b0edd1f1641187c48f93208c3e447a990461ea2069c83301a5200641988308faf20cc3eb478390661e0a3a5c83b0e951c8e41d87228fab20ec3ea47b190761ec23c0c83b0f011df641d877c8fe3200440a47d190021f423c4c8010f111ebe40d87ae8f0f206c3c347cf905a1f3a3a3c82b0e8d1c5e41587168f7720ac3dd46cb907e1b2a3f7c8410d951fb641e86ca8e9720e436544e58fde13923a3c7ed09c91cd63f884e482f71d2c0bd47238e8e05ea069c73501a5004e39180128e431c84009471b8e36004a38bc71700251c760dc85050e39430e01f834e85ef0c8c17b42f386460bca17ac32305e9114e2588452883b12cc20e441f8966107a1d9c4b507650fbe1a183ee899712bc26544c7895e131a264c4af099142a60d290a8a13f0cac84f4fd989723f6219ec329067941fe25b907ea0eb070c83a50538976414a833c32b20cd43061738fcaa06714d481950bf834640ea807c6ff201d413e2b5904e83cf02c40f350358c1a40d2802c50720093fe619f8ff881af0cac06b4fd18a363f427d4c49d1f510976197825c877b12f41de421b838a086a10fc1c5043d08760e2821c88cb12e423242cb865a0b2a167c32d059d0c26195830886070cac181430186560c020f7c1c303dd07ae0e181ea8443071411041e9838607a2215c4bb085510a625d8428884f12ec21342c9865a0b22166c32d05990a460e382908447071411144238976108a212c4bb0849135e25b84d688db12e42364469897211a2233c4b908cd11ae25c846aa1570b94855505b838a416a7f1c4bb1fc53fee1968ffaa17b00fc7d841ed8a6a07b23a4c74902f51d7e411875e8f971fa43e5477f90461dfa85dc211060142e60a08162a16f1cec40b50b580aa42b481150b3836604ba858c5950b3213ea1b8c05d0a6a0dc2857c1c70d161a1414850ad816202bc01350ab865a18f408582cca15312bc37f84caa14f0c34852c4890d05421e0869086a147070401c907509ce0762850c19d061a41ae09a815c8f8f1bdc259813b07c21f543eb883b10661f7c3e3904302de10723a2c19f0fd605743cc87448d070694835413b82761a0c1f08452a13f1a2c1814b5f887610c45af44cf895e133a84ec43b086229f284dc03b06993a9e6d881551d4d4266196810b0591425e3f188219046208284ac4af033e122426550939aba0554679508f833a2934539830d20d533c6847815b02aa33c2848c52b0ab9423e67381571ab5423628b824103b1411e28d9046a10b18348424ab5956a277c4e6830b133d422e09f8162a1131c0c2cd86b8a10f12ec32183630851421607283faa0d712bc37f84cb20260cd255ad06b15860c3455a5083896e06cc38284d6860b0cac182508182fa061c093507f8366135a3b4c78b0ed1) (ReplayFast.packedGroup 6 0x147c1bc804706b146162f780cf230a205c8f15185819e46123fac7f502aa205c39d8fe69fff15a41188ffea3c730bc8f185ef019e0fbc22483a523d73a248f4c3ab1ce947961bc8f64a0930aec0f74fdd8a3e0de42a74e7184023f7204ac0cf09fa00a404a8e951b2a08047ee8e94812b00a404a80cf1a22234e80287550e7603c40aa8d60812b033c27484fd0052005c1a19049075639ec1d18787075e39c428f8379008e0d6446987a50e7a004c04a80eaa093033c0148237040241247d1481586f220525bdc58b16f51f062738029002a47943e091e91f3a3a4c0678029200a1d5439d80f102aa3d428f4c0cf09fa00a42f78f951d0e06e411b91e310160fbc3aa875308921cec3f88fe70c361a640a8869509523e428f2ce0b1c1a36942f790050ea61fc441e8de68f831f041b7841723d247947ce51e9819e479474991e7a09240128f2c0cf0bde0fb48f1c7c30e7a03ba3e0c7c11cda3dac7b691e1846e20aa3e0c0cf083247841bb8d911b2634342f781b9046e0fb43e0880aa3c310641ef8b7723bf043421251dd880a100c70651db8dae1b3c8ebc62b0d71454632391508f0f13a427383b506da00741d1477983a60c7c3c387508503034414391d703a5000e00184db039a1d347e281310501000e14180030ef21d4c0e551d9806a0bc4066820f0eca3f143bc874d050e136c0e9507988ae41e2140c28305021384006820ea3af04c43a651d58eaa1cec07451d38f2e20a23bdc2870ef61cd24d9c9b303ba25da8e8c6f90cb220a43cb8336953b1be419b4a91953a2a440ee8a18a39f13a427a862ca39b0b441544b29862a2ca28e5c77703bd1fd620585ef0fe947261bc8718a38f147c2a651c58c020fea8e1c4f504454706277859ea37f034438b51bd8a2618b427a859ea3770cac19691b981b20a42590c2d3164146de195832d065e07a400f829109e207aa8cfc047233d46d60178379008e467c3ee51b38afa02341114c35a33e3e8a0eac1d5065a0cbc61a84e703d546c6888854ca35f15a43a351ad80320d3a8d5c4ef074530d661a81d49083033461c90b7108130e62808c38a3530ae426f83eca34f0fb48d2cfbf0f41444e28191130fb9467e7f7806aa1fb3fbc7d14c478a0219347d34c3f8f3a1c6a61cc5f1185d1f063e08754986b0cb4197834f184b00540f44bd18ab619b20eac1d517a230948bf8c3e986303f42514c25984a30d429c81d517a2064436a86e31872109c01f90bd0692311c33683810c9a100c6188b8f88322e3a612c1d517a230948614c278a3e0d52612c1d517a213ac83481910dc600fc1a48bff870210a20eacc2703aa2ffc01a8c250eaa1cec8cf80e8966f0c3418d8b36984b30940ea8bff006a074c27e850321fa30fa617c64d08221862612cc25185d468e1c48346a1fb039c0c8818321fa04a28d0c6010c59467e0aa8c2e984f033c0668c352332309a8cec03501dd466e2878346a3330cac196919781ca183414851958ae2167a87ec38921351ff63fe85928007000c002820f0ec60a1a612c1d517fe089411a82271849310e1698970985703f455a41d583aa411a612cc43184a2c56195832f21f9075658a8bd103aa1b7419586d50306062c846823b188630bc0b18c2502aa465c8ca8c2b05420a4c62386b9184e1a6c17889cea32f30bc62186dd06561b5419489c105e2309c14d8c470d721a6c4f05195985e1b7419586d5232e0b4c4bb82f1061e309c8ca8986a32f30bc36e832b0daa0cb44d982f1061e309c4df919585361ae258ac1d50dba0cac36a832d06520a9414f8299188e30ac6138c2f211a08ec62186b9184a1a6c1788b1514a20b4c598519385e215a47ff519186f2147c8c7c0470571463628c909aa31700d47eec0ef1fba07428c4c5fb01a20fb28c3c1d30c321fc43a951858e7603ba1c6c38d22f9460e28c918180760d3a8bfc50f218545f6287909aa2f717a413c51798c0241e28bbc191030604a28bac6d50dc619b28b9c3230d021d2a8b8c3f50855181e30586068d4f1a04353516f806a072a8b6c1b3021a135c3678428a2d718c421b8654a2d302a488b5167821a04a28b2c06b1fde07428b1c14d0d2211a28b0c70b0ce104f609f813d00e601bc01350cfa19e0cda179c1350d020bca0d6c1ad09ad457e0d184cea2bb18d408281e0a2b7123c53c515994260b5c4df51578b6217528aac63303c13cde79b8f350ca23e7279bc64d0ca63cda8a9c54315092bbe8a98aef08ee26828a9c475091e2662547c543151d41be2a2906ea2a3045c215514f827a058a06fc0e301be06628a6c58f0b162be28a5c3bd07a545261c59130a28f0e3c2b051458916123424289f88f1f0cac0a08198856f041415b47838f061e3a8a1c573043d43360d290cc8ac7050483345618ac2139c2b151418282405a880c19f22011e163c2815ca27f1ed43f2513d822e10a289dc10d08510ade31a82b68f0b1d0c3c25139821a400a89bc7210ecd44d63478217060d44561959114a26700dc0278026a26300ec1a4512f8a620dba896c10b025544ae0a68304a2531f243f151279012174a892c1a702d11f5e3eb87e0a247014401350178422417217ac13505e91dae2d990170ed61752890c13d027e009a17ac31505e9447e3009068858b0664162825c8f671f5c3d9511d8d9e1b5c35e511b8c7e1ba288cc393222f))) (q (q (ReplayFast.packedGroup 6 0x113e1bc91491759101e9068401830a0634200840717e605942274b8f897612f4290851f17a60dc45f0444f97fa32a436984b70dc22fbc336864d081a113c5cb847713ed101e5ee8401075232a46588b8f080e193464f4b8f8da61b8433644079962424c64c84071952327c8498c99171e2df41bd8375176e0e0c63f4b8f89760e045c78c7e8e5f1cbc05f4b93849e07a2227c4b917251136227844d203530ee25d84bd18760dc46434be5897612f4625837119292f76651920f07563342225cc3d06e2322a200d0bd21f206140c684b917e62f940b28be908962f744f8840117dd2f765f9815b17b9480e281803303a51fb641087eca1af3f243dd83ed07d6137c1c98354a16f12dc0c2818d097242f486b4fe78bde42dc7f34ccfa12e196a654d20319520eac667466b80a619aa905c6db0da612dc25c84a18d72128266bc38b02510e0e25d84bd00a60e0c1b54ccf99ae482c667920d241f1454861520d896e06140c684b921ad482e90183a91951482625d84b9097a0e841cf802309ea0ffa903c2e12041480e83e9202874f12e425e808d0afa0e9a902c3810699480e66b9201075632a2900c4b9097a0e841cf801723ff13a41a751fd897612e481a51fb897612e425e836906d613bc00e83a6a16f42dc30d424b8152092a8fcc19f23e20d6a8fbc193030a04a28fac6fd0b6206848f6d1ed066d47ce37d90bf23e341842eb51ef8dfa0cc28f6d0c70f25478687b86a4a1fb43f40365185802a139c1a65093897612e484950f98c0241ca86bc1630945424e06d83f8a0fb12e425e8571073d06b6382849f035911d64fc847513e137e6348814d060d34be379867f21f134ae02e90d6907f12bc2438615107e425c32c4d298e1219d233bc7030ced33c606f83fa99bf140461748178096077a40ac23710151e6e1148d2e8a8308cc6fc40f181e20fbc3dd873682a300ec01f815119ee150401d803f102915062f78345068e00ec01f854119cd1a6611981d28a83010401d803f19be1424014823303a61d4c3f883890c3233cc3268cee82a30d141a3803b008200a406781510f3617bc20585411a021efc39b87bb0d311efe0aa8fe68a83102c2f780cf068a00ec01481b90a1215043df8fe70e6e1ce439d87bb0ea6205c1f7880b0c36089411486950b4e15cc2b88d2b089634a23dfc541007600fc67845418a1206e420580cf068a00ec01f8029002e1efc4058225046608a42a0907d1fce424c69385e1228715cc2d1507d8bde0d141a387370e761eec40b83ef0c36112434a8113079612822a0c1b90f7e202c1148233044a14240e8840b0bde0d0c0fa907d1fce1cdc39d88170c36186434a85410b4e15943a3507d844a41f4693824f22851efe284840b0bde033c3df479b80761e6c2028d8a8f3700ec3cd8d93008234440a880cf068a0d1c1b98029002e0e046b7851f230a1d346b0823323c146166c58d6f083246128f0c50303a547762f285a2a30b3f243dd835507d60ebc1c987c11af537e60aa8fdf03a51f062b883a28f370d148d14151868a0d1c1c480cf068a0d1c1b9803b008200a400b80150f8217bc20581511a1a343c280879b0f7a1eec7dd88110702340c684851f0c9a363e30b87dd8b16152a3cdc5ef068a0d1c34cc3ed007601041c08d03083234220a8c40b0bde033c28487dd1b2240143a687550ea61eec39d87f107de3f9c34c861b089205443cd8d8c8fbb142420585ef019e37e48c28d8f0fba1efe3a687550ea61eec39d87f107de3f9c3df861a8fbb06e440587dd044a08a40fa8d2f1a42093c10f84ef204546160dc840b0bde033c0ab8fe70e6e1ce43dd875307de202c224844b045235e46978f3d8afa0e926fcc40b019e479a3e0c03b0f823652469d1111f451f06020803b1a22033c0148d8b080a234a1a2c03b008200fc01480170a3214541a2850f012a1f04202840b1b16005c01487c1080a102c745801700521f046fc840b080a3e626fcc01700521f042058df909fa46141008029046e3e8c3aa873b019e0eac01480e91e794616100802909fa08dc7d1874d1f92102c20284e9002e0e8c1d791e30f0e3d9a6fccf9d1d2640143aa873b019e00a47a880e982aa03a23e0c7c123ba38123e0c7c119ee20562018cee8f8313a427e88150f8237e46d48dfb040208dc1d18fa3075e1d347e491e3076a37ca6fcc4e909fa100c6d18df9080637d2738c4a10956050c2364df98746080411b8fa30e9a3f241d791e308060ed46f64d9d834e058a3e0cda71bf21f041d1874d075e3f248f183b51be120561d58e0f0806381a3e0c2011b3902560148017002a1f0404a8e7109fa20547078da7040217bc6ce87530fe218643268e069b3b3e8c1198de8902b13a427e84e7102a36a48c28d9d0f0e367e1d58d9ea30b17bc1d58d9f074a0e8c22483af23c61e847df83e90832368a40ac201046e3e8c3a68fc9102a0eac6fd83a3076a0ebc8f18df2902b20541d585ef040208dc7d187530fe220f46f148158bde080411b8fa30e9a1eec7e483a5074611241d783ef07d2002c20b836f102a29841bd8dec9ce333d466f8cf70bde40143a987f1107a339a04ac4fd09ce00a400b8015012a39c48c28d0f0fea34028c2c1b9230a1f0c39e87571fce027c4055185a3c217bc06783ed082e0dbc6b684191b1139c606784fd1ce213a427e9184a3c7) (ReplayFast.packedGroup 6 0x7ba617c6f717c930b602e9022982301646084c2ba3a6196a614c6330da52fbe5428bef14b130860858ff2982f1d743d18ff898230afc0f74c0d87560ec2604c1a517dd30163c8877f22b92ff650f8bfd14392f5e37a8bd697fb0d4c5114bf99f8a1dd23ccd0a920261e625f7c6ff221e1e625f4c64f1f312f9621f8be1999e133a5eec6330cb52f5e31985d10cb62f4e410880697971f9440485d0978312840344bbb8352058a5dbca290b222a325d6c01d043d09361a1824c9753102c7f342818bf60a025c9c03323cd1c7631f871c881311c4204454180661502369c6ed0da51fd628287f48f8f10d43e346198a4a18625c7c03503a119de1958676902b06e440a47bf80621efa56cc22f23252b5e05491188ef708c43bd471f805e1c7a41fc63f22e10bce18a82f29077067486f4775837a1dd2405c1b910151e6637f8798903300e47db47d78e0e43023dac4b91f511dee03e856904191dbe22b83a48e3b13e42d2802706ca10a2370c64722791b6e29285270dd11b4e21d883e8d9708446fc466b86b644fc1d9436b80b60daa30cc56d0a1613ea02bc0570331077e29081de8bef15f4046849d074916fe2df84fa8be71bfc41d45cf8b1a1bbc2ea454d814e16c41d941b7836e1c4c26b44c98116117c1d244ad8e0219b223ac1ab20411026216813b0fae13221ffc519217a064c0c2918102510e9e25b84bd17b90dc6170812a855b29bc21a8a72851700d47ef81d0850b11d44f9423f81f2039c66b4049809213ac8398519047e14549054049a302012425d84b90c1e0a148d683f8850b0a145dd840517810a160738fa1050a30442028c16850b0de428182010e321c9c3a785f2847f08fc669840b196d08fe2098409197901ee3d18754809314e407c804901ce47da024c38318de0e0c03d8049181101ee11f8193030a0a84152812a809301ec27885390a0601241428035046605548ea81d2850b12ec25c80cb019e0ffc2e7423f97ca0a141c1823e850b12ec25c85ef0be2173c81a8370847f14e407c823f18122f9428080e7006a0a14256864f03fe0744156875323fa1fc436585ce850b30cc0288be5047e30241458131050a07a401a8501049e313c61d8c2f10321d5c3f48c6e85171404408828b185e30ea145c53901f108fe5f2807b09ce00e40ec828b095a14e407c807b09ce0a4c1b880cd0be200e40ec8c6f187630e44088131050e08fc1788c4e851714e407c80e717ca1404168864f055647f42e783430bde102c30c8811051608fe1d3823f18fe0eac648428b8a3a313c1f3908d192101ee29c866b1866070c028854d06e247f42fb85cf095a1b4c60480f9007241d4871824505362f9432785ef05160a34280840b0c32204428d90471f8a009c27d822500f6084c2b2820d189d1b4e29c80f90a9a0dc48fe85cf0bee12b401a81ff0a0607443aa873b1876033c20280ee8d97102c30c454d8cd630cc02881930dc209f42a682cd03dd17de33585f686e312ec25e83708c1f146c83d45f384020742142c2b30576316406682848a3b14e407c851f0a4217cc28e80e703260614094854d85ba0e0c2a645f79866014482445f38a7217cc07c437198b20dc461445f38326061488245cf897612f461b83711905153683a8c32895b12ec25e8c6106e230b2250c7770e49113e39587a4880f01148b243e7837a13fc8d7424d81a217ec3bd42478b06152a07cd20101f1012607c8ca9080e01245fc824d048e424c65d424d897612f4290851f17f9091e1268503037212e425e82470aca0e7a126c3a7094200cc281874d1f461c7c0ff8bcb024631aa123c3430e8e17ec2f78c5f053a3372024c6d301f20e9c20384a11952183c36d871d00920dcc8fd844f17c1012625e84bb07222ea45c78be9048e2f4c1b88be100fa00cc25b84ad009208045d68249818e0e2c1ea4049868615a428181b91f461d343a78fc51f921d1c7dd820d0bee17cc2a685cd0b9e1b2c3b787b5049a45a40248358848f0d0c2b4807d0066140c0dc84bb095a12e425e81f51f461d343a78fc50e8e3eec10685f70be6153412382490b9e1b2c3da911715b20f9c56b471d874e072412146dba41203e2307c60f01f11b4e07c83a717ae183e25c84bd073e13a486144a1846e08a462b4407a0fa03e2200c23324050a0e098828281f310042038bef09422e4c30783ab01f22e4c60690b7195232c46389093193217bc27f869b0e3a1d4c3f8861b0806327a307c197080d15fe290804503f6077a0cbc03d1f8d03e6014802b0066065c60680f9176d065e1d58b9281f3146c0e090930dca1b6c0cb86d3096e063437084b907060a94823829904761ae4307808f0afe129427d80f9224614da5c9cb9319591c7e281871e972701fc1a09093197632a45c9829f052a308462f81b90066480c068874d0e2e30140918bca980b12ec25e8047008a2ff6648837118892e4e8498cbb1952064c3708c6b17fa0a9414e8c7b18420b3462f81b90a0600cc90180d10bf60a043a6871705e204c40218c57050a0ad45c98c4497fb1b6c36984b709721ae407e84a489432fbc2038ca90db61b4c0c2818d0dc208942508c7b04663084152829f19ba31ac33790210c9e0a641828c2a894308e411b8bef080e100460286db0da612dc25c82a509412fbe907840697bb031c1ea4b97834a1bfc19b90132151)) (q (ReplayFast.packedGroup 6 0x419a947ca53143a0c5c4bd528da5164342521ca5714860b545435289834a4a22853cfbd214d4a260cf897897df4a245f7528ba18a48e2558cabb132a0c345585289a51248cc4c05289a46643ac52b4d1d9a3a342c0fa8d8c99e31b9c3728cf0a50f06d419e4ea383fa07cc751528583ee389a93fd27f045a33ea941c515216d4a061168e10a4ff08a4689508f9d1a07ec7104a71a11e29c42398a729d2f14bc74b8257036a09d2036c02f00da3fbe7f781caa4fb20ac6bf527b9cf207ec70d52799c4a07ec7484e19808a011c70c527785b20b5c54f4e2385620aec1574e15805e019c7f781d29a3f140c7ce4cf99c2a34546868cf903f233fa68acd1503fe07c468f4d159a2a353270ace15040607dc0fe8e229c2b3a7c70a81fb1ca13a7e10081f31d3d49d629790229a2b07d468a5267a1ce3afc7589266a4e703340678d36a11f25f48478a54a1cf07cc8734d139a5a07d468952718bde186a937d26f1aba34040fa8d16a4df49bc73081fb1c2d49be0f982011d5149b61518128a4d71494934c50b0abd2f2e44488811796222a933c2011fe12e062188b80a27f352472681f31d35429e5228a8a95e3295c4c0830d149d221e4438889111a10ec44388891102217c853887e95832b042f98af094fb44fc21b843f14f94996534909d14c1498e74d8f2b03f63522930c2af18af0c1c62b4bd794862a1c5eb8a84a4bf189c256525d94d2298421d8a649d2f095c13a81eb05b60cf2708ce9703f608047084e979c6a07cc74b525b8a063b761148edc8f371e6c68750e7808a3fc2115c22b21cd496628384ff1d0d495e36886df24513fc60178ff103a149567d5812e9d63011c0228eb0a4a70a5c35c52138c1a484a036c02f00d92cae59589da9387270c4e88ab706222c9a927c6d90da21ae461b924ea4a31b6436886bca49f188c2df524d8df647c2595cb2b06222afa925cb4f155f430c09649c393860c5c1868aae9387264418589c2a4932db45af8b56a48f1b64251904d08d92e565ca8a08a48b08dc7304ed19da208a473152438dce1b9406f83f8a483150c2eb523f96e2163c561523d8db21b4415086baa4771bf419b4b3994120c3459c52398dfa1752555caab20c341842e95237a21e403a91ac1c70b7d48ce37d90baa46312344ee522f8d760a8c0b5522d834a272637f84cf202643324dcc9b913920c2c4cd522b8da21b7c313866ea453189c3385227a18a43424dcc317061a2aca4dbc9b708e226e287cd09f21f2419a5cac49317294896912830f06362722912cb3d061a283262bcc570521486614882ae8b8b17145a0862324312d0636c86d10d7230dc3119058939b2d04187831b13992d06509830d1681488e4728948a4431b4426b8499243f15d41db839e9efb0eac7be41bb809606ea472c8e511ce0c54498428f8db21b4431186bb051e128a472c30f0636239290ec56d0b3d486e0d284cea43315b490bc59d09f5485640086a097c31bdc318843517c1484e07283fca0db03f4836521181fa0ac2891c28922460c12335c6f10cd50d861b0805ea41b44440e6428d8c460a341544c578dce1b9406e8c56a41713cc27b85c8a3f7276c595831516dd2cd61868b34a3cf0c3c4e151d78dee1be45b540ab8156017a8e5c047008a3ab2501c48d08e6280a8d7c57704452d965ab847d16c946b62968368969f139c5a7519396e6277418a8b2ca2e339ac68483791d0d45967b08f9106f23612895c62321112d8e2908eac96bb2d8c895843708622d0a5a2c43f086a2d125a7c4e90b912c062ba83a28d5306743544ad796022d3c56b8b5ca2bb005400b80b682f318c41a98179083d44fe5438433150144f68308aaaa2572d2c2178b5896c72d8c5a2843d16a5049e7d58127004d448e0c382cca233005c10f51178aee0872882c7b70f29424e1a99093099d43f6292855ea12744fc87a412781ee049a7f3c2dd1fcd20b60ce831b105a474c84947b589e213d42e443f187e21ed2147c28f225543e60a4821e849b06fc12650f786be108a86fc1c3038e0b2a86ec6d90da21ae2860c5250ab942de2b685a28b7f170c2df50a9851e0c12849c6ed0c2a19627e3cfc7211b2b2c568843115911aa624986f50c2a162c18d86a921ee0cca83ec2a10d7141ee0e3860d09f541ce14682cca0930b545ee501b82160b947f94fe7851a43b27efcfdf15e610cc5754fdf887e10dc5744fc79f8e10dc2178ae49f8f2b7c21e8aea9f53150c2a48a2899bb050c1fe4cd78c2a1a92667c19f11cd31ee2148c7b08451cfe8b9873e997b033c1454cbb8636266a658c54906fd327e24e90dc99331bdc2674c9581362642648c2891ff5321e36886df0cd91d163a2835a9907011c8c88c7f889e01a25ebc54317ad305e60b881689971bc424384ca8f33123c18d879898f704441fe4c718512419a232c46b08ca051c1fd4bcb8a8606945e54c6f8df6133a635c47916c92aae37d84c68767262c18d8aaa82f305e41d94bcb887e2f2a630c51f22252f2e37d8bcb099d317e2458ae698b300bc87e4c5781c20662627cd91075635da0a2c14d028a0ff2625c02f0e3e0de40238ff0988b045c16747fda3961d3232ec43d0c2a19723a8c7fd0ea12fe65fc874c902f148c40b41e18efa078261dc31b105930e601a8fa2986f1b6436891d696370b5c58d4a4594b20b545224c3380b2) (ReplayFast.packedGroup 6 0x8f48a14b918df647e20bbc17707612e0e7cb83791ecd25de187897694bb292c4bd830d14a529264bc8a5d062a2922508c30f14212e0691291fa96fb1bec3788b7296f32e245a3831b13c52dde2a385d296bf06bc07e813d02c52cae5e986548feb00c43fa47c788e21f1a591c6f523ad1a16342912a963f19048394b178b6a43d2589c507200d2b5e3208fe695471a2464f4a7d8c8e311241fc53518591866088883e889b12c422642c5865e0b122e4c5c90c322e1c2168b8294e3171c2dd82749377493463743bb877626ec16b82d9162d28fe53e926494073cac72681f51d3526ee58f82d3169526de4db81ff03f2387a4dbce8703e23ae2296c52d09f5269611b8e28910f07e40ff8e208ed73a7479881f51c9d1b9694e8ed08c33172421d8b808b932de45be843516ed170e55181dd152d081e103875f0f21167676e8e9086bf0d7c370452580763f0a262c481091a2e42036c0c700d9130628b81d880db177c036422b84564a5a0b8ce1924f101b6292806d04c20f1c5a783cd068d01b629286d90da201b41308171186e1ae431390c1098204b436f82a5053a33e4876852e89870b4c16c8b22898314940b886d90da21ae435e8623035e098483e82a30486054c948905122ce03148d98cf108da128a0b9c14d094505c6292826100da1b9c36c86e50da215b40b88173078617243da920b0c3209048388cf882e705c4292859d00da49ac12083d316be33e20b8c5250b3a0d1c29282dd1776167417590c105a215b42c081af04c201b413586d90da216ac1e185c90f6a421c262923d0d762cac5b2817324de0a8c94880c519e2414423484c124922e541908a7116261bf40b8819d0ed626aa260c4c10986280c2ea828f101a1edc56b8435085a2d62262c1af0db21adc90790510252063c11e824124c105ce292859d05d643042b681af04c20f0c2e490870f6a0b745dd82d10b0201b413586d90da216ac91e86bb1656170c15180c520a233c42348173172a26ec51f4173910e05c40b984c5034a067c91889b70ed626924ddc28f0dfa17540ce8807141626ec410854520912eee130852e96cb3474847820103e63af25afc5c70dbe070c93a852f0b7e0164839452f8a5e07aa589c9bb061a2c4a3bac56b20721dd259cc6fb20ca1752538c28f167128fe5b289da910f48cc50145c39d0a34741008f9080db01b436c86d10b861ae483e82a50259220e16a84648b8701b4120852488cb28fc18689748777294c53482d5148101b61dd8c3700da2aba1ddc06d0a4a09ac2d585810ada16741dd926b24560f4c2e183b708ca188c27d888317962232232c6d90da20aa490886bb20f6491a1ddc06d07861494130924a851f4a2c91d406d8a4a01b41478243038a493c1e9428f85d6149403683d3077608f42ce82d104d60b74147815381fa054a147c58108ca427c147923488cb1b64368846508de1aec31188870b7d11962d586df1d2e119489d8a7c88cb3b149448bd680db149436c86d100da30dc35c82430aee09841a780172522088a036c2eb0a4a098411e859d06e609ac11280b90786031406487b500da483c0a9d051177501b62c082d10db216ac62b86b7052e0a8c1a7909f002e2c048b3846500da054c53885f3201e1e4c4049239140529c64c08ecb1509054e52d8b5f14a901b6538806d17de4a240a9898097df2fbc2428af080db36140368e8498af1b6490782af05ba414462b4ecb95e243aa762cbef15e248cc5cb8a58949b25f41868a4c8acf159c2b48ec49c33494c67d45258a4a4a0c70c4e9794a617cc5324e19986e0d1a5a0c50306f2011c7f84525a08e2d04292928725061b7c1e692571d2e3864765838919f13b2e8538fbd0b1e286c51582d5142d386692b8e1919f230dc8604e198db21b4494c846f0d792d069418e19038214949438b4104e9386629292871c32094c13a4e198a4a4a1c9418e9704ea38645e0887516812f067658e531782343a765cecb178207c46904ecb9a9e07cc7504e198a4a4a1c9418275048a3a5c1b980b90f362b045e08e191c4a00ac02280690e4a1ddc94a8817070a39ba70cc38906e60e0492d4bc183fa07dc7124ac19ca608a47654525a50648bc94186d90da21494941907d222e2f041e6925108de0b4436f925f24ce386474b87d71581344e6c38d1b03ea3422560cac104ea09146898d0d0a8a48fc2f98af29c331f5c1b9928320fa2f0488b80b91d2e384413a824510460e0470c802b0ef61d9c3948066a4cf33ec74b9252a22f2f041e6928324a211bc1689267222e099494cd29b2531499e94182d124a211bc83e9267253b08dc94e529b8b1e29642f98a84a4cf1f5c94c4bc197824a0c83e86d90da2149494d4bc1a5062f04917c253222d2f0694186d90da22f04292c525203e1ae25e0d28305a24944237907d1d2e48bc1e683730172091413292990f360e04758925b252a00ac5e0525ba4b6499a83ec6d90da241f288bc6d90da2445a94ec231047238aa689c8231a25494e1188e10a22f15dc88b925321f14a6e9418e9724f108ae11582311c614a6650d85f3144d33ee118823719f54a5e76c82291d114a56748857f1c4949e693c8ebf1d2207cc6c85279a4f2343c0fa8d20a4f3080493c43bb87760f4a949cd411d3207ec78a522f8fae09d2595c6d90da248ba4dcc9b916554a4614b82a320a2)))) (q (q (ReplayFast.packedGroup 6 0x316c8cc8cb30fea2fac8dd84eb2185059e0018c5b06560cb43018291026300647d8400383aa064436e81950daa060c0c5832d0dc60ca46398003182604c4152829f1996318c33882b5241e331c35c869b164a2c7416c8a4682632fac0018c1318e6060c0c5816302aa04c48238003182609046658c7303aa1b7436a832d065e331c35c869b130e26fc0ee89b08263060c0018c1303220a84095400398e609f40e483a7044a268c628800302ce2fac157803500fa04c426c91d882cf072490782428007000c65f818318e6268c62882f10656062c1978beb02ce05641404003a17a000c0178bbd039209f409182a8800732fc0c186d509ae31cc4d18c5105e20e9c11281d503221b7419581950316000c63182a319961aec2f887e90a121a743a98b3d0fe21e2430d8489063d268e197832b2366326c4d183ab198d268e11e83a786560cbc1d38c51162a46cc66383ab19350e9e63983a703aa0cac196832f05e22a421d3c235044e331c58a8c5085030e9c4d1420f852604aa098c23303a61d340988fc500fa0bc41078281209e13846598c9b050e180422b80cb07f912ee25d911a9a5f181c1484d1d89d6167a34cc2552045136e284869881e3033c2a084db01e133c637a87910f2620844048e9d0cb5334e0c3830499a31a348544cb797de40da0dac70d036a40825d6c1eb03d213bc5d64ca9a0c242fa651c18702c5322e2f2811298ef1a2435e4c6785b2403a62ec6270ce50b8e171863d0ce930f637d91f11d95306e1f08f2697e7140c0e64be5838a07041214bdda42645e41544bc58b1a34ba2c8d14d15ee16445d349b389de13a42ae478589e613b42ae4727838a33c238dc6e1107e29f228ec32f0e1e16f4374444b8c7a0b321ffd12102c50e9e0ea832b065a26ca1c1c2dd14f9078621f86f70a920b5c0ee8bdd17ca20740b781e08683189c89540f9807a3eda034c0411a390126024860f1835012662e803300d22f1402483ff071e01a41d38bc4809301a45e284b9097a0124651839f09d24602024c069178a0124281844a809301fc0348bc50706322c19f803318ba06e47d1875501f21e14390804b06820124225c38d195103e61c680f886831e142a08c7680d31c6c669850923fa01a4651834118ba00cc7d1874d037212e425e839f24120e842b284e9196e005c1a1834d0e8e0e2428e8ca8868300cc62e83ff0a1e12e425e83a1002e3eca034c71b19a614240198c5d00d20ffc0f98c3d0a56143c1c48fae80d301fc1a0844b006631740dc84b7097a3e8c3a687550e2e1ca43c28bf301f2143c03480b918cd01a6034837302d91c6e38d844b897612f4022804708951c6e0198c5d037212dc25e920119460d0403f83ab19a242f42f28bf307a61e141b9838907021c6c1ff8c8b0e4e1c62661c4192321319e2f4838907b531761198c768f0b033c0668c5c87ff32a40ff820103ea319c5e283ff19a647f491580490f0a1934661522b82462fca8fec5f10bde317662e91fd196d489628a9194a223140c100871f22223f723fec7fd1f45404e7659013247506a60d48168a42f180482941478296051a908c0870745482e08681a7025147ee14d8304a3af1c24381862c905b0b5441650f1829a43c484291d6a3f305348ebc691060947561768fcaa00718ec8015187a3a6195a8b4c4ed09f218b25bfc519068d2dee5bd8b7e8bb733142088bf4828f051c01344138826176a8b0c2eb025944ae38082eb0ce143c60a690f0a25346941ab5117849e20fa867c03d03b12fb686790e88bb72fc42088cc0882710342098bec8ad7176c3744083896a12c4041856b0729443e27785a2a1eb18ec33650e9896212cc2f783e8a1b3080483e43eb896612bc202844307d6433e3dd87cca1631f443d04c27896a12cc61350a78fa2110a22dc1ff171d0fae25884b3019e0faa09cc04706ad02067e28081041e04e438b43f988b60ff41fc863f2275423e0378ff2a0f71d3483d507d8f4a3f243ab907b8fe61c7c2c791c6883f31bc894841e85071c2c83f400383e20ad40e580030e9a13841414775837a1dd2839c32d0c7a1ba279ec08d1e79155e02e90728aa7155c2a984fa992b027464a50738a6a0db2825c64308511e16284918685eb04d43c282f48c0b182430286e8885718fc3748609085517fe29581ee8bfb17fc2fe86e898cb068486c40a98152412a631cc6518c60662193c5b503ba0c9a832c6ff034a48da81cc6390c6e13ea812c597242d401e24d907e85d31c3417484749fe31c2485886370c3e19ba768c1a11da13f9e08581b30c7a42ac172812b053a45827e1c2eb0ac13d9e1728fbc9dbb156c6944ed1a19e02fa2acc5550ab13b2e37d915e8ab315648124ec58dea457c3f187e51042202432a8e9d8d92175a256c61f09593a6e31d84289c6b143c1a64165a0a20592710c5150699347628d834c82f310dc0bc4cf18386097264fd05b04b9315e2a28f14866b068419a4c458dea49020bcc5b10dea150c2eb8807101a1f240bc41d1806a47540e841798f6e05e261bc5b1251930b61b581289857180c1484bef89ce13bc2d0422f9c6a08bc7304bd78312059a029c05300f12f4e6158336979700fc1a44bbb8ade16823b8c1b106790cc637c81a5201e10fc887424b8aae154c81240f3849645a43db877081db1bf48748330800b03cc00280ec972b) (q (ReplayFast.packedGroup 6 0xc5435346c183020972113c2270d823a3a113c227046a3b6a408c0b51f9d112e144844a8fd3080472e47dda1c23e2a3dfc58b16711e3e0d3878e8f7b49743ce8a87087a29ca3cec43f087229da3c3c43f08722d623a4c6b50d5e1ba23a2c6290ce51cf6170909883c318cc0f04477833e11dc3a2456f88e6123424289f08adb15b42b786e88e2f1c0433a4625a326187e30f89cb06362cfa30fc30d1421187630083fc8be31b7c36886748aa3187c31284fa8a833a1c3278e8a89c72fa47ca42e38e1a0b8a1fac181025502be19780af011606621b1c43b085a2a02088c3630222109c1fa84fa89b339443268e5488bb240416a88fe868b0d241a2834687db043431d842687d3084412e43a78a560ae21cfc1a319310ae60858c32806310140184247992a244a0afc57908ba0e92075c20f04f1034e85387a0817b021c1dc83a081771e9404d872b00cd025622f815f094502462f48560810302445e58095012202048cd8dca810302441d583ad0be213fc1d580950122136403483ed06f22f2c6cb80810402371483e8cc31b8d02461f6809507560e241c580911b863bd469a8ef3218642f428d8ef71c7a193411b911081230e2c1c4837307da02540488dcb19c6371c27f80811b8a003c6618dcd1f62010486c8d9681030fb4023802b09fe02541d68dc917b62f6419f83df08ae183c79e8d971b6e06e411b820100fa15a40ca907b20fa1c5c05e80bb0102464408180d30e9102461c5838906e60fb41a883ab075a42f401f80911e1234ec7838f010a0a003c77d80db0c1e0d3c27589be812300fc85e838906e60fb486184fd09d213ac28d9079048e024472280eb1e063c3401980470832100c2f782b90e9a136c77042b99f921eec1ab83e9075e11241cf424787160e241b983ed067e0eac28f84e3048e3c147208d390a8217bc100808d20f60f9c7614247801e391c69f820120fa330a007c4190a3e0cfc32684030bde0e9c007800b05721e847e4879d0fe21fcc27282470c2d138e71f8d37046e444477f864d1df10fb604a83ab075a138c1b983ed09fe0e2c1c08d331b823bac7728ee9218642f4275851b1dde38ec326823704021c7c3a9874f0fe23eec2a8858b1f72100c83c8ee689c713641f78bcb1b8113665e58dc287df1e1c1da834d002a005c8d5836c87db0e241c08eec874f17bc28f8505083219341f687bd0f763eec4088d8e81d70e2c69e40919f6a3bf2018c0cf068600c4023837708320e9c27184df05721e9439e872b002603ac0488066874f033c018804708320fb41f787c2812b0eac1d6860f09b2025400c80cb00460d241a784e90a32143c1d385410c3a1efc2088b928f7f3bdc3b78f088c3b390c3b78e3c874f025400c834f0a1e13a41a4802309b2183c1d583a70a831f7478143a7812a00641a4860f09b20dcc1a7850f0702032c01883a7082210143f443a78c3a2e4c72240958f7e0e9c04a837309b2183c1c483810c3a3bf472280cf0a0e1504770461d806218747208ef9167a3ba230ec0310c3a38ec71f80470832464406787a507df1cf439580eb0136019a04ac4d900c2183c073858123360d1c5bf8349012a3be471f8a471df90e9e1d387bf07de136430783ab075a0fec58a8ff5082e38f44d1919b1dea291e1bd861c93470dcc1c4838113463bd21d3c3ef09b2183c1d68e43046e3c045488efb07f6105c52388150ea61fc41d381671e0d2a463078e431056291c784841916fe0e0477547bf87de0eac1d68a91162a136430780311c823be40dc82370686033c2058f0516fe1efc1c0871f163a3ba259ec1b9046e1c7c1a180cf163b011c0ca874d01261c5a58acef31fea3c024dfc9bf06f23bac7fa8ee4937f13fc1fd841713463fd44df8e42934713fc4d18e3c95230fbc26c860f00620eac1d68411080a1fa41fd8417148e3fd471e8ef70a0e2dfc1b9838907023bd44d1c9a31dc9291e3078f091c862dfc283837307120e0478389bf9dd6268e100907d23211fa63078e3f1dfe08dc5bf837307120e0477e8ee70e3e08048cf43ef89b2183c1d583ad09ea13ac1a78347002e0dcc3f483ef082210141c089bf07120e944d18f0708ae3bf24dfcef10c023bda4d1c4f507460e941d789a30c02115c78449a389fe38fc773820120fa478a3f4c3ab0f7e1f7627f837307023ba47208ef304020e8c83e83af23c51efe1c48f0287df13ac1a78017068e13d42f684d907560eb43df837307120e047838ef51dda1dbc1d183a5008e3bf41d78449019e106489483ee8f7f1364275834706e60d3c00b84f50bda183c1d583ad0c3a390c71e83a50702112471d87bf0ede38fa3dfc0cf07de4694661461d89fe00c411b871f04021d5462c873b0e52026c035800b01d5136630783ab075a17c41b984d9229233f41c483811a7a34cc69c851f0c3a3ec400c83ad1a76141c1d58d350e7234dc06785411a61187667e85071a7e401432687530e9e1fc47dd87dd0c3913668a48d3b1a6a13647d880191a72101469b87398c023fd22f8c34722620d242748d3b1a6a005c1a2876f1a6d136669f84111a710e9e10080350c9a337c1bd84df22250ad631e8f6685030c34869420f8e1a47520cac2011895059e28791a2800731cc0b38ccb0006316c8cc8cb30322060c0ca8cc7241e2fac01887bf0e721d4c26d820f182506560b38ccb0006) (ReplayFast.packedGroup 6 0x22040e081c324dd209601087430eeb07140ae8263112617940e086e48e8705740cd8141137d17d60ae8021109e099c1748847038213b427b81c50bea17e62d086e48beb00843eb884e8a7b07040e286e485d3097c0ae4021828205740cd802107b1028605f81c70382070c0e285b10a9a455c86d90d50bae0cfc29c84ff0a7a07ec7088e130eea17d42fc874a804343343ca8731207a06940ae81c3038a16f413185e50bd209740508021017e1d0c17440218042006c42288470e861a8c1c580788e8701840e081c3075a49e239ec43b09951a9e7508f3503ea394a352c2810d4a224c435831111791a963528861061a2242352c30b062e219a351c1c1038a19f22e7c1a12475166e8938824893f224c46883131179106e16c854518890a060e381c506020c0c0c486d90e4d05060ae828102810cce04e889285d3027443a428189da006c19941418282097c140819b038e13b427b81c3038a0ba42c0859f213e06b420d849f108621c4435885f034216c414782d105b20b4c43982cb10c9127e04d885b109e212c2d8830d21d5106e429809b10dd0f8e16988b485d32f940a0417b834230da0a0c281028206b40bd809b013a21820bdc847013e210a0a0c14110b6027444e414182f6066c0e381c5013a214c42e85b10dde173c40688050f162004174884302822154425849106261a9a174c6ef092e2ef418e86a710ae3164425417b85d2066c4238895113e029c25a85b10dde455c4068803101e1edc3cb854d21b60d441c9889918b222448b9862f066a224c389907f200e44ec237886102f6225a19ac30f06690ba62c7858b113d0a06276801b079a0d320cdc0b50b8e1c9a0bdc1350646066c25a86810dde23fc41a882f0f6e05ec3a5841b0a9906a61c983e282bb06a40ae84ed09ee47720d4c1a9038207140ae86e5111d06a60ae888f05d222941858319114632cc459415d8502218c17488a5093e22cc18d81a9115a057401081c10386006c137887917ca178493783cb00f1127e0ae81c1038a127a0d4c15d038207140d488b3093f166c12141a985d222941408863033a071c0e2831b091e06a445183030cf243ec2c08be4850313b400d815d050222b4199c3cb06990a06140846f02ba122c23988b311561c0c2cd8c7685030a0445181a982ba0ba4452826f109206840ae82e9114a2f942c0859b11660c3c34090fa82bb071c0e081a902ba127c431415d82ba32cc45181a905d2229445786fd038e07040ce830d055e0aa407382d106661e543a190a108de05740d482e9114a228424088ad11561c14241c6890d75057645982e9114a1a8c431831b033a06a40e381c10d4a30ec3ca8743055e039c39e88a318b222ac241815c8e7b0ba445288a921411a960d481c703824732351c1a9038e070424fc0fd055d06a617488a5035222cc24f831b061e218c14088a2893f22bc0d488b30c220ba445286fd093e218c14088a30b161a0435188370f2e47bc0e381c105a2315a24fc1a91166184417488a50e7a22ac352849e8e7b0ba445288af035222cc30886fd18b2228c34088a918251a9641b87971075127e24186a48503071c0e28140835306a443188af093e0ba445281c70382071484f88a310f21cf414082430f26160440488a1115a0f345bb88a69143123481e41a983521cf61748278835322bc24f81c1038613cc0e2824310f21adc0d480c724de407c826449f8c220ba445286fd038e07040e2909f11460c344318627116203f415382d105ba228443c86330a8a195c4148797201e22b424f816a85d3071c0e182e90e7a2282174c20f03620b9c174887898af03f415342e991620ba416b8cbf115e1e1462b4cbf8e224082174c2e7197e228c0e381c105521f5c459831510c60ba48b44cc78bd2157265fc1c7038a0c040be83030d9a0b9c8104c59829a3162659c1c7038a427a454c495115122d645a828110c917062e0825c993718ec89d810d036209c4176902b025600dc02949138dae1b3c4898304993316c46224c9583f6080470f4c73849e09d2156d09d05591486290850303ea153a5ebc18117ad1f763ee83ab1ee5318e01d80788d1f07ec70e45538d1a1a3c2a9447d88fa12542448ba098b7067c0ce819b128531660e381c50d220c22628c5e50485119e23684670d1212aa078c15501e11e66539897d14aa1e6453c4c458dfa47b25e8c70917a11e6e0bf90208e5f029c39744cd962e417c266467d99f61e6a272c6d90d7510561f0841488a719f433d84e4883b16c4622417587c210740ba8452898f1bdc2634c4b8d164222609d1e1107516d614482a688ab16d4849433185aa0cc20bbc7b70f160e4c0bb845497d70c5483545fba42a1f82143c5fb050d2fa60d3816317b7061c0954bd9814e432223bc0fd217104de09b8476977b0e4c800415d833a04dc0ae46a58cfe1bcc35247838f060bca0c6c18d0dd12cfe11b8e5c8ec7179413d42cb8c7a0b2a143c0d105e20a1c3b1904e828305041804b3d871e157a58ec28905960b2436b8cd2962b1b5c366867095231c049144a818df63b2c2d891f08377148c0dd4a478dae1ae2508c0fd02c527c605385b10a8a40524e5c2c103dd26fe13383d893470b9c82046a78b1a1a9a489c17d2041206e8f884c68d3f49e45b2869f24dd1ece1708fca87c7436c3d9881a8207040c1f1841c91ff))) (q (q (ReplayFast.packedGroup 6 0x42d242fc04920e521760248fe88db7012436d4677809219da303c0490c0d037e02480de90b7012489942c580920b1242cc0492229013e024804e8d0f01243434857809241c2331c0490cc521560248fda90a70124804484f80923f5a06ac04901a91ba602486e8833301240cc436386c629da376c6ed19ad212e16c843b172d12f681c8670896f1c2c87a42498bd23f0a007c3750a02003a024c049096e12f412444b989e213ac2af41858e9e3eec8e34049830a012425b84b9186247da424c24f0485101e01781f3080d211e2f783e6889f113c4124845805e01140f9806a90870dd441a436386c62a1a41ac419104a46948c4482f8a56157a414c4ef21c5209620c8ff88f7f150c2a389848e5b1cb44f4479b8482411a3c2c2d9164108fe2f49090832727cc4f7843513ed06160c283890f0a12dc25e83d2830b1e1425b84bd07a6064c0c2823e8f0b17943c24723808e1c8a3c2d201075a0ea46564775887642521b6c349068e0054273836c8ee7122c2f9474383fe07f4627472f83aa31e40fa8c028e5b479c4e8472785b6244c89182cd0d9a1e6a2b5c5e30ad51886314862109f51c8e20c80cf08861f347e487bb23511a966fc82908d4718ec338465d8df6175a31bc061025918d67d5812880af016c02b45f9829a1a448b19085060917d6046857d043d16f60d3908102c504162d88104893b0b74896414382861274892453d834e328a000c001001603ba28ed05b04c646ca27bc6890d7111fe3b9882882ef11fc2d8817689e7122c3df44db8a562cf2262c02d00d512b62a1916a893711fc2d8858b0dde19fc0bb88350d4106de24d81b6831b156c31d8d288317062c0c643358de60cd224fc47f1779116e0d290128897029c632426584ca345216fc2df0895115637f921a889b00cc26d43ef8a06116a1f1c109211d0f6e25b851c873f18dc25643918dfe2df21b0c38107dd0cce122802121590c8e219845485d30de464142818dda1972132c1fd1d3d070624984c4833708045a040b381660d820aec6f9209105063829108803713b400d834e81db08cc71b40a18e821f848804025833a43ea010c1c109da13dc0e2815d0282008401280a11196099c12f889b0bf200840a080a111961dc40a0802101420b9c46540a1828200840ae80ed04d2216404e80a081db0284012814102ba066c01088d5038e070c46c85b11112099407682d105a6426445c4265804205042c788d881430c84012814102ba066c01088d5096a226c1308859014e068413188d90dfa43443ca878d0f261cc43db880901422222012c021028205740cd8281117e0094465830b1136098413183d8804b057413287428043057401080ad04c21c9c132802505020ba4036849e85d30ba4185831900da2302174c891061e01b444f402582ba008405687270b5609941308269004a227444981a5207a0eb4946402585d200840ae81c304ca031c1308269038213b427b8025119a0c8c2d1858f071249e2191c1c109da070c279855f24dd00960ae8021015a1c9c063826104d213b401290b70d4500960ae8021219a1e4c404903d0dfe0ba405687270b56031c130826903360c8c2eb802509ee0e8c239848d0916235c4388aa311b50c8e0e084ed0386071429c81fb0402386485b8e2485d3057401080ad0e4e16ac132826104d2222c43a88810502069443f830b020b163c946402186660414010820f07b5008608288450346008417489c9110104160108333020a083c19185390bd248b4010815d0336213c4618a8111990c8e0108333020a083c0e081c3064633e41688c09109e068c0ae819b11861dd446686fb1d9616c439787e5192a431a191c02106660414107815d033607040e18061136e302442788c303461cbc3ba86fb11990b2e4db8a02826707dc70f41058666083c0ae82810666008409986ff24361fac3cb82cb0b96041480742cb838e07040e1900f0fb60b4416588bb054e03f41f1413382ba0a041998021095e066c42788c3117a068c05383230266233437d8ecb0b621f7c3f290bb0f6216a44048239014104ce0ae8281038e070413185e91126127c31382a9055e048c0994333804205740cd81c1038607143a1839106660f6c226884f1186233c0d186f7073e1f94404853d04c6224c940872e8a7b41bc466444d8e860ccc1ed8391004207040e181a50dfe133c3f58797136e403a1edc15d050205040cd888110fe0f64185826310e90cce1c887430042071c0e183331102223460482d105aa426443e439189da13cc66343338e8600840ae819b0382070c1c88cf905a2302442788c3119e1bdc1cf87e5101241bc466826306650e463a18021028205740cd81c1038601844db8c09109e230c46781a30eea2c8c39742e985d221d40ae819b04ce00844428845111616c40d186fb2176160429e41338382070c0e2813280431d0c0104133a50249fa082c1c70382070c16882d3054e426445d826301fa1a92010c15d004205040cd81c3038a0f642de826304ba1a940c4818114210086257814102ba066c0e180210bea068c3a188c31102029c41283db119a1bec2d88785105e01841c389f11ffa233c39685a9056a20dc3d887e5116e231c86d90bf064a041431a839108de1c8c3a5844d026619e423588c88f0b1e141c28837118e10b44624837821a3a6a417c0210e86) (ReplayFast.packedGroup 6 0x9bc0a4871715622a5421f83cf0bf12a564cf831b15f11c5e00d81af16be03f429e812880df17a400d806f09970bac38b43b3959a2a545508ac7201e07745a0406f8e1203240a4826f04e20f3c03785f91592132c16882d30cea18f41d944cb9562069437f8b97201e0bac3ca86750fce18ec2654ac9829209bc0648ab10e1210cc576863b05d619d2037c06f159116f607e85bc81832bd45738485172d01be0d780c100dd2bbe5af8ac981fa458254dc24b11a2000c42a47758d16234239ec0c904e209a4137814909960f242e18c910ee9170e54d873d0b852a6e54d8aa903ba2b2238bc71711652ae61e48ab8956332ec57a477595622ad439ec7750e7a2682576c99706362bb2575c6f90de62be2569cd13192a3ae40f98e868bf32b4c18d8990899711bc57785f91562425426589a08b872a5c56a85c301512ba63ba8a2081930324137814907a2289c1e78a1d167a0524138826f019248b450d4ae598422c82501ca0303fa07dc70b4a039a0207c468b40c98bd2032413780c7208e226e44d8a031cc207f46ae4a0383fe080c680489b9e2a39241008d408fd31fa47248e1703f239823f4ca0303fe07c475440c984d209bc0a48b7d079e0f4406380c90bd22d540858129053e49bc41f82c111363d1c3f48d5895471b84540ca8115462bcc2188ae895472a8c2168aea95032b945408ae0971f03fc07b802696fb09a413783cf018e17a41728b5496ef35741ba8d5296ab411c465926e968340bc054488da052223203bc1af04de05241e88a27086a10fc5118a1d00ee40a259ec43914412c8e137814904d22c8c50a4b3187a2289a591c1db01520f2450f4b21a4ee2b0c1698aa89637393479582011a912b2654d80a915b91d463a881d2958307f40f88d1a8e2f3fc431c871690af075442b4aa388762a0621a8ade94c72b24572843f15c1291610081f31d6928462428c5e94073a640fa8f14917308b471945e3a2b625f22b5c66114050bf617e80e1052104f62cc85950bc6178481c88b90d5615aa039cecf0452397a037c01b00de01cc09e83ff02d2048c08c8fa50ce9281e6a58f310402393a501c56d0c4127c614488c093df12242438986939f1234242897c939740a451f462d8bfa18b20a4c5e5029110ae215904b09f525d64c2897505aa25e24e0c471140d1b96156822a862749ec68240ed8dca08b4076431189ce13c4316430b86220c2c4e0831313c127267a482331d1126fe67f82371a9d2696529906514c9167633e929d0b3a0dec11548db838a046c06a803f0332017c04480268aaf4a742ce422f840607f4117859c8707298c530842d14c905260a483cf0bd20bac10fcb7f0ce505c625184f7095505261129047018e0f241e783d104d203142f480c90292087c33e822b02e2155c44886e106ee17220b8c171070628fa10fc2251112022410f48d99d0e080c68446439b123e54744819b1ec9052606485e9018e09a41e883cf0292232c0b88642919707ac8c281e88c872f2c8b38a3f04550d3656082311349052606485eb0bbe031413483cf044a236c46c834d1196190c0a486488c870cac0e286e90c860bfc17d85190332046c157414991960cac7e08149043d26de937823924f1244e5298a6512f623a624685f291b70f3c13485df0bd6071411288d9069a232c19588db0c92190c374851905f60aa246dc0c9018e40a2465c21d043613a4465434d89ce13bc1a648d989ea13ac1a648d7821a192210fc21f11ab13a41a3430b86160c644e74311862e0c741888b3091a31c0c35c48cf8bfa181c15748cd8c160aa238ec57905990fd60c783f48c3300fc71040b18302063c058812f025600dc03c434da2320d32088c71d0222186232dc6f50cb5049e07f81269197005c1a648538dbe1b44338464386561ba4429864291931b8c0c88428918f40e4336436f8c0a0fea1b1c04906dd0ab61568362918b01640f4482d8c6620b2461c70110bd230616e90ec917f215c0f7468d96aa11cc5ab46438d1a13ea25dc4bb0c8613ea250c4a100d5138e79b84e2917b1814320c0df07f515e6322864109f511ae0a3846a884315e4374405b80b6108245ac8b511763d443288f469177193c3298f4a917340e433748b7813e027447448b59e323c543268f10916722b436b8716916314cc4e542c783b6075430382c70ada13ea457c467094522b631388ab8e021ae2452c8ab114a2742455c319062e27a2454c3bd07b1229e28a85a2914b0c745a6411d824a04740cc48a39a5219cc2899038913f44840cc489d81b2009a234c14708d1226e89d888c913314245c745a58b4a109244bd0b108812256045808710b92246448823704523b4a103c207066d224e17f82228aa70cac2a986e8912339bc1188e2c911f38cc1188e8e911b3f7c5688acb086a2b32210c421225d222e04583a491130cb40858198910b03dc07f8332815b06bc056819891030b74836472785121c9a43fc7050932135a43ed26d025d21e68988bcb02511bb624a86ec90eb291416c8b1a90e70ccc12e4871849e17d202cc05900aa0662437c5011f5921ae0448198835706ac85c48318a1620c45dd48678c7619d202bc3870851012602480568ad701242b540af809202ba2b6c0490ad91e3e024878e8e9301243a44865809234ba215c0490855181602486048bfb01242fe48638092)) (q (ReplayFast.packedGroup 6 0x4ca011c20f20562a040119047036240340978cbf19f21b0461984ef114e08ba011c1b1025e0424806812d004617fc07c81b100de0b3c5018aec8047008c0d8812d01f204bc084900d0bfe17a450182cf9366142c19e85a080472c8c2f48023025a03e45764221944e419450d417f8b8e204405a8c9e804740dc293850b218226cc8088cb704f609dc383833d0db605fc0c0856d0d160b3c12e8221002e008c7db8a50826704cc89f436994fa0da41b58531059d2cfe8a190b704b92c6e04f809d11b907de93181f71636346a1a6c5c7069907de0fc81f71b0d2c6e10181f71d712b065608ed9045a3d22560c23904623b3246ccb1b11b207fc5604b359f2a47946c445539a120de4735434d816a097210ed10d09f5086e12786c104e61c9c10e8553043508be117834c8d83093c5d64425884a09da0dacb370e1a06d481086c104ed280e5e08239140521560aa80048aef15dc2bd885495db2cd457682331ca52cf606e829095232a443808627148d2cde13d8273018a097259ac23915d92cce79a8d4f0402394a598d157204e1532560c1fd1b0d04ce5608132965f36ac0f98ce4965316cc3c24b279d463952117c22f0cf910960da827288473f8c4ac8423084a14cc6194b2386520cbc139471b8e3607a441f81eb022a412a58ccb1906f6411c7284b19a08e33fa57cc70d15f12c06294855e826704cc6844af98e1209ea577c5e904f52bb672482371e2d2bae2c78bb695d30f34573c3cb04f527061e8862515ce151428e447d88fa121c4e0451d8a3a2cbc18a8b7484eb03340678ef884e709cc037827495333f5412148ad8c4e2a644564ae5a48a3d3a564cb4b0a8a2d22543d153150d271e57289c716522d6a352c6a52425272656489c895cf0f44312854513992b9659b89c695c3100c2088da095b72b6c7c784051c192b6e20184111bf927ce20184111b5d07060e089f295a3051c0544acf9cfa368c2058e8a959308e459f40eda53a03b2563c4ef20ea170255fc31b16692ae606e8fe48a3b27344ef44cb8a3a090a06ec0dd099529265248ab88edf28745688545159d15b6289856d0d561682337c76f09ea3fd22bac7010cdd10862ba842091a7148428188d2873f217c45f40c9873e416406445d989ce4702215c5d908552af624689e8949315245248b709573292452c4ab1a3f23cf2556c06d2439057e580815f0dd12a7e8e182908c8b19148714a9b89de13a42af42df8af60b7c1104a998dae1b343364a939e7a47e48d94a6386362c9a064c7010191271e4e389f9061e2752528d0af055115ae333856a8f7f1efc5078549130529262a3854314b525de273910e91a313d468e4737a1ae1cda440c3770e310ffe00d83fe879f12341e744ad8dea12b22e2c01b0b89182e085888085fb182c17e485788ae13a41d2802309d60ff22ccc5990b2a006c27d47c583b6215a012c31b00491e760638ad28f0f1bd483740f1806a03c23c2c48d17210fe607183f885eb0c5417a4165834e05923b6c49114191cf68a283cf13e51c7654a8ac28e2f2bb455e46778f0a2c6416b8b588bf70b747de42cd96de12445ab410f859a437c08745c38e3a070c164455389de007481144f79efa3e62265c0e1033112ee4bd8a6b0636294a23fc9df05ae26d223bc3ab1e3d105607b812a87a30f44524831b061a29421e8c98712ee25e21e7c493092e2e621e4c6bf09ee128a191c787169610ec5a142df85f60aba138cf911d0a3d840ca8d8484df0c34599424b84962342134c79d14c210ec53441e18de217ec1ad4173891612145ad415d89761ba20a4c7030d16234435e829702e6419a056c2b9035e01640569022819340e446386ab0dd102a604583a080ef2844570406f829209bc1348271019201bc50d8323035e07840858a2d0e0605744b8830d14321a2c1448c7101520b7c16e9099029a13bc2ca8a2b00ee324459190e3144a234435e8a230eda3f34308846f0f8a039c20a8a2082bb006c0ae4323829209bc0378b3104de01bc0a480c904e2286c0f08a2d142e006c38b8971061a2864195868b064628ac1d9c2d50dfe403c3ca87e715d10c8e175813d115907860d7831b061e25c423b8a1880df0f4403741dd833a0cda0aec10b16be2202037c14900de09bc138815d15862afc1348a93035e0f3c55b81e1153e031c08582dd025d0576137814900de09c455f815d029209bc00d827103ba2b14265806d0bc22a6a0eec26f029209c400d83cf156e0324577898f033e1c241348a930de20c5455683230bba07742a943238de209bc0a4827100360f3c55b8aef131e067c175870904d22a4c33a81dd8c762af41918ab882bb09bc138814900de2afc1e78ab708722aea054c28921f101be1e7873d0b8601bc064827104de052403680a902ba2b344dc899b15e619dc0ce82d90df215243178bd282bb1cf4037827104de0524063906505a22b92054c3cf0e7a01bc0d7814904de006c1388269079203f45af8fcd16420ecc8328a9915e62a9c56d854903ba057423f80a88e7b01bc1378149079e17e653185f9159a10f457945f9887210ec56845c380de032413781490bf22b1c558814904de2bac0648a9505b2069419b878d205a1e543f38b9704d21cf41e482dd0b852b1e03781af01920524137801b04e22d7c07e8fcd1642419457a830f21722aca2fcc06f0192) (ReplayFast.packedGroup 6 0x1c041e880ed144e25c450d90f3145904de826812d016202843398101053a415c1828ff3021a447c82d846d026e1c0425186bc826f040405880a1024e413482b812d0ce63fcc086911f053a0c1482d846d036a008c07383d103b2289c4b88a25072204da0ecc101024e008c826812d01620284339829d20ae0c141e88ff3021a447c82d846d036a0a944e481d9150a260452b8a7315122a0c0ce8495178907667f9810d025a039c261842d14aa22844be4127841e0282080c0a1036a0daa050c1b5061204b48268101024e028413d8a71166e02b427383c302d9028608081b50162008c82681b120420cf436683070142272c0ec8a2b12e228745168a191f520c547a341d980460b3a050c101209a06c481086cd060e0cf48158127004604b407383c303b223ec5138971145a28640d1848f01422faa0ecc2ad1581049e08081b50046049c13d8ff30216411c0768330824f06d4011812d01ce41340d8900d2056408419e86eb0d9a0c1c0938023208e1b92093ca27145628a450f8971142e28b450c84af0b62067c319848f0e7e2faa080c01b036a0c241178023025a413415b810104f629c41f18ff3035e0f0c085810d024e0e9a080c2b7003606d40588309045e008c096904d036240348159021067a04bc36086d10202042410c89cb024e27245138a2b145225c450b8a23143a28b47d4819f0c66123c6c38e871f2a3ae45c8841f0056011c92c85230b661ff2093c03d03b2049c273808d06c60ef210cc1b1067a40ac15b801b041206d4011812d01ce0f0c13b90470462289c4b88a2d11f6068c24782f51432086401f9254856f06d401182b704f63fcc085810d208e08c419842b7841206d4011812d01ce41340d8900d2056408419e86eb0d9a411c1858a27145628a450f8971142e288c51684af0b62067c1928633086a123c17a910124662e4450c87e30fbe0c143bf874b04fa0a7434b88bb056d0c2e8158023046106d62de80b1025a10a418581b500de008c1c182cf8f7a2b020dac0b1025a10a418580f904e6093c0378023025a06d484c8a7d147e0a644e48382836b008c1678023208e06d202dc05b07790c2e1e0830a876719cc1b4d0bd02590c2e185812d016210a2185c12d01fa411c185802300de03b41c1430ba08e0c2c07c8273049e09140588023074e29f41b48a3f139228ac50e8bfd22e23d8c6b38f651d5a141c017853f23961ff21d3c1b5059d0c2e82380f904e6093c0378023061629f4118838391f6026c4b8430b80460c2c198ca271456286c4b883b3142d0c2e117812d0462043407f80f717fe1b5c31f838100be3f9485e82a8859f289c5158a1b142e0cc450e422b8a32468207cc1b1197d02c605885e904d2142c1b5901b07c617fc1178b3f084902c618585e904d204b407c8539061208bc011904d07060e9c80d83e31fe606bc2ff810d07860b3c29380b104ba1c3423a822b144e28a44b88b2914290e9e117827b04ee06c42e3812f074e09721c1c4331fe604342f4853900460e0c5138a231452287c51086fb0b621214216881a870704b418580f901d908ae1158383045619f41bb8890861741341848433035e0c2c1c485270bd209a416783e3025a08bc0e2852b077a0234093452b8bd20e241e944c394fe25fc2618a7a88bb07142bb8620886717a4134836b841e09ea185c5e9021a40ac7f9827a8613060c0c8812e84d317a41c4856084630ab44e4422f8302410a0fbc45d121906d64e48aed04d2290a09ec36500bd008e0fb836b164604b4826802304e606d433985f120ae0a9467c824f0b7a08bc44d8307138604f413d83e3015a0e7c3808bee827b226c00d813d061608c2117c02304e606d409681f70ce60a9467c824f11b2415c2f8836b16464134117827b07c63fcc14e839f021a0c24380889b0616270c4dc84330e2d08be0118273036a04b40fb8673054a33e412781db20ae17c41b5904d0e1234a442f863b053a0c24117852b046334a431d88d9113626e421c843315bd06d60118b23209a08c40da452b956e2b345508acb05a630143ed41b583ee008c1b58531016302c403782cf036902c6139827b016214aa298cb2306d6008c139801b209a09441298aef00de0f8c7f981af021a149c0968127011a452a295c5dd04b9149e294836289871bec09b42cf90a6143487e41f7a08e413459182cf03ee130c293806f12ee02b2293c2cf0ec6130e29388d906d617e4167827303ee093c293822e83ef149c1b5812d209a07dc67c8265053203f484c85f909864a4c58c88a520ce270a261c3bb0cee10e421e84c316d90b3e293836b025a06c4806812f197e0b3c3608c3309ce14c4867852a8a630cf45f7452b91b208bc44642cf859e149e048836b825a0e241b58429a17a19ca1b5c36b164604b482684290a4e02b2214c02304f61794823802304e60dac214838911b2093c1178381154510a61b5812d007e10a40d3812f069e139c6194429804609ec2f283c10b9604b4214852789ce430a214c38900460dac139824f045e2c84599812d12b200fc46c82450386413415c81ef003a007c55784fd09d213ac1d18a810ace169421483fd0dae43bc34a85930ff61ffc7e287570ef64014714436b87120b3e8238cf8846314ac0568aee826738bc1188e80804704b40d8900d025e04240118133208e2362099c0f90bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x129e17380290ec510ce358843315110a1603886348193032414242f7894e40d415681c110b21e6209ac13505ed17168288d9c8ad7339c6f382011b3500a635d82e7005215ac2f28513047a09e48de920f069e00ec87281c30b8a09722b5c0290d7617942b546619b5a07cc675456b8cc219a400d8279065e497c2b5440b9e963cfc2058de480531aec2f28028830306040c7888502551aee28a920f069e01d4096447588ea36340ff8d0a8d5f0e3c09646ab8bc2228a346c43b086227ea33bc729001601aa304c503241a153a23cc4050e45032624680c88387070c23c460580de2ab212dc05504b502362be808c8b431c2c43341c7838e2272271c12311b504462758110858f071c163447d8b421a3223dc2d109c50a16142847d08f514b62d685af0e8d01ce29688b900e5056e0ad81568ba3066c6ad4169a24205a20abcdcf02ae3c4a2cfc7d704f5116e4c7899b133a116c46f459787b2204413b44838e0a1264241452d846601ca272cba520ca2dc226bc07500e2009a1dec385077913060d18cce861b1bd42e8417b85b20b5c496415d80760c4c2f18a4502a1032624b872c80530324014920f0a7a149444640d7a446239449b830d11f100a6870827905ba00a4064823d048214542cf88d102ba443406b818703120a54563888c82bb0b7428a834f027f006401f921880530324382823d04821454861834f055e006401484e50d7642bc711827904ba060426b40298a2a430c064834f00760dcc11e838907020efc38084d3027e1304120851521860abc064849924261abc1a7803b005200543828597003608942c082d105ba45dc87283030e2e09e445f85ab048a49bc33b886b15b605740bd8a5b21d62a2a09fc51521860d3c01d823d027e1306828905c87ef2b8474184051b5104fe06484d30e020e041c482410a2a430c157849924261abc1a7803b00520054382859706e6006c112858105a20b748bb90e5060622fc38b82790b56091409f860515b60574260809b13be1824507415d8862057404d897f0a8a27f20aec6ab120d04fe569886b07ed03261ee80c9244a0e041ec881104f1023e09f808e819309e41978597047a090400d851507b20e241c0852d0b8e0324408815d0a5a149428a920f1c460abc828905d232e3f641a780170749057628a920f0e920b040ae47018a2a006c2cb870102ce231a454c05118c5206e40d83dc8e7f2564408873e914b10142088f4282bb076c0ea86af0d6a1d243e288cf02ba1922450c64d0a023f72446c1b30251222e0d9916690d72b3c0e5874d0eaa1ddc394886b102e21146b3486b9b623aec4158eb68dc30e04370417b91ee277c507817b13d521667018f9308163e1a12dc25b03d1210e5c18d8a90370e0445444c18982251a396c4811741017e02f80268dd71b1c59c46b193de14aa355c54512bd175637a85d48adf026c486420b85e2082a143c2871cb915ae2ec856b237911e635586b10c461baa0e0c56f08f207020b1c1890302058a2b3c5430acd09be396826f14c60bbc18a872c8fff364c0f98ec08ffb08040fa8d228ff739843dace5d0c9a39923bfc1f519c11cfe41f81e90a5e01541de44e58da2139238bc0dd10c91c1e0aa8da48dd71f1481243a789920e9a285c50b16011b962f983228cef181493783f68c0b181404d89f513aa18260d0828e8c0b24f4476830d126517fe49e895b063623b22f1cd7103e63aca296c52d04f1107e569841e8b472cec5b6830d141516862428c6a87ef0fdc4be459b869a09e22c9c87304f115de5478a8c8adb124c248898684df09bc5a6451d8a3a48ea2b3c59b0cb514ae2f18a72838315bc0e04303821a109c367852a860337e49098303060218240a2453f8a8a174a298c545203111e623c8493140111ee506847b14010bf68db82fc8a5b0d341ec452b8dae1b7c0ae42fd83d6231417e87c48a4f344474981fb1c4d147686285d287ef026c482430b87ee1ed418545179c3638f473c8e67108639ca143ce7d1c6239d41438e40898715c4445408d811a0bec11144c1926a0c3447b447f851227c436b830288eb07f41018e8c885710ac4ba446d92f2026c4804433892a2602215c47f05b20b4c4de4429922a026c4cd43d580de0f5210ec6f70ca9085e42c82170439109628882b0872f0e5c251405f9f56017a20fca5314d22904535897b105a2982042c08510d5087642c821c86df00641b74247916e091a1d3c3b9033103060608ac4824f0bec0934391919a0bd21c1c98f013624421b5ca55172e29ca19ec09b12fd0cc64be8a5511d229ca185c60507ed0b3e4a982cf12ba10c44b34305938e2e0421d8218842f085c27d42f5855246e415842cf887610b44b042b78d362ea210cc9cd0a3900f601e84c083b3151c57b41b59452162c51641278af61a4a011c02320822ba4080cbcb025902c66958b1c804702c413981011fe6041c08581af07c6049c0118309045e04b40da81d909d6145c07f82a9215e2ae20ecc10100de008c184822f209a2cfc2d184ef015906d60808ff302160f8c037812700460c2411786b10d56144c45f8b3e826f04340ae842b0dbe485c2964127804604040378112820302c413d85e5004502c601180f9014306c419e8112804716f405880a10be20404093812d0ce60a741f182a520ae06d41848023209a0c1409b8b37073e) (q (ReplayFast.packedGroup 6 0xa3c3ca87b7181909c64cf899d050e09c44ca4287933a267c36c86d10b561b7c03688df0cea0b44176898f132a1bf40d085cf0f2a1e4c3db8809050e266c2f9828f08de441c396428780da237c2d583bf1326029c1d883ab22ad09c629c806d11be09c41df8993071e008c16882ed23ea263a138c06d11be14e42d586df1336068c4dd842d132e0e1489d426b8b76171c3ac806d11bd09864ca8485044e263c4258970846315144b8422780da06c446f81a3044e267438887d71342408416882e1131630a44ca422780da089c3eb89a0844f237c24586f103460d6c3f2880903d7162c4b8853f03ab083c4cf41b58ab222aa0d7ca89149e26040cdc783107505e6219852a82bb00bc61a414580da051203cc019003e01e205bc04d016d03160628b631ec5054e4bd809b120505162f286b10052438209fc2c103d504be097837506f635ba083c553020e3432099caeb036904be7b683771b25049e2a38ba682270c5c5ba831d13bd04262c58566820f0ddc73641058c0e049c37440c58a3e148c75c406d818e054c03640ad8dba0cac36a8329015a1cba060c107082902ae164864521d901b606380ab00da45fc8bb40ab818e01b48bb8bcb070201b48bb8bcb035e01b40c8812f22ee0a7c0ea81db00061b7419586d506520f34055920f217a45d493780ad8d720c12055c6e3227645dc00183cd055a42f48ba406d818e01b203bc68b0e0a1ae2036c06d004601b408083890c1e0f0c1e6806d07c608bc0d7812f044a042c814904d025a02e435d838121860984275874503d2190417b8a9908cd01b60b380c705ce01b40d78879021a063c1a384eb0c82139c60890e117960d145bf81090c1e0b440378077078e0bac05580ad24f208dc34740ad80de0b44307810900da2dfc5e581af10f204340c7834709d6190403b83c7030e139c1b182eb0156042c32484e90692005c1d1827321c20d1408281790266094c16f86e909a21c142b687dc815707644358893211901de03681af10f204240868347030e139c608810b21c22f2c30782d100de0bac20f823109c901b6173838107860f341b981090c1e06bc03780b9018a0bac16e80ad0236483c86182950332139c27e84e909d6118c0368c7303de03b402180ab084644ec1fc814523b6030418280770ba103064728270815703b43208a81050e190c70a83ab1ae501b60d7811b007e09cc86184ed09d6066416e82eb05a201bc27180ab166e01b40a386df18f502b617580c507020f0c1e681090c1e0b440d7806f0172459c82880c118e602b427384ef09e225dc1a78641002e0e8c23381c10946066c113888f11da19f4100813e818303140d782d10c1e04241e682eb05ba09cc8b3806f00da1e6445d823080db01bc0368113095608c454080c0827f01bc05c82ad0662190c2c78556821309ac0d78109030e21e4084905103120b7430781af0702483c86184e704c207ac271824282130b7417582250c1e0b440d7806f017203147e08199020e042408d826103d204fc87082430b920f1c5bf8349068e0d141b68fd5055e005c27384eb169e421454f864905f61ba4382815c8b930bac30782d1035e01bc20f84e596fe0d241a382af09ce42141b188a309ca21aa20fc9130b921e7209fc2250c1e02e41e683c3070204fc28c91c5069e005c17b84671faa1f0412142f78382128c20f413f87020f0c1e682250c1e01bc05c82af210a0bdc28a823d0c0a0d3c2ec8017027e21943e088d10d6a119c0e0841f96ca227217bd08504863f5423381c109461afc5b282f682bb05744518e7d10d635f40ca8f5c82bb0d2420f8b5d0d5249e41d5815c8d5329844bd8a6714d61aa4534489d855a09c2449c1d9113a10f455d8ae3132a224c56a489d95862bdc4cf8add1127067464c4891a2da0fe48ef4799916e2a043ce42318d8208c22bdcf9507563de20cdca8104e1062e84b865a8117022c0cd818a811302240c5857b1125139652484e511991a7e3df897b13ce15144f2410594a64a3c4bd8a5f020a299a0bcca6f14ee29d40bc8a6c8ba33ce47a685d11cbd18d667a82011b4d155e5428a59214a260a0b6c51902d911d611c8d0088c7022c1d140778e5a01da1d2c475140d066e23183a480db01bc3eb806d166d04ce0d7806f01720d1c1a284eb0c82227433e85571122066c09942f981ba0be443240c184ba01b4060869f0c6a1e623b7ca6511b22e1a0ecc8c70ede3ea40ec40a988be02a2414cd2b04ba0d348d645c3a13220a42e1486790ce1daa18cc6531f4d0c5e54a8319062e284a30bc5010c2d23b67cd83ab1efd23961d683a91ef513962729065105922764638bfd1139236e2a18cf0905b292456444e591b220b427248d98a9215145c245d98036334482e91350bb213ea466d065150d1b0607686c1136d22de5158a23116e0882463ca2b1f52287245dc5151729154e2a9837b06ea340a45cce1b0756389245bc435144d185e32686169147228c44e83771b2633cc93e8d0c91470dd41bd81511ac922767b68f5f1bde20ac736486b9f123e5c702882b1d0d219e74681f11d7921665bb837b06ee3cea416c547170d04160ce81048e931bc426742cd93362bd418a8ab282e705cc166472d9422124457a47238796044a380c313040207d468c46b185ce09ea347ce7f0d1e341a31aca1b142e25c4516882d1455) (ReplayFast.packedGroup 6 0x89411e871f1bd636f43a6807d1f8a00f41c98df2807b20fc8198245041600f20f6c50306fe07b46f9837909ca0b8a11ace0d049a411c11a8da8849b383412686368527080c18c424d89fe00ac16882351b52146c020823b05263f4c6de81bf05e201f456c85690ece1da43d192051be60cfc023851f23221c8439a824d070908d61fd84ff06f208d21fdc3ab1be60d846fd43859c02105c06585ed07f508d611a82e384020e12106c0511fed07b688b8dbd107e09141718cf703da3834114807d0e3e17943a68fc5041a159445342e383da383402e853506fa0e2c8718da9049e07bc6de82290bca031c0ec82e304f513b601d8ff683db2fec1c685e1106240440f6845b8cc6008a1bfc4e508b60dfc7078361075637ea1bfcdb509ca140c1bf8e08846b08d46f544e5846637aa1bfc1f3008a0dfc0ae44d98a2a468a1bfc37306f60ddc706837f1be513360238c3f232112de7ae8d7d06f23e22251c3ab1be9124624884970916278a248cabd17110b1e7fd82c714f9119e82083dc815b06fc8df40038daa1b8c336800301fa2f2c1e58381015a232415642a180da09e2149c2a1052600f2231c06d07ad116e1d88df288ab422c228c1a7003636748a784d720a110e64aa903d127910ce2b888a6885f00cc211c1f511a5107e18882a8882b476c2bc40098012010c106824520450f8e1688772827f1b5c36787c5027d0f8607c8276836b00a431381b511650e7e82b85f1073d0dbe1b7834e87b70bbc8d941d1801607421eac263208d0f4e168863686ff178428542ab875e0f5a01ec37f0a4a34fc87082ab007a391c1c083891dde0ec478643c780c2008a0c2c50304021c7c1bc81848787140c0c28c388763140c1c9c20106f20e16023815c86db042c2e142ab86da00f61bf8241070a00f41554385828a0dfe0408f0e86fb146c8c0436d9c8e08cc771431f95b20bc43b28789063d0d8e1ec868707450cc61988353862e438219ad059235d0cc619883350a320d3c01d85c4866b42f4198c0fd02c61afc30782430bee0c9c86e81ad00da367440d870304c60222193c6cf148d06d600d81b4863b01b41ee431780da00a2185c0fd0b890bee11d859285ef1be432b42e1808a07cc0ae428f905220420c7c3cd0051016e0c7805a84e31dac443886684d7136432986511d250986036827684630d0c423422796fe059c25b41d587aa0f4a09dc06d11be089c4ca813b133607544ce83cb0e1e2644135899f05060f144c9826104620df42178997193618ec1f6898f051e0684138426183aa26744ca813b133609ac4cf83c513260f2c4c8835106a60982135c9950276266c0ea899d0796264421e8227046232c44b84231932a04ec4cd81d5133a0f2c4c88231132606cc1358353132e043443c426b8f561ccc3d387b100da237c1188993014e07544ce8227162e2624133898f034202fa118c9950276266c0ea83c5133907560ea85cb03d701b413d41d5932a08c436286c70fae2684248858b03d6201440086a10c2a07520f5c7d703d62682118c1d504621bd44ca813b1336172c38981b3044e01b446f85d7100e20343d487b704d626441df899321960e4c4cc887f05ee4082135c43d06fd089e030806d11be089c170826b00460bde4d0899505a22674377813b133601b446f83bf1326162c8ab880f0f2e173c173898e85c3089c4ce89950276266c030806d11be1c144b88065132241fc1df84990046264c4cc82d1014e16c41c983b10f721ec43cb88030b9e1e1c4c782ed133d096646d85ce844f265409d899b00da237c1e5826a827701b446f81a3097e04ec21d842d0872267c4cb89910c7620dc086900306a2264c053822713421cb433585b1133a0bac76e42278c760d0209dc06d11be068c113899d027626843a487df0fca40b42d4825905c201b446f8989014a262c4b88327017e264c03283c113210b86113899d05c2099c4c742e184b2262c03688df034604ec4d087490fd61e5c3ed897084b301b446f81a3027626843a487eb0f2e096417b899f0c7a0b8217bc259131e01b446f81a3027626843a487eb0f2e319c4b84259844e26740d88711240d04ee113899d0e06096409d87b3131d04ee12c897108aa41943ef82d90faa04ec4cf425992e2262c3eb898f05a64192113c259133e01b446f81a318de1fac3cb897118ce089c4c7425980da237c0d18c6f0fd61e5c3ef87d50b9612fc12c898b041e263c621845a84b318f409d820f05c104ee855825911861a2c3448995131a2664909847102760fb44cb42e1931e01b446f89a1066a27c44c642df8dde162c8ab428f80de237c12c86e907b60ca44648989131e0d4426642718cf211bc03788df078a264c1ef845913320e4c2288bd90fb1096612c85df00da0f5c2e3806d0bbe09da135c99100ca25c2130c837132d096636886df10c209644ce85b70b720f2c4cd8261133e3b745e8899505a20bb42a882df0be6263a130c259133a0f2c130899a84b32654170899b0b961b7c1358259070244ea135c5cb04e21bd4135899300da237c36f89a1051e162c89d835116610b862e5826104e109661388997086209ac4c986e70da241fc0d98499244226641c983e11ee20c2c12c9242851f172c13885ab1342185414788070b16175216fc46f20fe1cb2147c5cb04e2265c21886f50c6220841188654850f))) (q (q (ReplayFast.packedGroup 6 0x6621f8c2d10b79015e086805720510f8e1f882eb07e2083c139806d22f62bfc2398b110de601b449081a1146e10fc58183f10b3218f457d82d3066e09e43ca873108962c141e283e31615166603683f11a5209e2239c3f118ba09cc1f8843f0683189c1a08a91162a422431c9268887f01b41f880eb07e201b4490855b07962c2c21f8b110b560f8e036892103461bc4245835b0fd61e5c1f8870904da2bfc1f186750c7a28dc3ed8afa887f0fc42ad806d087e2a5c01488ac887f01b404e892087e30fc457f85b90b4d0fc62d3843f07e20f2c58543f18b36169c21f8b0f0ee617cc8328b11091a11cc21a870313522c2458383f1210e166480e459b85a2169c2cd80f915fd169e2d382a08b37166c58745a793462c2c58687d71622122c5878a370a8a01b4490858b195110fe2d3843f00da24842db84628b4f10fc5878aff0df201b44908b05014e2c0c2cd8ed100ca28da21fcb0f1606169c21f8b0b086e2c1c2ddc10d036621e22d3cb03161e01b449085a716161bdc8af87e30f5228dc0328cb08b7301b449085b784da16ae04e8a968b4f169c1e28b0c8b4f169c4d18afe8b4f01b44908b03161e09642cdc2d9146d163e8f1804718fd055e57681570275119e2f283d7047a119c2cd41f983f207c40ff8ebe88cf09b423341f99d2207e471245798e0e3982016c6110d7d000e001802c857f000c15f4475800611d208ec003023915de0018b3c8ae7000c44a436f80060dba042c00301090e7e001839e86c7000c1b142f980060be2082c00302090c0e00183028ae3000c38b43a780060e9a09bc003026d1176001845c81bb000c06e456b80061902210c0030841057e001815e85e3000c1784567800618b22acc003119d155e00188be8aa3000c462405980060162024c0030091150600188648a57000c2fe450b8006218a27cc0031f8113d6001885c89e3000c36d44e58006181a06fc00301bd138e001885a809f000c02740d58006035226cc0030dd10666001819889a309448ae44c1800622f2240c38b0045116e13e861101ce0a7a172c20f08b618f417281eb1dba0ad403688a90259116e31e82e503d61c24855829d0ce10a1e0d085b1014e0a1c2e7440781fa2fa21ffc82d1492294a1a4c00308b50cbe2b9806d0052169a196c6230c5613ea195c003034e227a01dc03b201503a606680e88653069c1ff4309806a1de2157c003109d0a7e30782ae832306440b38de68323183c6cd806d032237a429c914919ce15ac58983ab0e9a0a7c6f18fc906c20c246f085cb0556478a14fc7550e52183c6cd914919ce00bc29c856b07020a7a184d14919ce183c6cd81911bd20d846f08237030906460c8852519cd0a7e8e48de0832306446cd8309208d064601584d91bce08042f288bb1b760a7c0c8430989b2379c1208d9b044a1494673856b00661c7c14fc7550e5247246f0838121c1091e0368246835312040d4426b84d615047264003800601a414f830900060d22184c03f00060064195832d068e13ac90c429f80062dfa0e6c507080d064628182290399060e20c84c080070e241c5819103060cbc1948b2300da0c24094827900520a7c85e80028983469c8c744798d5a1acc3e244758db619d20eec6fd03b9105e02284750c9a105a23ac37b0989105e831841688732ac482d441783f621ba1fdc57714d50c3e4f6830f13890f4e0aa8d58870b09e412e823b04f50dfe0ce8a9c86b315c48ee42bf857e23121a1c4751a1d0b8638183c8841b13c456b81ee823700ec10640ef8a3e0dd42a74041875a001408d90bd01de0b847b48fb1003201047b187391cda3d7c067840517250b861b08004823700141b08005075a0b8408d80ef1ed2430c7b1851b10ae39b47af8403200a17bc3a987f1107a3cea08dc00502360d847b1411b82360eb4002841106c23da47af860f08ae39b49098b93019a0202170c3611ed9046e3fa800506c23cea077c3611bdd039642b834f002e006433740ad808e0ddc1ac400587560012006c405001900b65bf85190c02471430e86e108b222fc19d84d10d66475c3338714802300d444c918b0cee1d52006c0cf005a106439b80ee800b00143078e78800b00142c08507046e00cc0e987550e523c847bc8033229235dc3a188811eae0e04080400b880649c2002d149075a3dfc6528d77005600145e590c30242046c30783730702139c27e8e791eae08dc02382e11d6a01540cc83f9052a3dd40e98e151dea1d3404980ac800b0eb47bf8d771bee183c73c82370a0e00ac0368ca51ef2439482880e516fe3e14208880b10562e4c3aa8f75001a0044005873b06860014842809b02aa3f0417384d3087103966fb860f1cf200ac1b9838105c23d5c75a833f008e00c47ba80e51daa093c09f913b210a0d0c0498e1481cb082403e834301ca0aec30686a4868739e40dc8df71dea0334881433589a21acc255411189ea0442056c343015907160e28334851f02d4147437986ee11e202ac0550d31016e36f805a8633069403684c085e3048427142178036085a088c4f90221093603688fa831f063c3914235955210d4552415b8fda195a0abc15b02ae05546ec420b84161bdc37c8b4684172e1c37f8b4a807b00f41c4919b007907b60638028807b00f48a48cf6807b383411a8e0f07a600f43cd8da8807b377c1bf850303da) (ReplayFast.packedGroup 6 0x109c039840d04ee2a041228f931d0a3ddc7a28ed717f21132087c051006e3fdc0918119036201b402a825509ce14cc0f4836d021e021414c83e1081b00a41214401806e006c27a87d7028e12a21b8c1b102160dc2008c501040200420c1c51f030507ee0fd8416806b193401a889922261d4c26f87f119bd0fae89e865c87bf150414f43958bbe13621bcc71b19f10d766cf8da686b33cb41d68f28816f0ee405b4357836622220bfc17f04ed0d4e1d483ad1af10d1e28684f10abd007e14e81630a7a1e3c301829d003e0a440d3849c803f006400f8328866b01b42cf415b9f6200648e24021848a008482c40038006056a0f7c0030fdd0746001874a8273188c31585be821f071c087412b80b207ba069c10b065502ee885846881070804672407b8a1a14ac27d405b80b604aa001c00300f60dcc5bf4003868e000c03d8b7f1f62005c1a38450800702ec1a98389070201ec28c91810c1e3e840018bab17be2fd409c8bce800701ec7d88019002a183c1c483810a3246041ab83350006323463682010a0608cc0e8815c8007020c3d28757000633142008c748007020c3d2872b008e01ec1f580d3098a211420785ab040231046668c69000632e219ac07b1f62006400a860f07120e042578c1d180e305406983790106011c2078c0f0f4a306430e91c50e560cd422c86e100d607ec2ab8c0086af183c1c4838100f614648c08bc7175e2ecc61387a50eae10045d840bb86a60e241c0807b0a3246043078fa106ae05545d8815518da020c02380ba86af12d45d58bdf17ea2f3c28182010b1e0264171435396fe01ea1a3d0bd00f50cbe2f29194827308042cd4083896a12cc09c407b86a610341a38083065e01ec1ae8bcb06ae0eb45f8435780f6020c1a3840d065e01a41a9835d08260f7c2208359102a1d347e48cc106c2322425a84b3072a33341c68bc3008e0ddc1ab4441875a020a209c3ad19410d7603483df096612bc2378bcb01ca0d645f1919b226220546538bb50eaa1f4c1ae864d06f611021a9c40d068e020c197807b06a6325c87487c30eae2f2c0348be3102a302a1a9c40d068e020c197807b06c2104c259919b22620d1465c83531771104e03487a50f421d5c7df90e9075a0d6440a8bcb17cd10361d58082868f0cbc03d83471796104a1a3c083065e01ec1a38bcb06ba104407283ab17c50d7607283ab19390d1e5e58345068e104465a4353a32232021a3c34517cd020e0418cc901060cbc03d8353068e323c1ae8bc9072a0e3466a4395896612bc1ba864d112e309a1aec083065e0d4c1a38c8f01a712d425984af06ee011c069835686a7020c03d841117962fda1a3c08306c232ac1a3803b17910d1e041832f068e0dec8cd8cd4868f01fc041807b096a12c425984af068e13f4287851b19aa307c326820108821f343e887ad0fee0e5426e854e865f0d4c112832f010601ec1c083890716323c66a8cc917921934888860f183d0cbe1a9822506e601ec25984af07020e241c5832f081a11141ae864d08821f347e48c2707560eb4221435d896a12cc6468bc7008e0d5c3d2875707560eb41ae4445896a12cc22287a109c216e464644e1896612bc3268c2708822fb46404445896612bc7df87d121d211043268cb8881b100c2068c81177232e4307864d2222303a197cc85198a2efc61387a50eae0cbc3078c14881b10342228bc301ca0eac5da4445881a0eac25a84b306ba1d347e48139088731f40728c8886bb0d74666832f0c1e30621aec0e50c1e329c1978c0a86a70dcc041807b06a633241c083890716323c66a8bc9184e14043268fc90fe603bc1009047183d0d4e1b9807b096a12cc1a9838107120e2c6468cc5178e011c1ab87a11f7e1f441d58ca706ba110c201840d218632e442b8ccc88870e248748cb901ca0eb4666435d998a12cc25785db08850d4e1c0807b06a619341b984b3095e0d7422284410f9a1eec1d590e918fa320407283ad1911111603d8403081a320464480e5075631f21aec3530c9a0dcc25984af184e1e843e8844486b3302c60c80e5181d0d4e1b98381071632145df8c270f4a1d5c8238c15065f08dc38f40838a2a43841b9835300f60e041c4808306b216da041c389070214541b984b5096212cc257835d190a323403f864d0b7a11043e687cf0f5a204c0418395189a138419786950c2d16f6208920f17bd0d7628a9181096a12cc1ae8c270b730d5c0238bc686bb1e843cf8fc90fa21ebc3f980830b7a16e41ae8c548b73147c2dc45bd86ba314a2dcc5010a2a12cc257864d0882152c20885cb241e450c5ea45b7896612bc6538c7d193a193461387a10fa21104208920f17c516ae2d58baf040630722d5c1ff03fa2f1a2d3c70b0d450d762f288ba80f70d7403d90e119b5166e61387a50e5647221aec60f18460dcc03d8cdb096600cc292838107122f346498cd90402309c17487a50eae027438f407b80f6183c611407b80f6059c66c407b846e01ec25a871f0e9a3f248f183ab19260d84657407b979a031c5e68033046e141c1c6838b19b20eac6578361192601ec4548c4880f7147c25a84b303ea012c7d1807b06b9102e0c888a508150a1600a801d050915362e791050a9916662cc8455834e03f422a443f80360ccc109843e81f7006c07d811906551666898830a88e73ac4035443f9f56)) (q (ReplayFast.packedGroup 6 0x1ee03d8269054a02ac096407b80f609a4066917d0259033603d816c805f00bc7f7884480f708bc06687d700f508be06682ef00da006c28680f701fe08fc2f4822f0aba09ec13c8529010a0ccc109805e847f143411f422f80da14342f490c10b2503ae31982f6819b01b400d82690aaa156c332838f045e09dc125845d077a03ac12e80cd07b103ae036855b01d509de2ad806d01d609a42aa855b0cca197c13b806d04be103213bc06d04ee0b9412982b2881b09e4129840c85df1abc134c66904d1064e177819288671bdc32b909706b50bde17b91d315390c46283875080f7006c2868311239e01ec2ae44258342067447a434982a2351a1a0c4a90505030e62e9257162a0d040618348884301b44ab8599013627d20dacc5d071e06d20d5c0fd0355107e036893c88371b0c36385d682d3090c13b407b8bce01ea070c169069903560c4817d01aa038414f416581fa059207dc07100ea03ea0dac06d05d606d4011441781fa482a1cfc5f3130104ae12a88890255030e1c780c283db07b42cc898283db01b404d890a8233084423f408583da01c408f8119010a2e3a0d7c683035d0bbe3468a0b085a27fa172c2ef00460b9457c8071073e17c40c0825c873f41141cf40c7818e105633982f88827141c68f4049829e0122207c40f0b3204ea207c06d0136245a200c611064e44e20f3d14503cd0ff63ff852687eb0b642a2841b066e1b248c343ef8b320fbc2b6897d092e29e21f7c9cf07ea124c1f78a7287eb273c4c083ef88de420a1abd04d045e0d5a1e7c2130819049e0938b8a879b39ec1008d7a850b006c14243c781fa3672014c02905210d66036840c8187030c2b0413d80da0f62063cf3708f601f2061c38f018d02de06180b6822b045409e42bf830e0afa1a3c63908e9022e210808a822318fc0884343867e1332164c01b082907e60fc86a68513006c5c7412f825e210a138c289059103260648270865307fc8d883ee863f08a448c809f11ed0c365bf86be85f3166417c42ff834616cc27942bd8bca0af217cc98500da15ba177c38f00450b8e37a8530857b158c00f8774851b44c4080421f82ce087c1c583b2843f466c10f4233868608dc1198d5e83cf0f3c3b6873c81e70a3481240b1992202c2063c0c701e617a438583dc81e7031c17585e900f20b8c31490fd105e0ad40f383f505de03cc13c827b057a0972177c2eb05210af615382110a81079e2f484b9018e01e4171801b1536188431383471fd6047c2718b8f041e0af40f3917a857b0bfc349846105790b8e06382eb0bd22a6c7f58079003612f458a88530a22217c82282e3023e138c17582a903120be4107825d22f50b8e175801b0bd22a6c21284bc80f7177403d42bd85060f7215cc0c700f10ace26c905708ba19c2155c6c906190a6e7ea857d074d02160428242852301b482080f907b908e6572823904663a42008c41106f600420fdc37b03f508b623c83108453026c04e813a839f2a0404e82ce837b0c6462d89da819b0ae4859407d80fa35240e7918080fb01f40b38f2a80fb09fc79683c7044a08a403e83811e360ec4726823b1d8e3c4411682a5053600f476f81550b160c7a03ec229078e089413f8f2d07023c6c19f8047030a393411d8ec71e2208b401581bd00fa0a9414d803d1dbe2b640669136845309fc796835907562dfc1148f1c84ff17940ca90e0845b3f842c0835904533cbc0e790c301ca00f479287f51e21012e0258377089e1312071c0e319b907de19d871481bb0ac414f80dd057a0a420cac317070210cc0ca806d0b2d044e089871c832b0f3425383cd00524104573417b83ee05ec0ca41bb84f6085413c4195921a251c169892e81f703ec19440f3818e144401c8ff7105e158487e804d041e0e1205cce530756392a056c64d01dd020e31b91491aa100f60b38ddb0106377429285e5117633946dc8dcf045a183c6cc83fd0a0600f41148b7e8107020c3078d988107059c6ed84ff0106452411b8ce504520eac6e980e5068a3752055c0c7007214442f48819071e136c87e914700f2083c17d408381061e6c1718ddc810702ac6cc840f1bba0eac6e983611ba2020c2e585e91bb645240c28ce48107103c6ee8d990802020c1d58dd306c23744589874d1f9202ac0568ddb229233940ca91e301720aaa056c40f1bba366420080830756374c1b08dd1067e2c4c3a687771f92141c0dc850f105e38d41c68dab0032339440b8523037609fc07980ad1bad09fe1598fc50ad23ffc3a382ef04fe17b41488dbe8107020c2f484128107376c8a480828827143c417838d165d103e20090e08157366411b80ab1bb9100617186bb1bb90b8e1d68dd884530dcc1c4838105c502ae11480ab1b710ff630882b085c737441718dda8497197c210807a841b006c1258575041a0c9a125c01b0bc2092a1f0c6ad0d6613621b6c2670be908362ca86aa82d3084413d410f82fa2f6a055c0ab00da08f43b88762815708f4645407380e601441b8904520ea1f5c12f90a305620c44386839e80e7014403980fd021e1002039c051006e06c400d8169024604640288073041a02ac0f4420d824601cc12f87d70362083c81086cf21da41d4851841e80e7014401b8ff7024604640d8806d00360a7406c81c7053215cc04287d7041a083c81080f90d9e1b3423583fd0192) (ReplayFast.packedGroup 6 0x2462199c06d12610ca603688e0864701b449542fd80da246a17dc06d12490bd6036895085df01b448f42ed80da253a16dc06d12750b3e0368938858f01b44a642c580da240a15fc06d12390a4e036890484f701b4167427980da2592138c06d1289095e036890884ab01b4478423980da248a119c06d125108b6036890e841701b44b741fb80da24b20f8c06d11cd078e03688e2839f01b447941c380da25aa0dfc06d12d906e60368926835f01b449f419b80da250a0c1c06d128d05e603688ee82db01b4475415f80da23e20a0c06d12d104c60368962822f01b44a440f380da2502077c035032e080401b408d82f20f440d7408b99f201ec0458d5103e23442045cea302d9017602e85a680970eb423b4035806a09fc6af4035806a0eb46ad40358c1e03cc2e58d5902ce01b40258bcb16fe0f5c0c88d61006a023442c404b81de3ec400b83811aa6045c1df83731a0200cc2c08167032e012c630864b01160e8c1d08141239d045e68080f30b9635640b3819700da0f741ec837307020ebc6a9851f200a0eac3a68d551f9203941aa84191aad03be1c08d5306e634040b3819700da03ba079c5810c1e08cc6808167032e13fc6ac83ab1aaa0d840728d5310b2355c28f800f1ac242f47d88b7f0322005400b8329078610146a0926f084222c42f583c102bd02361da808a806b34040b38197009600d2045c3ab1aa9012e680889b24de05146af80f3028a357c036813f0756355407c85eb0bbe136409f81450d9a1b64045804b04e60234121404b8672012a07cc14500f205a2046c08d152503ce122824f1046349a029c56903721d1c39a874d0ed2001c02940ef846e00cc28381d30e9e3eec28f8d590a7207246b0864d0a4203bc2a58d171136172c03c81c90b02349c0b48245104501e6127813f04f20b6c19c833b04b614bc03c409f8452027c47940e38d121b5c071905302621872071c06d0c4e073a068cc4b0d0a0372067c2e701f102c60028f34811f166404d89e880bb01ec2d0402980da01742f28279028a00a202ec23d00da097c12a825700ba01b418b876080bb0c5c2f281450036017440883dd0a2a46540e184830e0a0aa426184e520ba40940f282f480bb0c5c0a2801b00ba14d44ac8d2b0162045c0798647019e144c158801b084e078c1e880f5011e0e645ee40cf8c8e05147fd8117163e179416383dd0e16135421382c5019e038c1e840cf828a46840f140a1828a01b403f831708cd01fe03681450bca028413d404b85b6154201bc03704fe398a01bce5d2292340401b837b02ce065a01bc03716fe00dc0fd8e5b1796059c0cb85391cca17bc72e8403229234040c8819b019e060c72b40378b0239748a48d010712065c27f802b0702395c149806d1c9208e43ae87670ff2082c2e58271006e07ec72d4037a292340401581971cba1064025816904f200dc71c8a93037e034472c807f0685012e0cb8e5d2292340470b926f1142012c73290bd032107ee11681fa84e309143bd857f1c56093c70b423983f645241c483811cae065c72e8d010f46330c72d822d81ca0eac72c420ba2920e240cb83811cae07ec28f84ff06e61d9c3fc91c70a9649bc32587b51f6200541169023048a093c3bd8e2a83f70eb472f419b9cca065c72e91491a02064415881fb1082385c8198e38832f45240cb8f15028a3d3c1058005075a3d34861860f09ce13a426481971e2a05140cd926f00aa0aba105c1971e2a05147a78005041606448a48d5d06c23cec0728f4100623d1a105c1971e2a05147a783ad1e99065e8a4819705a204b20cbd14905a2082c0cb889b0335082e8a482d10c320c5c01141e3916a10520cdce611e9e08e4002850722920d846ae8f3b1e8e011c42c815c8217006c7d54079857e02240cc406f85da410201cc6810dd900861dd802105a20d5c01c402180da3fac1dd802103c60a2401c81b3093900e6036806f07b90086036806f07ba1664037806d07760b447de86df0072426413e810b04e215841058021033500e603c803906660e12105c1b3093a0eea0cdc26f0fd2066a052c43b07c501be03780a505de0b44203809b12f60b644f340a587760b44052914906ad02960378939168e068c1058b4b05fa2d1426787e50b520eec04d89d10c16018405f80a5013a0bec57e42fd8776082c5a3806f1272068c1688323099e1f942d482fd22a20ef404d89d0877b2b5c0d3860b01c6018483b888885fb29f40378939107e027417dc263156d066e4bd8a4b14d6066c52942ef92060b644a542e5813610aa10fc2eb043d0aee284841283df18cc0f742b387ee2b3a0f8c1f11a45078637581e0854b193c17c4277a44e174a0c4c4ab03110416082829e849718d4705423f9cde305c712418983ce2d9208fc5430a8e0be2083c553020e3a1a029c50703a5014600a8fb0806f0aec19c833b05f9008601b812300da3fdc02887d704f6119c0368123006e3fdc02887d7004209ec13c811f0a16062403c90dd064e0bec43985fb055208442b8870507b90086036803700a6047c03c8ff700a203f414e87d704f600843568279106608fc24c83dc8043189c2b0862b0c461f5c036801b04f20084439823d042a447429b832c847f01e42858feb029d08be88f9085055105b69428b2682d715f42e041578b16122c65440cd82d6055a055c3ef1d2d)))) (q (q (q (ReplayFast.packedGroup 6 0x430c1b78e0b001a3e32055c09f229201040b380c70406036c32980aa81b72dfc067c5e509ee19cc15240c780d2059c8a480410bca2dfc0028e910e86031a04fc0410bca45240b38c4f00da194c307809f0e8602ae1d982f8813f17940f48d0e80db17942214041808201b41e0828c80830bac03685e902ca09b430783c505a20f0489885e50b320b7402080ab013e033c06d826311962b4a06dc0ab226203bc3728b78819f0594307806d078a17940a484ca813f11bc1868490808301b41e08bcb076a183c2f49131013e1794020810703de036c6b58d9119e60eb40678b7f01ca49f409740db86ea33a46b683ad01e22dfc072812f10563592020c5e903de0dec1bb804101b507be307806d076a0f0489885e9020e027c2f28b35075a45945bf80e5179604bc25b882b1c0a33bc1d88dec82cb027c036859902760b9c1e282d1070623a41fb406d9faa183c2f2824300d902de03a807107b202dc08e406d80da027c0f783cb05ce08a4120846f091a059409d422984520d0a120c2d10be60cec114c22920620f1a0f7cfed11aa0e8a036c06d03de1202036c60f22623f54036423d87de08f41ee809b073d01b62f2806c83df183c7ea8c50806339bc0188e80813f027c2f2860f01d9027e11285f504ce09847ea83c1044a416c79e8691078a17d42f4887103de18bc12082eb044a1664123840301f20c7c2a48c2f013d090689883d519f2090405542619faa0f04898822505a2008a120c5e9044a0fbc89885e50b3a3f541e2836d013a08f61aa85f304ad08861738220817f026c4c040a3814602fa106c20d16c908de2f2820d24f108c675282411c2d08be01a8201032d07a61d58d0483cf128c703415188de012c1d48f2281eb16644ed40f186f60dd46b440e7979606cc4458c2c81b717941bb83611ed5033e6c683771f2103360c9809b04f500960b682ed0cfe0092056c23d0045022e13080cf04e501668a4800b801609fc6a7400b8016183c67f400b801603340e480590016184404580ad049e039c7d88015002e408c0f484ef0b6a088a056c581039201b61218022801716040e489bf00b23544005803d10161d340b38d4d04ca02b46928823075a09146a5883f1a86147c1188d4701ca01b2056c581039226fc02c816704ca002c01e8d510a0e093c01a83ab0d3605546a283db0611002e6a8917f006a35342c081c9137e480c3a987f100b20994283869b00fa002c0118d4710920de4117405982ce35340568058819b42f401e40ad82ce353406d803f007a0064589874d1a4a059c6a685070392160401a824302aa03341d58d4506c203946a18d47067e147c0a88cbd07ce0f9405640db806a016400c803f007a0eac6a28f3d08920eb46a580ad01ca0d22056c7391a8e01f420280f080b33ec402c806d8756351202cc3611a862c4c3a78fbb0a0e3544056807c80ab079c25583a4808f016407a400f81b600ac5e583c9217a087c02383ad0756003c7c0838107123d540028c470402183c73b400f875642f41e4917f2186183c00284e709fa003c02a864d06a60e04733405587023d6a007c005075600ac0078c471cf608dc1c9400f86a2001409183cd04020c4c00780551ce60fe4157404781b616645e583c9024606541e5837322fe430c30784fd084610bc74883811ed6011c222927905ce01b44248ae8888b100c0ae442f8796087c09181950b32193418f82f924f2212403644238c1e42f47ce8e9504020e047b7840307250d4e10082f881b706cc5e583cb032a048c10f90bd0b320f241b980db072a45fc3078c4f1a1e1934019831f044a108c690807906b1036e091819506a600fc85e8373075635d46bd917f21860e043078c4f09ce13ac6b18d050c9a003c11b842f1ae2346406d906907f23e7c27c43c9824606541c483810792110e6b983ab1b110f262bd83c91eca183c1208e8887930eac7a9860f23d208dc1d843a7800a23b41d48f82870f13241d392110331083613181e8835320dc1c3888a831730f463786c90315029e05381a882cb03f45eb80fb02c906d63648c448187189c175820d036a030a15ec35d229249e41d5866082930af40a44039862a00e21e1c68b106502de04380b6872b45246ca418f831e10a2192c2250d810c6621483c882e310a40b841498852052215bc505056d090610091b4839b358c7558e67039a3d620f7c5eb072906f619281ee81f30f0c07c4029848200a207cc31901f206f2050c0a10851110610782a081430514820402980520282214c5e5032a0c72213c5e5237906562f2819481bb03740cc41cf8716313a07cc1a1039d01b603680f880f301b403c409f80da027a00dc01b09ad10960368424810b006c04240e180da03820b4c06d02d10f3e03683ce865b006c196405f8036017a18fc06d063d06f603681bc837701b40dd417f80da05fa05dc01b0175034e00d80d28273006c09c441580da1342195c01b065503d600d80f486c701b41b1415380da054a209c06d10350c0e00d8302881b01b42ff440380da2c6a1fbc06d08510f76036846c870701b41c1417b80da05ea09bc01b026d035e03680d687b3006c56843d7803616921e1c06d18b5051e00d8146877b01b442843bb80da2132013c01b004d0ebe0368906873301b447e438580da23721aac06d12010d0e0368914867701b4488433980da) (ReplayFast.packedGroup 6 0x9a4308860f028a0b4404e81e70af60314569916f04ea140c304874d05161bd432c87771d4e0f4c40e857f207e439a04ecb7f06e607bc14b8269028a02740028ebf1ed63c2c41a8f8c813b2dfc1b9860f1f42063414b8269028a0b4428181d30eaa1cec39487d3013a0af43eb829314da0a1c52a409da33a000422392730a8a01aa017c13900b6420c30781450486188c315801f0c4e126426981ad22923ec45bf801700320efc0a781c50c3a10540cc83e1058600bc27788d680633a240188d0e805f183c0a2824316fe0dcc0f7800d044a09a43138223048a00bc15e8ad324f20eac20285e3062500be0a282f9005e0d7445c809d23d210c42028c171cd102767448431047d00be7d08269028a072c3aa8729013a00bc38c81cd1d5d02760e5874d1f9202741d58d711ae634644128d62813b05146c4809d080a36020e6c1cb0eaa1ca41d8847307560732077c0ef006e00d40cb802f046104e6841914900b605142698705053e01dc86e82dd21ca15c202dc05b03d604b202dc62321061ab482084d300b6030424e812d050a0df403a82a71fca032202dd083003e134c058813900b60f820f7c38116fd01e62a48078813b09a43078da71bfe382c6f88cf51f4210642818393013a0ba20f6c59913be026c0c141eb86fa0ac20f4c06100b105c611280aa824f023c0b88549024d076610a85c0811f023c16341d5848a03220e1c2e70521070604d822c837f026c4bc4057836618ec02b41bb85ce2fa203cc11f03110036006807883730034212418d801a1082070c00d01c1062600681ec830b00342c84127801a049a0bfc00d081d05f600681f682f700340dd4171801a0fea099c00d026505ae006876e82d3003434f4165801a2dea0b0c00d07fd056e00681d882ab00342094151801a27020a4c00d0f7d04fe006861e827b00343124137801a21d2097c00d0e2904a60068a08822b003413c4113801a09c2083c00d13b904160068b7081e300345b540e7801a2cb2071c00d16cd037600681c281b700340df40d1801a06e2067c00d1739033600689ac818f00345b040b1801a118a04fc00d16e502560068b8c803f003435b809f003e025424c8f3d017a09743078168812b031c05886b7012a034406780cc81a31adc2fb8242812b034404a829720cd033600680d105a202c404a813d07720ed403d801f0c4e047407291df019a2b4c11e40d1801a034406380b1063a0da404282a681a30a748c1812c819f097c8d982428193003415040c7801a07ac006813d076a007c3b8800d052e05fc21c909e8173003419a40b1801a025409e83b5003e1ab405891fb02fd02c6006813d003e08ec1a687d705410256006817d030e0a6c35b813d0992007c1dc816b0116011e3078242803f003435986ad0f8a0cb404f852b07c2189c058801f035a04f41cd860f008e0a9c1609075082e1922023c09502c2011a058c6b30d5a1f1419680b1017212641d080171f6102e635986ad0f8a0cb405883bf16fd02c60068397027902ae00681ea813f00341db921f093204f2044c00d08810146008805115a5020e006831c80930124013407d801a04f2028c05113e501b608a82ac80a30acc0fa8ada8083010493c404b894a0322020c69b0023149c3fe83fc801b012c2cc91310c1e0104028870f20fe2f2c44581b30bbe43948288559001a2dfc06e90f109510036025913100a22f2c00881b3025243944458083001a0b742f4860f0bca0c941758fc716fe0342028c04b0b3201443818b7f06310146020800d05ba012c0ea873f0b3244c4041860f0bd20622025d1490106183c2f480410bca012c93c800507561c02025c3cb0096177c2f580510b32020c30785e901de0c6400682dd05d60b9c30785e5022608641318243027e096c044834b055e0412028c00d05d60f2c02580830bd2183c2ef85eb0a32115407785670a32003416e82eb05ce052455a834f04c63092025d1490bbe17ac22a83cb0106003416e860f0bd201042f285cb064a012c15185191f424144028806d09563ec434a86ad115e005400c91c50aae04dc2b283ab06220c4a036c5e5010617a4006860f0a320b741e582eb0022159c1a786bd0d12005407181c10419014600682a30c1e17a404180ef05ba1794192824b02aa04ec0288236809701042f285e90bd611541e5804b02e20e9a025c0830c1e00442f480410bca1934025807d040201b203ec5e500f9020e00682e705a2020c1e584550479020e006859905ce0b4404183c50479020e008913101062f2c00682eb05f210dc2cc81d511160cf41d740838b32054a03ec3ab072901b61d58e9480970f347c240118bd2003416880410bca183c2bd801113924524036820100960884136830b0479012e2f28041079617a41e2860f1392172c008857b229201b40c280e71eca0eac7a940118bca47aa006d14900821794006800b02ce012c1e5806917962dfc03e80b9007a020c00880b080970104006804b080e12ac20391490bca04b485e82e0809717940a8804b1e650036006853922920ecc04f800d040614e48a4804105f2194c1b480ce801b02ac02085e502ce0e9c0068167079601040c6867318ba415c0ad8e70801b02ac240826d22920034370817b082e0b92006c5df0bd6179405580410702059c0028f6b1f0615ec1e58373013e452415687431fa2)) (q (ReplayFast.packedGroup 6 0x2440cb811f0292026c06e4003800e268c03c80070b3200641b98091019202ac002804d009e00240018385130e068401283d1023210ac0318038804b0684029400380120dcc0488007009a01e40cb800505b20324055804f0df20c8403c85990032015c03280d702321b2c0f182550c6619fc012816f00ce195c001881d0b621df40b6915503b60382033c61508190096319800505b21be41908207247603ac0ed878d0d3a1a6c07081d10b620092032c2d90df206841fa80638d36147202bc00505b2166400c815f04b210f44fc400986e6024400380c9009a013c00286f900f2166400c819d00120c6c02b82d9040e07740ed87931012107404d80d701c20bd202bc005063600640e0404f800a1be403c8599003206240dc82d9066e081c3c8879503b6208439880570896018c027809480c70014070813f032d015e16c8019009e036a026c0050df201e40038599003201340c481b900ca0b6419b80db0f222084027c281031901360028007009a0b44027806100f2166400c83731796222c02b88db06fe057c0bc86310211015e21b813102f20c6c0ce80538b1609da027c061000a06cc2cc837300ca096421b8bcb22ce0cf2026c06106e60402004c079001100e60da82f6803b0dcc0e14013945a097c51e400f803a0ac2004c3730122065a003c3730105001610f8005000e03d400280070136066a003c1ed009a003c0ba81710a8a004c19d841f0876013c26387e30fca208440482e305fa002408b800701e60fac21d807703f616c416d835f035e046401c4009887618542c582ab0439001e0098175009a107c21d804f098e1f9440482e305fa1f8c410807703f61f7c3c0875f02e20cec1dd83bd0a8a003c1b980050852050c05c80f903e20ccc16e89bb1556106c04e86c90b5a162410e86110c260c9c296873521da3ef4392876904fa076c0f2813500a6001c00480670409013e243848908e2045c0f8814301e5004e0028013090a05cc23e848d02862752009c1a3009a05d42a286fb001e001481d8ca923e61f8c3f290ff0b12161436485af0f9216a403180970136024c03e804f05a20b5c02b8ec50c22021c4ea886910da26d4309835f0e6a275c0818012810f0b4407e81eb07e1015e21d840713a9013e0d1804d02ea15140078be1031610ec1f18b5313aa02d407d8416809b01340c28107001e03f420b810d00ea01c40b1832a809b0614083800501e2044c0d1817102fe013406491410286038a026c105018e18c40c28107031a001407881130346027c36980fd034e0b44896813680731f1c199401d98560a9a00ac37d01cd003e041800582ea05c400c8005035a00540308599001e151c0328117083e07c419d8495043e02440c1843d0c2a00740d784ad104e207c3e5878b100204e401c817701e5007630a81b3021a21f47cb400f800a0b3c04d800e802b013400a801d000a05840488d870366459c5ae404d836600743858015035a001400c817502ce2dfc05882270ce6321c0a280c9016a13041a28d7f1afa33b46c18d810a8e10440b2403b81560fa4064401d800a2f2a00ac21f000a06cc0ba809102c213b401d811b009a013c055822503660df484d918d112213ac5ae856b05963a1c7cb8f89024620ac702400f8b322742002c599001e001400c8175077e066400a801d16ea2da40c180a716a100760df858b0a7e20343c5809b05b6127c0794015820e27844e980c513b1003e00c80050b320d02002c1c5036604340028015003a01c414283650222072c8b6907907ad00160e2810d0366001444581cb016e0fcc01f814709f2021c013400582ea071400781ed025602ec2cc838d024602bc02b8004825706cc814807500e2051c27c8181019102ee0e29087036600640c78175017640a41be838d00ea01c40fc81470256032205dc1c5035202bc05b8457070245b205bc10d0366477c1b2828901fe02ec1ce8386815f04340d983bf111602dc03a80af23fe0e8a0d4c1c5001e07b408685990032063c0ba81cb00c20e340e780578a8a0662007c3ed0506015c0d48457001d05de0bb80c88397223400790b2838b071410f81ec838b06b42cc8019077e1bd40ba8545015603240e281bf0b16125c2e98805100223fc365809b0665071637a854513c2275c4e989d50c621e1c2188615165506fe04d8116835b16640ccc107030b026c08941778d960cca053c67f014d031606282de82eb0d542cc81be81cf212406440e381c60634063840901cd04be0978566828305c4173829102e1028e2bf80a303bd01e63258078822b05042c6811481db0b9c055407f8c1e01fc112821a80ff089403f80ec829f06142a28132827318c42188174818b05dc40640bda2021f8440087410fbe1e042478681062a0bcc5f5845b20a902e60a69016805b11bc01640a9a0ae01ec58a406380c6028a04ec53b0b5e2e4203bc63305ae151432d4045848a022a00cd083008a006424c8bcb077e003c05e80a9055d016e1c082f0808b00c400c8705217a452430780770d720d5c1c84031a41e0062017c57f008a128200cc05b0272006414b80b907861f5c06440198172016c09c82972106188c3158269003e183c0a28499097e08941218209001a00bc8a48fb116fe07bc00b8019077e071430e83e10c5e02741ae803123d20eac28b409d96fe0dcc0f7818d052e) (ReplayFast.packedGroup 6 0xe2c00080370002002c09680f701fe41340648181080e21241ac8cf903b2003410982f907a20a2402f826b06ce0cb2006c0ab0192084418386d90075002e000860f05a2002c173800d05d600240088e5d071616644d280190975004600582e7001a0bac00480c9000a062405580610c1e0b4400b80150b320b140d085cf0f2a1cc47fe8a5f01c22974008401780160b9c00681250192183c05583cf00ea01c401382eb0486115410a821104a2047406f80d500220f4400c862b06060ab2008c001006d0036055800b002200043078d091d0e090c006802b1c3e005c1758008802f019406440118022002c00b801d05d61ef200ec0170546006407e80010c1e0bac00482f909761fea00bc01d0c1e090c064800d0426094400b8289018601b200ec0190c1e090c064801780020a8c307821105d603f417c83d10ff50046055830b0192002c17582f900120b743078fa1048a001412188490422004400b802d15e210ec52640178002065c01a802f1c2d0046000801907a200da005c0ed05ce002c00080c905d600243078037008e084403b400b8016011c17382eb01920944006800904260844185803f0216183c9378001007e0014307927905460b4409082f101ee0abc14483510092004435f845f07560c4a008c0d704de04f42a680b30081002e173800b008e0324108800d05d6183c937927915a60c2c008800107560eb4189801f16c90046000822b02a2369473f8405138d002e17380010c1e011c006801124de49e456982d1000a032410882130016006419880c30d7e0c9c23783ab0be60c4c1b180830b46039487b864d0af2064a005c0c90422183c0068011053e49bc000860f1f420b74175830b232e05442bc8da5056e39fa000c00b028a00048a481c90142065405680c9055210a40188513065e051421380b100ba0a3a005c00b217a005a005c00b0111005e0e4800b00020aa2005c0ed00160724121914902ce003493c90050eaa1cec019800d02ce024400082e70192094404080e9009e016c5e5400b801645240e4803f1796018c07b82e7110a02ac07383cf0702017a005c001001609a414f400b80024524872905105ce032405580171072452417380ab061603240b882eb00120724121884904a6002c00c83d102a60e04077400b8c220b9c002817105d60be416e818905a245240e4808301f205541c08039001603bc0a8911d005a44ec156401780020a7a005c5191f62007c5bf8017239e0e8c1db83bf025d000600080ab05ce02ac82084290016120403e400b811609140b39149039233e410d805880030004173800104be06c48a4800b209a40342a8400b82ce4524132804c800308940b39149039203240058145052a0a5c073824305763e84128821103a61d543a9873b0e521fc417582dd0b3200248cb8029003206cc00e85770bda0004008802500a2186a000c3d1006a102c000806a805303240e4800b028a090c10882dd232e452414b859905d6089414a8fa102ce0aec0e987550e76094c07382d100520c9c35f905308de010c048804f00a22152021c2f9055a00b4205836a8053465c14b829502ce09f48a481c902fa0f7c065801d233a01442058305011900760c8804f07a1002e064816722920724044803f01b2002c00e80290366090c21f8187216500760b39149039233e400e884906b21862005c089053a00fc00280c9044a059c13e9149039210a41218849057605ec00e82110426071c10f800901fa010c17c809302ba00d4441800a80b3025c04a8058812f45240ff81fd1a5a208c6c8409584023cd44118ec8812710a453e85fb055a0b240464091a29208ba027d1490392013a016c00508ca0f440168af0811b0234002404f809e08043bf4089a29204b2043c1b305621c2c7f38629021e030405485f1001e0d1c10b407d8282001c50e4079856a003a03bc38b010600642cc826e80df0324004802080cf097c0014065848a00ba031c04d0191015e21d842d019d014e0988435041501362cc89a3000606243eb804d00a60e1417f898680a7268c3eb804d0006067c0c485b3013613cc116404d84ae166405f400380060132016c1a5097e10a431982d523a200b45cb4003800602241198599013626ba001c00301a2026c2cc80cc8007014c2a280030852166402b82fb013626aa02bc0c90b32015c194819f0f0a123436485b120760bbc3f288090ba6162c191877105a22f8421984010471015e06485990346026c0ab89b10ee20b44052818a8007192c0018599057e026c4d3405393460322027cda51b6607cc679404d8192013451d804f12e6006451e818900de0be400481b7146628e41f1861509360efc51a404f81360e62026c0c907c616644b983990346062437d808b044a21dc43d848906b61f943f385a90362083c3eb82f9147a10ec04e80bd0c2a07845188ec50b0e160c2e68727145e06f434b867f0cf6114c51c87470eb637e40a6874d014608ec2a88bf31c2d010655f830e804b0104937400986e6001c2dd8008803b08ec1278cf88013007400280ab0192000c0038599003200940a28009139a08440234025803a001405580c900060be4003859900320dcc0488009139a0464365821106020094026831b173e2e6c5928ba305a6306a026c9ff13ee10ac60d8a04804b0dcc093831b02910026001859906e6))) (q (q (ReplayFast.packedGroup 4 0xdc404d802f0356003a003c02106fa008c00f801c80030064010837d0066000c00a801305f2068c000861100520fbc0f04005803200840198003001a00ac10f8007001200142a281e900ea01c416b800b0e4e034c0138196806f10a40948a0d1416163432980248007000c02240358006053a019c00302fd00c60018234805f000c09d4029800604ca013c0030599008e001815a8043000c011401f800617e200cc00301550056001824c8023000c19c400d8006289a005c003154d00260018af2800b2b34001c01100d2000c0088bca8007002c002820f03aa000c2148011005604b408782b9002a003403c40058016004414880110012002c158807b000600140378027007a007c0b585f3080e05640b440038016004400c89a30b32075400282b100f6021c0048003011e009c00f831b02d1002e0a2800b049200460b3802f01fa00bc008837d010900460088031005e019c010802919f2075c86140298022019c01881b120421b3c017803305322304826802880670044018806700421f5c820805480630c5c0054011843e0042017c31700160e2c0964011862e0042010c2450099000e0108002805b01cc0014001800209aa015c181000500a61228550804f0004728402580023a4200fc0011c9100760008e86802f000474440118c1e) (ReplayFast.packedGroup 2 0x26401b400588520be4002865300520092002c1890852007401a8016800300041c68020800300643eb801900420df4001800503620304015821f0002001c00d81e90016043c1b884f9001a0024008400d8066151416b80310039002e00c802b00420df407e84f5005a052c0254009803200840d880c106fa)) (q (ReplayFast.packedGroup 1 0x6403f814103620304010801b00561f5c0f4837d0852087c002800b059607e40878371037613e400380090b1a015c0c6400980a602648ac4007822a) (ReplayFast.packedGroup 0 0x320b9c00c9041000600040a08021071e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25175 : (runProg 6 (evenMask 217) (s25175,get4 s25175 0) p25175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h38 h70 h76 h84 h88 h90 h94 h98 h102 h104 h106 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,Z5183,Z986,Z986⟩,⟨Z2137,Z6171,Z2137,Z2137⟩,⟨(R u113 Z2946 113),Z7162,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4210 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1256 u26 26),(R Z5301 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u38 Z2357 38),Z6579,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3128 63),Z7281,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R Z4773 u84 84),Z512,Z512⟩,⟨(R Z1494 u94 94),Z5458,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6753 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R Z7623 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5069 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5775,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨Z2753,Z6872,Z2753,Z2753⟩,⟨Z3589,Z7814,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1074,(R (R Z5201 u84 84) u106 106),Z1074,Z1074⟩,⟨Z2235,Z6228,Z2235,Z2235⟩,⟨(R u90 Z2995 90),Z7184,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R u90 Z1329 90),Z5342,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6615,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3198,Z7341,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z603 76),(R Z4806 u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6777,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,Z7664,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z766 15),Z5087,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5865,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2801,Z7047,Z2801,Z2801⟩,Z3647⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3885,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u88 Z1115 88),(R Z5237 u84 84),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2263,Z6283,Z2263,Z2263⟩,⟨(R u127 Z3057 127),(R Z7222 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4510,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1376,Z5370,Z1376,Z1376⟩,⟨Z2466,(R Z6675 u108 108),Z2466,Z2466⟩,⟨(R Z3229 u94 94),Z7396,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4854,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5707,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2656,(R Z6818 u94 94),Z2656,Z2656⟩,⟨Z3452,(R Z7720 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5127,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2062 104),(R Z6012 u108 108),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2847 127),Z7098,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3704⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,⟨(R u88 Z1211 88),(R (R Z5270 u84 84) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2331,Z6460,Z2331,Z2331⟩,⟨Z3101,(R Z7245 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z449 65),Z4753,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1426 76),(R Z5399 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2518 49),Z6732,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z7585 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z710,Z4892,Z710,Z710⟩,⟨Z1798,Z5740,Z1798,Z1798⟩,⟨(R Z2698 u84 84),(R Z6838 u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3517,(R Z7787 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z941,Z5147,Z941,Z941⟩,⟨Z2084,Z6136,Z2084,Z2084⟩,⟨(R u88 Z2898 88),(R Z7119 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z5187,Z1023,Z1023⟩,⟨Z2143,Z6200,Z2143,Z2143⟩,⟨(R u113 Z2955 113),(R Z7166 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4238 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),(R Z5309 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2361,Z6587,Z2361,Z2361⟩,⟨(R u127 Z3153 127),(R Z7285 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4780 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,(R Z5489 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z6759 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z7629,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5073,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u98 Z1856 98) 104),Z5785,(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R u38 Z2765 38),(R Z6876 u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3602,(R Z7834 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R u6 Z1082 6),(R Z5205 u84 84),(R u6 Z1082 6),(R u6 Z1082 6)⟩,⟨(R Z2240 u108 108),Z6244,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3006 90),Z7190,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4342 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5350,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6620,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3203,(R Z7350 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4811,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5656 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),Z6785,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R Z7678 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z786 79),(R Z5095 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 (R u6 Z1933 6) 38),Z5882,(R u38 (R u6 Z1933 6) 38),(R u38 (R u6 Z1933 6) 38)⟩,⟨(R Z2805 u102 102),Z7052,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3990,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1142,(R Z5247 u84 84),Z1142,Z1142⟩,⟨Z2295,Z6291,Z2295,Z2295⟩,⟨Z3068,(R Z7227 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4534,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,(R Z5375 u106 106),Z1388,Z1388⟩,⟨(R Z2476 u40 40),(R Z6683 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3241 63),Z7431,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4858,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),Z5714,(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u102 102) u106 106)⟩,⟨Z2667,(R Z6824 u108 108),Z2667,Z2667⟩,⟨Z3462,(R (R Z7725 u94 94) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z864,Z5134,Z864,Z864⟩,⟨(R u104 Z2066 104),Z6023,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2855,Z7103,Z2855,Z2855⟩,Z3719⟩⟩,⟨⟨⟨Z164,Z4145,Z164,Z164⟩,⟨(R u88 Z1218 88),(R Z5275 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2344,Z6483,Z2344,Z2344⟩,⟨Z3112,Z7259,Z3112,Z3112⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4758,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1433 90),Z5404,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2526 113),Z6739,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z7600 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4900,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1812 u97 97),Z5745,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u49 Z2707 49),Z6852,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,Z7791,Z3525,Z3525⟩⟩,⟨⟨(R Z964 u84 84),Z5156,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2104,Z6148,Z2104,Z2104⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7126 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3842,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,Z5191,Z1051,Z1051⟩,⟨Z2152,Z6212,Z2152,Z2152⟩,⟨Z2965,Z7173,Z2965,Z2965⟩⟩,⟨⟨(R u6 Z249 6),Z4266,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1287,Z5315,Z1287,Z1287⟩,⟨(R u38 Z2365 38),Z6596,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3166 127),Z7290,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4788,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R Z5493 u106 106),Z1508,Z1508⟩,⟨(R u113 Z2571 113),Z6763,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3299 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5078,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R Z5843 u106 106),Z1871,Z1871⟩,⟨(R u38 Z2773 38),Z6881,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3616,(R Z7843 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3874,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1086 6),(R Z5210 u84 84),(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨Z2245,Z6258,Z2245,Z2245⟩,⟨(R u63 Z3024 63),(R Z7197 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4362,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z5356 u106 106),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6628,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,Z7368,Z3214,Z3214⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4838,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1628 u24 24),Z5662,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6807 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,Z7682,Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5101,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2001 u40 40),(R Z5987 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),(R Z7063 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R Z5257 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2316,(R Z6330 u108 108),Z2316,Z2316⟩,⟨Z3087,Z7235,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z5380,Z1394,Z1394⟩,⟨(R u104 Z2494 104),Z6696,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3250 127),(R Z7442 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,Z4882,Z671,Z671⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨Z2673,Z6828,Z2673,Z2673⟩,⟨Z3491,(R Z7731 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z888 u26 26),Z5138,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2076 104),Z6106,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2880 u40 40),Z7109,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3729⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4178,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1228 88),(R (R Z5293 u84 84) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2349,(R Z6504 u94 94),Z2349,Z2349⟩,⟨(R Z3120 u108 108),Z7264,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4763,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1452,Z5412,Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6744,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z7606,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5057 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1817 u97 97),Z5750,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2732 113),Z6857,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,(R Z7803 u108 108),Z3542,Z3542⟩⟩,⟨⟨Z972,(R Z5173 u106 106),Z972,Z972⟩,⟨Z2121,Z6155,Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z7143,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3849,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,(R Z5196 u84 84),Z1063,Z1063⟩,⟨Z2191,Z6219,Z2191,Z2191⟩,⟨(R Z2989 u26 26),Z7179,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u6 Z261 6),Z4294,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u90 Z1322 90),Z5323,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2377,Z6608,Z2377,Z2377⟩,⟨Z3194,(R Z7332 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z593 76),Z4797,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1515,(R Z5601 u106 106),Z1515,Z1515⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6771,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3318,(R Z7642 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z757 79),Z5083,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R Z5849 u106 106),Z1912,Z1912⟩,⟨Z2790,Z7041,Z2790,Z2790⟩,⟨Z3620,(R Z7848 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u6 Z1096 6),(R Z5217 u84 84),(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨Z2253,(R Z6274 u108 108),Z2253,Z2253⟩,⟨(R u127 Z3049 127),(R Z7216 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4454,Z353,Z353⟩,⟨Z1366,Z5365,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6663,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3225 u94 94),(R Z7389 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z630 15),Z4849,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1649 88),Z5702,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2647,(R Z6813 u108 108),Z2647,Z2647⟩,⟨Z3417,(R Z7701 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5122,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2007 104),Z6007,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2837 127),Z7070,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1165 88),(R Z5265 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2327,Z6416,Z2327,Z2327⟩,⟨Z3094,(R Z7240 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z440 65),Z4710,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5392,Z1412,Z1412⟩,⟨(R u49 Z2510 49),Z6707,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R Z7481 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z4887 u106 106),Z690,Z690⟩,⟨Z1788,(R Z5736 u106 106),Z1788,Z1788⟩,⟨Z2687,(R (R Z6834 u94 94) u108 108),Z2687,Z2687⟩,⟨Z3498,Z7774,Z3498,Z3498⟩⟩,⟨⟨(R Z913 u84 84),Z5143,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6117,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7114,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3738⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4194 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5297 u84 84) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u38 Z2353 38),(R Z6522 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3124,Z7269,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z491 90),Z4767,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,Z5417,Z1490,Z1490⟩,⟨(R u113 Z2538 113),Z6748,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),(R Z7618 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5062 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R Z5770 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6861,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,(R Z7809 u108 108),Z3559,Z3559⟩⟩,⟨⟨Z979,(R Z5177 u106 106),Z979,Z979⟩,⟨(R (R Z2131 u97 97) u106 106),Z6164,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u49 Z2930 49),Z7150,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z990,Z5184,Z990,Z990⟩,⟨Z2139,(R Z6190 u94 94),Z2139,Z2139⟩,⟨(R u113 Z2947 113),(R Z7163 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4214 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1257 u26 26),(R Z5303 u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2358,Z6580,Z2358,Z2358⟩,⟨(R u63 Z3140 63),Z7282,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4774 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1495 u94 94),(R Z5466 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2545 49),Z6755,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R Z7624 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5070 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u98 Z1848 98),Z5777,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2755,Z6873,Z2755,Z2755⟩,⟨Z3591,Z7815,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,(R Z5202 u84 84),Z1075,Z1075⟩,⟨(R Z2236 u108 108),Z6231,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z2998 90),Z7185,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z305 15),Z4322,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1330 90),(R Z5345 u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6616,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3199,Z7342,Z3199,Z3199⟩⟩,⟨⟨(R u76 Z605 76),Z4807,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5648,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6778,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z7665,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z767 15),Z5090,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z5868,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z2802 u102 102),(R Z7048 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,⟨(R (R Z1127 u70 70) u94 94),(R Z5243 u84 84),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨(R Z2264 u12 12),Z6286,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3061 127),Z7223,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4522,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1377,Z5371,Z1377,Z1377⟩,⟨Z2467,(R Z6676 u108 108),Z2467,Z2467⟩,⟨(R u63 Z3232 63),(R Z7418 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4855,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,Z6820,Z2664,Z2664⟩,⟨Z3456,(R Z7722 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5128,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2063 104),Z6015,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2849 127),Z7099,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3706⟩⟩,⟨⟨⟨Z147,Z4130,Z147,Z147⟩,⟨(R u88 Z1212 88),(R Z5271 u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2341,(R Z6474 u108 108),Z2341,Z2341⟩,⟨Z3106,(R Z7246 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),Z4755,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1427,(R Z5400 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2522 49),Z6735,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3259 127),(R Z7587 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4893,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1799,Z5741,Z1799,Z1799⟩,⟨(R Z2699 u84 84),Z6848,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3521,(R Z7788 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z960,Z5153,Z960,Z960⟩,⟨Z2087,Z6139,Z2087,Z2087⟩,⟨(R u88 Z2900 88),(R Z7120 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1044,Z5188,Z1044,Z1044⟩,⟨Z2146,Z6203,Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z7170,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4242 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1264 90),(R Z5310 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2362 38),Z6588,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3154 127),(R Z7286 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4781 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1502,(R Z5490 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2568 113),Z6760,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),Z7630,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5075,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5788,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u38 Z2767 38),(R Z6877 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3613,Z7838,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3866,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1083,(R Z5206 u84 84),Z1083,Z1083⟩,⟨Z2241,Z6246,Z2241,Z2241⟩,⟨(R u90 Z3009 90),(R Z7191 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4350,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5351,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6623,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3208,Z7362,Z3208,Z3208⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4812,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5659,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z6789,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,(R Z7679 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z787 79),Z5098,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 (R u6 Z1934 6) 38),Z5959,(R u38 (R u6 Z1934 6) 38),(R u38 (R u6 Z1934 6) 38)⟩,⟨Z2806,Z7056,Z2806,Z2806⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z5248 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,Z6292,Z2300,Z2300⟩,⟨Z3071,Z7230,Z3071,Z3071⟩⟩,⟨⟨Z406,Z4538,Z406,Z406⟩,⟨Z1389,Z5376,Z1389,Z1389⟩,⟨Z2477,(R Z6686 u108 108),Z2477,Z2477⟩,⟨(R u63 Z3247 63),Z7432,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4866,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5715,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2668,Z6825,Z2668,Z2668⟩,⟨Z3465,(R (R Z7726 u94 94) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z885 u26 26),Z5135,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z2073 104),Z6024,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2859,Z7104,Z2859,Z2859⟩,Z3722⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4146,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1222 88),(R Z5276 u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2345,Z6488,Z2345,Z2345⟩,⟨Z3115,(R Z7260 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z481 u12 12),Z4760,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5406,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u113 Z2527 113),Z6740,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,Z7601,Z3264,Z3264⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4901,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1813 u97 97),Z5747,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2719 49),Z6853,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,Z7794,Z3536,Z3536⟩⟩,⟨⟨(R Z965 u84 84),Z5170,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2105,(R Z6150 u108 108),Z2105,Z2105⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7127 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1052,Z5192,Z1052,Z1052⟩,⟨Z2155,(R Z6214 u108 108),Z2155,Z2155⟩,⟨Z2968,Z7175,Z2968,Z2968⟩⟩,⟨⟨(R u38 (R u6 Z251 6) 38),Z4270,(R u38 (R u6 Z251 6) 38),(R u38 (R u6 Z251 6) 38)⟩,⟨(R u90 Z1316 90),Z5316,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u38 Z2366 38),Z6599,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3175,Z7291,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),Z4789,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,Z5594,Z1509,Z1509⟩,⟨(R u113 Z2572 113),Z6764,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3300 127),(R Z7639 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5080,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1873 38),(R Z5845 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2775,Z6882,Z2775,Z2775⟩,⟨Z3617,(R Z7845 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3875,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1093 6),(R Z5212 u84 84),(R u6 Z1093 6),(R u6 Z1093 6)⟩,⟨Z2247,Z6260,Z2247,Z2247⟩,⟨(R u63 Z3025 63),Z7198,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4366,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z5359,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6654 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,Z7371,Z3215,Z3215⟩⟩,⟨⟨Z618,(R Z4842 u106 106),Z618,Z618⟩,⟨Z1629,Z5671,Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6809,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,Z7683,Z3399,Z3399⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5115,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2002 u40 40),Z5995,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),Z7065,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R Z5258 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2318,(R Z6331 u108 108),Z2318,Z2318⟩,⟨Z3091,Z7236,Z3091,Z3091⟩⟩,⟨⟨Z429,(R Z4561 u106 106),Z429,Z429⟩,⟨Z1399,Z5381,Z1399,Z1399⟩,⟨(R u104 Z2495 104),Z6700,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3251 127),Z7459,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u6 Z686 6),(R Z4883 u106 106),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1770,(R Z5732 u106 106),Z1770,Z1770⟩,⟨Z2678,(R Z6830 u94 94),Z2678,Z2678⟩,⟨Z3493,(R Z7771 u108 108),Z3493,Z3493⟩⟩,⟨⟨(R Z889 u26 26),Z5140,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6108,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7110,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3730⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4182,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5294 u84 84) u106 106),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u38 Z2350 38),(R (R Z6514 u94 94) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3121 u108 108),Z7266,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4764,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1470,Z5413,Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6745,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R Z7607 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z5058 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1818,Z5751,Z1818,Z1818⟩,⟨(R u113 Z2733 113),(R Z6858 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3543,Z7804,Z3543,Z3543⟩⟩,⟨⟨Z973,(R Z5174 u106 106),Z973,Z973⟩,⟨Z2122,Z6156,Z2122,Z2122⟩,⟨(R u49 Z2926 49),Z7144,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,(R Z5197 u84 84),Z1070,Z1070⟩,⟨Z2209,Z6220,Z2209,Z2209⟩,⟨(R Z2990 u26 26),Z7180,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u38 (R u6 Z262 6) 38),Z4298,(R u38 (R u6 Z262 6) 38),(R u38 (R u6 Z262 6) 38)⟩,⟨(R u90 Z1323 90),Z5325,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2378,(R Z6610 u108 108),Z2378,Z2378⟩,⟨Z3195,(R Z7338 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z594 76),Z4802,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1516,Z5605,Z1516,Z1516⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z6774 u108 108),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3319,(R Z7655 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z760 15),Z5084,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R Z5852 u106 106),Z1913,Z1913⟩,⟨Z2794,(R Z7042 u94 94),Z2794,Z2794⟩,⟨Z3642,Z7849,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3881,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u88 Z1103 88),(R Z5218 u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2254,(R Z6276 u108 108),Z2254,Z2254⟩,⟨(R u127 Z3050 127),Z7218,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u6 Z354 6),Z4458,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1369,(R Z5366 u106 106),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6668,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3226 u94 94),(R Z7391 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4851,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1650 88),Z5703,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2652,Z6814,Z2652,Z2652⟩,⟨Z3418,(R Z7702 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5123,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2009 104),Z6008,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2840 127),(R Z7071 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z5266 u84 84),Z1167,Z1167⟩,⟨Z2328,(R Z6430 u108 108),Z2328,Z2328⟩,⟨Z3096,(R Z7242 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z441 65),Z4726,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1421 90),Z5393,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2511 49),Z6711,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z7484,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u6 Z691 6),(R Z4888 u106 106),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1789,(R Z5737 u106 106),Z1789,Z1789⟩,⟨Z2690,(R Z6835 u94 94),Z2690,Z2690⟩,⟨Z3500,Z7775,Z3500,Z3500⟩⟩,⟨⟨Z917,Z5144,Z917,Z917⟩,⟨(R u104 Z2081 104),Z6119,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u88 Z2889 88),Z7115,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3739⟩⟩,⟨⟨⟨Z194,(R Z4195 u84 84),Z194,Z194⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5298 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2354,(R Z6528 u94 94),Z2354,Z2354⟩,⟨(R u63 Z3125 63),Z7271,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4768 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1491,(R Z5436 u106 106),Z1491,Z1491⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6749,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3272 63),Z7619,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5063 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1838,(R Z5771 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2744 113),Z6862,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,(R Z7810 u108 108),Z3561,Z3561⟩⟩,⟨⟨Z980,Z5179,Z980,Z980⟩,⟨(R (R Z2133 u97 97) u106 106),Z6166,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u49 Z2932 49),Z7151,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z993 u24 24),Z5185,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2140,(R Z6192 u94 94),Z2140,Z2140⟩,⟨(R u113 Z2952 113),(R Z7164 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4222 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),(R Z5307 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2359 38),(R Z6583 u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3151 127),(R Z7283 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4777 u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),(R Z5481 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),Z6756,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),(R Z7626 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5071 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1850 104),Z5783,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u38 Z2756 38),(R Z6874 u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3595,Z7816,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5203 u84 84),Z1076,Z1076⟩,⟨(R Z2237 u108 108),Z6234,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3002,Z7186,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z308 15),Z4326,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1334 90),Z5346,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2397 u106 106),Z6618,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3200,(R Z7344 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z608 76),Z4809,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5652,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z6781,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,(R Z7673 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z768 15),Z5091,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z5869,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R Z2803 u102 102),Z7050,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3982 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R Z5244 u84 84),Z1129,Z1129⟩,⟨(R Z2267 u12 12),Z6288,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3062 127),Z7224,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4526 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1381,Z5372,Z1381,Z1381⟩,⟨Z2470,(R Z6679 u108 108),Z2470,Z2470⟩,⟨(R u63 Z3234 63),Z7426,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4856,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u98 Z1754 98),Z5711,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2665,Z6821,Z2665,Z2665⟩,⟨Z3458,(R (R Z7723 u94 94) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5130,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2064 104),Z6016,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2850 127),Z7101,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3710⟩⟩,⟨⟨⟨Z160,Z4138,Z160,Z160⟩,⟨(R u88 Z1216 88),(R Z5273 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2342,(R Z6476 u108 108),Z2342,Z2342⟩,⟨Z3108,(R Z7247 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),Z4756,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1430 76),(R Z5401 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2524 49),Z6736,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z7597,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4898,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1800,Z5743,Z1800,Z1800⟩,⟨Z2700,Z6850,Z2700,Z2700⟩,⟨Z3522,(R Z7789 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z961,Z5154,Z961,Z961⟩,⟨Z2089,Z6140,Z2089,Z2089⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7123 u94 94) u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,Z5189,Z1046,Z1046⟩,⟨Z2148,Z6204,Z2148,Z2148⟩,⟨(R u113 Z2958 113),Z7171,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4246 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1265 90),(R Z5311 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2363 38),Z6591,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3163 127),Z7287,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4782 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1503,(R Z5491 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2569 113),Z6761,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),Z7631,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5076,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u98 Z1860 98),Z5836,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2768,Z6878,Z2768,Z2768⟩,⟨Z3614,Z7840,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u6 Z1084 6),(R Z5207 u84 84),(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨Z2243,Z6248,Z2243,Z2243⟩,⟨(R Z3012 u106 106),Z7193,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4354,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1338 90),Z5352,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2401,Z6624,Z2401,Z2401⟩,⟨Z3209,(R Z7365 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4827,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6790,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z7680 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z788 79),Z5099,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 (R u6 Z1944 6) 38),Z5960,(R u38 (R u6 Z1944 6) 38),(R u38 (R u6 Z1944 6) 38)⟩,⟨(R u63 Z2808 63),Z7060,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4005,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R Z5251 u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2303,Z6315,Z2303,Z2303⟩,⟨Z3085,(R Z7233 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z414 1),Z4542,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,Z5378,Z1390,Z1390⟩,⟨(R Z2478 u40 40),Z6691,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z7439 u94 94) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4867,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5716,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2670,Z6826,Z2670,Z2670⟩,⟨Z3488,(R Z7727 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R Z886 u26 26),Z5136,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u104 Z2074 104),Z6027,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2860,Z7106,Z2860,Z2860⟩,Z3725⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4147,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1223 88),(R (R Z5285 u84 84) u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2347,(R Z6499 u94 94),Z2347,Z2347⟩,⟨(R Z3118 u108 108),Z7262,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4761 u106 106),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),Z5407,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2529 113),Z6742,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z7602,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4902,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1814 u97 97),Z5748,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2727 113),Z6854,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3539,Z7795,Z3539,Z3539⟩⟩,⟨⟨(R Z966 u84 84),Z5171,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2107,(R Z6151 u108 108),Z2107,Z2107⟩,⟨Z2912,(R Z7140 u108 108),Z2912,Z2912⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,(R Z5193 u84 84),Z1053,Z1053⟩,⟨Z2159,(R Z6215 u108 108),Z2159,Z2159⟩,⟨Z2977,Z7176,Z2977,Z2977⟩⟩,⟨⟨(R u38 (R u6 Z256 6) 38),Z4282,(R u38 (R u6 Z256 6) 38),(R u38 (R u6 Z256 6) 38)⟩,⟨(R u90 Z1317 90),Z5317,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2367,Z6600,Z2367,Z2367⟩,⟨Z3177,Z7292,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),Z4795,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z5597,Z1510,Z1510⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6767,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3316,(R Z7640 u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z754 79),(R Z5081 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R Z5847 u106 106),Z1897,Z1897⟩,⟨Z2781,Z6883,Z2781,Z2781⟩,⟨Z3618,(R Z7846 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1094,(R Z5214 u84 84),Z1094,Z1094⟩,⟨Z2248,Z6270,Z2248,Z2248⟩,⟨(R u63 Z3037 63),Z7199,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4422,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z5361,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6655 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,Z7374,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4847,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),Z5686,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6810,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3403,Z7685,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z792 79),Z5116,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2004 104),Z5999,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),Z7067,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4022 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z5261 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2319,Z6339,Z2319,Z2319⟩,⟨Z3092,Z7237,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z434 65),Z4634,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z5390 u106 106),Z1401,Z1401⟩,⟨(R u104 Z2500 104),Z6703,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3252 127),Z7465,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u6 Z688 6),(R Z4885 u106 106),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1786,(R Z5733 u106 106),Z1786,Z1786⟩,⟨Z2681,(R Z6831 u94 94),Z2681,Z2681⟩,⟨Z3495,Z7772,Z3495,Z3495⟩⟩,⟨⟨(R u90 Z907 90),(R Z5141 u106 106),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6111,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7112,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3733⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4190 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5295 u84 84) u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2351,(R (R Z6515 u94 94) u108 108),Z2351,Z2351⟩,⟨(R Z3122 u108 108),(R Z7267 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z486 76),Z4765,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1471,Z5414,Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6746,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z7609,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5060 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1826,Z5752,Z1826,Z1826⟩,⟨(R u113 Z2738 113),Z6859,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,Z7805,Z3553,Z3553⟩⟩,⟨⟨Z974,(R Z5175 u106 106),Z974,Z974⟩,⟨Z2125,Z6159,Z2125,Z2125⟩,⟨(R u49 Z2927 49),(R Z7147 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1071,(R Z5198 u84 84),Z1071,Z1071⟩,⟨Z2212,Z6223,Z2212,Z2212⟩,⟨(R Z2991 u26 26),Z7182,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u38 (R u6 Z263 6) 38),Z4302,(R u38 (R u6 Z263 6) 38),(R u38 (R u6 Z263 6) 38)⟩,⟨(R u90 Z1324 90),Z5340,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2384,(R Z6611 u108 108),Z2384,Z2384⟩,⟨Z3196,Z7339,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z599 76),Z4803,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1520,Z5607,Z1520,Z1520⟩,⟨Z2594,Z6775,Z2594,Z2594⟩,⟨Z3320,(R Z7662 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),Z5085,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1917,Z5860,Z1917,Z1917⟩,⟨Z2797,Z7044,Z2797,Z2797⟩,⟨Z3644,Z7852,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1106 88),(R Z5221 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2256,Z6280,Z2256,Z2256⟩,⟨(R u127 Z3051 127),Z7219,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u6 Z364 6),Z4470,(R u6 Z364 6),(R u6 Z364 6)⟩,⟨Z1370,Z5367,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3227 u94 94),Z7392,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4852 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1655 u94 94),Z5704,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2654,Z6815,Z2654,Z2654⟩,⟨Z3420,(R Z7711 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5125,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z6010 u108 108),Z2029,Z2029⟩,⟨(R u127 Z2841 127),Z7081,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,(R Z5267 u84 84),Z1181,Z1181⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨Z3097,(R (R Z7243 u94 94) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z446 65),(R Z4751 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5395,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u49 Z2514 49),Z6712,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z7486,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,Z4890,Z694,Z694⟩,⟨Z1791,Z5738,Z1791,Z1791⟩,⟨(R Z2695 u84 84),(R Z6836 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3505,(R Z7782 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z922,Z5145,Z922,Z922⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6128 u94 94),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u88 Z2892 88),Z7116,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3756⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),(R Z4202 u84 84),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1235,(R Z5299 u84 84),Z1235,Z1235⟩,⟨Z2355,Z6571,Z2355,Z2355⟩,⟨(R u63 Z3126 63),(R Z7278 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4769 u84 84),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1492,Z5454,Z1492,Z1492⟩,⟨Z2541,Z6751,Z2541,Z2541⟩,⟨(R u63 Z3273 63),Z7620,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5066 u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1840 u34 34) u40 40),(R Z5772 u106 106),(R (R Z1840 u34 34) u40 40),(R (R Z1840 u34 34) u40 40)⟩,⟨(R u113 Z2745 113),(R Z6869 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R Z7811 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z984,Z5180,Z984,Z984⟩,⟨(R (R Z2134 u97 97) u106 106),Z6168,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u113 Z2940 113),Z7160,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z995 u24 24),Z5186,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2142,Z6199,Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R Z7165 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4226 u84 84) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),(R Z5308 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2360,(R Z6584 u108 108),Z2360,Z2360⟩,⟨(R u127 Z3152 127),(R Z7284 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4778 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1497 u94 94),(R Z5488 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2548 49),Z6758,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),Z7627,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5072 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1851 104),Z5784,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2764,(R Z6875 u108 108),Z2764,Z2764⟩,⟨Z3601,(R Z7833 u108 108),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3863,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1081,(R Z5204 u84 84),Z1081,Z1081⟩,⟨(R Z2238 u108 108),Z6242,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3004 90),Z7187,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z309 15),Z4330,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 Z1335 90) u94 94),Z5348,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R Z2398 u102 102),Z6619,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3201,(R (R Z7348 u94 94) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z612 76),Z4810,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5653,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6782 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z7675,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5092,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1923 u97 97),Z5872,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2804 u102 102),Z7051,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,(R Z5246 u84 84),Z1141,Z1141⟩,⟨(R Z2268 u12 12),Z6290,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3063 127),Z7226,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4530,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1382,Z5374,Z1382,Z1382⟩,⟨(R Z2475 u40 40),(R Z6682 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3238 63),(R Z7429 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4857,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),Z5713,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u106 106)⟩,⟨Z2666,Z6823,Z2666,Z2666⟩,⟨Z3460,(R (R Z7724 u94 94) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5131 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2065 104),Z6019,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2852 127),(R Z7102 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3718⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4142,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1217 88),(R Z5274 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2343,Z6480,Z2343,Z2343⟩,⟨Z3110,Z7257,Z3110,Z3110⟩⟩,⟨⟨Z459,Z4757,Z459,Z459⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5402 u106 106),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u113 Z2525 113),(R Z6737 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z7599,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4899,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1801,Z5744,Z1801,Z1801⟩,⟨(R u49 Z2706 49),(R Z6851 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R Z7790 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z962,Z5155,Z962,Z962⟩,⟨Z2095,Z6147,Z2095,Z2095⟩,⟨(R u88 Z2903 88),(R Z7125 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1048,Z5190,Z1048,Z1048⟩,⟨Z2149,Z6211,Z2149,Z2149⟩,⟨Z2961,Z7172,Z2961,Z2961⟩⟩,⟨⟨(R Z244 u70 70),Z4254,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u90 Z1268 90),(R Z5312 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,Z6595,Z2364,Z2364⟩,⟨(R u127 Z3165 127),Z7288,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4783 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R Z5492 u106 106),Z1504,Z1504⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6762,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u127 Z3298 127),Z7632,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5077,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1863 104),(R Z5841 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u38 Z2769 38),Z6879,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3615,Z7841,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1085,(R Z5209 u84 84),Z1085,Z1085⟩,⟨Z2244,(R Z6250 u94 94),Z2244,Z2244⟩,⟨Z3018,Z7196,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4358,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5353,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6627,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,Z7367,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4836,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5661,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6791,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R Z7681 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5100,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1977,Z5963,Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z7062,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R Z5254 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2304,Z6316,Z2304,Z2304⟩,⟨Z3086,Z7234,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4546,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,Z5379,Z1392,Z1392⟩,⟨(R Z2479 u40 40),Z6692,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3249 127),(R Z7440 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,Z4878,Z669,Z669⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),Z5726,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u106 106)⟩,⟨Z2671,Z6827,Z2671,Z2671⟩,⟨Z3489,(R Z7730 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z887,Z5137,Z887,Z887⟩,⟨(R u104 Z2075 104),Z6103,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2870,(R Z7107 u94 94),Z2870,Z2870⟩,Z3726⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4158,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1224 88),(R (R Z5292 u84 84) u106 106),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2348,(R Z6500 u94 94),Z2348,Z2348⟩,⟨Z3119,Z7263,Z3119,Z3119⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4762,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1447,Z5411,Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z6743 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7604,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4903,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u97 97),Z5749,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2731 113),Z6855,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,Z7796,Z3540,Z3540⟩⟩,⟨⟨(R Z967 u84 84),(R Z5172 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2108,(R Z6152 u108 108),Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z7142,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1058,(R Z5195 u84 84),Z1058,Z1058⟩,⟨Z2189,(R Z6216 u108 108),Z2189,Z2189⟩,⟨Z2986,(R Z7177 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u38 (R u6 Z260 6) 38),Z4290,(R u38 (R u6 Z260 6) 38),(R u38 (R u6 Z260 6) 38)⟩,⟨(R u90 Z1318 90),(R Z5320 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2368 38),Z6607,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3186,Z7304,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z557 79),Z4796,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,Z5598,Z1514,Z1514⟩,⟨(R u113 Z2574 113),(R Z6768 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,(R Z7641 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),Z5082,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z5848 u106 106),Z1911,Z1911⟩,⟨Z2788,Z7040,Z2788,Z2788⟩,⟨Z3619,(R Z7847 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u6 Z1095 6),(R (R Z5215 u84 84) u106 106),(R u6 Z1095 6),(R u6 Z1095 6)⟩,⟨Z2250,Z6272,Z2250,Z2250⟩,⟨(R u127 Z3045 127),Z7200,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4426,Z349,Z349⟩,⟨Z1364,Z5363,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6660,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,(R Z7383 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),Z4848,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R Z5692 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z6812,Z2645,Z2645⟩,⟨Z3412,Z7687,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z794 79),(R Z5120 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2006 104),Z6000,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2834 127),Z7069,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R Z5264 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2326,Z6344,Z2326,Z2326⟩,⟨Z3093,(R Z7239 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),Z4698,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5391,Z1403,Z1403⟩,⟨(R Z2503 u108 108),Z6704,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7479 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u6 Z689 6),(R Z4886 u106 106),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1787,(R Z5734 u106 106),Z1787,Z1787⟩,⟨Z2684,(R Z6833 u94 94),Z2684,Z2684⟩,⟨Z3496,Z7773,Z3496,Z3496⟩⟩,⟨⟨(R u90 Z908 90),Z5142,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6112,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7113 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4193 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5296 u84 84) u106 106),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2352,(R Z6520 u94 94),Z2352,Z2352⟩,⟨(R Z3123 u108 108),Z7268,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4766,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1473,Z5415,Z1473,Z1473⟩,⟨(R u113 Z2536 113),Z6747,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z7611,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5061 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1827,(R Z5768 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2739 113),Z6860,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,(R Z7808 u108 108),Z3557,Z3557⟩⟩,⟨⟨Z978,(R Z5176 u106 106),Z978,Z978⟩,⟨(R (R Z2130 u97 97) u106 106),Z6163,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u49 Z2929 49),Z7149,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R Z5200 u84 84),Z1072,Z1072⟩,⟨Z2214,Z6227,Z2214,Z2214⟩,⟨Z2992,(R Z7183 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u38 (R u6 Z267 6) 38),Z4310,(R u38 (R u6 Z267 6) 38),(R u38 (R u6 Z267 6) 38)⟩,⟨(R u90 Z1328 90),Z5341,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2390,(R Z6612 u108 108),Z2390,Z2390⟩,⟨Z3197,Z7340,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z602 76),Z4805,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1525 u26 26),Z5615,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2597 49),Z6776,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z7663,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z762 15),Z5086,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5862,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2800 u102 102),Z7045,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3884,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1109,(R Z5235 u84 84),Z1109,Z1109⟩,⟨Z2259,Z6282,Z2259,Z2259⟩,⟨(R u127 Z3056 127),Z7221,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4498,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,Z5369,Z1375,Z1375⟩,⟨Z2454,(R Z6674 u108 108),Z2454,Z2454⟩,⟨(R Z3228 u94 94),Z7395,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4853,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5706,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2655,Z6817,Z2655,Z2655⟩,⟨Z3451,(R (R Z7718 u94 94) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5126,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2061 104),(R Z6011 u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2846 127),Z7095,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3703⟩⟩,⟨⟨⟨Z139,(R Z4122 u84 84),Z139,Z139⟩,⟨(R u88 Z1210 88),(R Z5269 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2330,Z6444,Z2330,Z2330⟩,⟨Z3099,(R Z7244 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),Z4752,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1424 90),(R Z5397 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2515 49),Z6731,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z7573 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,Z4891,Z704,Z704⟩,⟨Z1796,Z5739,Z1796,Z1796⟩,⟨(R Z2696 u84 84),(R Z6837 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3510,Z7784,Z3510,Z3510⟩⟩,⟨⟨Z940,Z5146,Z940,Z940⟩,⟨Z2083,Z6135,Z2083,Z2083⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7117,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),(R Z4206 u84 84),(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨Z1248,(R Z5300 u84 84),Z1248,Z1248⟩,⟨(R u38 Z2356 38),Z6572,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3127 63),Z7280,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4771 u84 84),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1493,(R Z5457 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z6752,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z7622,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5067 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1844 u34 34) u40 40),(R Z5773 u106 106),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z2750,Z6871,Z2750,Z2750⟩,⟨Z3575,Z7812,Z3575,Z3575⟩⟩,⟨⟨Z985,Z5181,Z985,Z985⟩,⟨(R Z2135 u97 97),Z6170,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2943 113),Z7161,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25175 ok25175)
