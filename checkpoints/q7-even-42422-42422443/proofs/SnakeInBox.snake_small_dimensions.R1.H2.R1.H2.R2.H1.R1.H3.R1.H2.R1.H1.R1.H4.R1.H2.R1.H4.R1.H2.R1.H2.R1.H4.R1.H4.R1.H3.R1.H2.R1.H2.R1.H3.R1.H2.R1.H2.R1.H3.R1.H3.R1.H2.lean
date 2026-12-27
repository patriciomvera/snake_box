import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s38152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 1099008062591434790) (lf 57349)) (node (lf 127005338443943) (lf 1116985074618007568) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624713357) (lf 8043744292016778559552) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 1004423677678944344) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 105557411520528) (lf 945857082321141816) (lf 1006739467)) (node (lf 4362461201) (lf 8855193845887406506012) (lf 4362461201) (lf 4362461201)) (node (lf 51133264076821) (lf 860264503768612872) (lf 51133264076821) (lf 51133264076821)) (node (lf 1693419988264353848) (lf 1098981672298709000) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 85771907383428) (lf 864786796906020910) (lf 990910671452045392) (lf 85771907383428)) (node (lf 11511308769138242404392) (lf 7084387486198430908456) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718605909) (lf 105014769303588) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 6936741465019331723284) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 1008919577168183374) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575929) (lf 8265123225404600696878) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 122607895183416) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 101160438923300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1098997067743428650) (lf 1597579)) (node (lf 31338833174537) (lf 1080963973643681808) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028331806795) (lf 1008919572671791182) (lf 61028331806795) (lf 61028331806795)) (node (lf 8855513644349823500462) (lf 1098955284019249160) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 136350381572112) (lf 7969876248729490063420) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 7600923335263932383260) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 972852292678778888) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 8707836055084459556872) (lf 8389615723) (lf 8389615723))) (node (node (lf 14564139159) (lf 927848737836482614) (lf 14564139159) (lf 14564139159)) (node (lf 67623924883483) (lf 8265069178910537269288) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103322218653) (lf 118760074313764) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 1098979474080727060) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 138549404860500) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 9150512902146787754038) (lf 1663171) (lf 1663171)) (node (lf 16712081639) (lf 134155385405500) (lf 16712081639) (lf 16712081639)) (node (lf 3522871) (lf 1062957271447273508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 7969876243231931924530) (lf 13221568645)) (node (lf 15772016811) (lf 113255335444496) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 9298239990318203011150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 990866690986508296) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 963859940924637212) (lf 8117459212916736180292) (lf 11745222795)) (node (lf 1387141674337452052) (lf 1080949679992766492) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 16711885015) (lf 1004418175020449804) (lf 16711885015) (lf 16711885015)) (node (lf 68726792364093) (lf 801717704855011340) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 107214866645050) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 9150566937645734903848) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 972868785353195558) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 972858889278717972) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564815) (lf 1135026963804553306) (lf 1564815) (lf 1564815)) (node (lf 15503843527) (lf 7600923351756606799930) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 1004418178912763974) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 990907372917112868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 7748479288848530505784) (lf 13356032135)) (node (lf 129754989936780) (lf 1117012562409111568) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361377491) (lf 9150566962934502342742) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 6936777487219280986120) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 878307491728326696) (lf 990900775847329862) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 6862972514117985091624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 860290892853379092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664395965) (lf 1098999264753451020) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 963877535526600768) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 9297996778346138517550) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 1004406082942500914) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 828755793682972708) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 927827290380009488) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 122609640030288) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359055) (lf 846767994779959334) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 90119) (lf 3277145) (lf 7231952432688632627242) (lf 90119)) (node (lf 127005875364007) (lf 864786790262095888) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611397) (lf 8265123235300205346880) (lf 15906611397) (lf 15906611397)) (node (lf 7584211023) (lf 1062970471157170268) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 113260637044752) (lf 134152767275064) (lf 5033517067)) (node (lf 7583834153) (lf 783712102706954268) (lf 7583834153) (lf 7583834153)) (node (lf 12544200349672429731860) (lf 860285394489851912) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775554777) (lf 8117450172732132589576) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237127) (lf 963877534318641198) (lf 134155183292496) (lf 1237127)) (node (lf 12416639145) (lf 8855274917277769089064) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767837) (lf 122607894986788) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 1117005970372755534) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305118368) (lf 9150593962542034059310) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443613413) (lf 1004421476508172344) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 1062950674377408548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3514795) (lf 828760193340211250) (lf 872488965)) (node (lf 3825541129) (lf 102260219002896) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929465414) (lf 8043744299713359953998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380161132323242064) (lf 6936642379230459625480) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1206980094371930116) (lf 756694358065217564) (lf 7969903270327254335548) (lf 1206980094371930116)) (node (lf 1089973376418857106) (lf 8855301932278463594524) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061571222) (lf 134153237495816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 666609713080860684) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416360585) (lf 981891933365026870) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558541550600218) (lf 981877083783987240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 129755190755364) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 846758099175309332) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 1008923975214694486) (lf 1319067) (lf 1319067)) (node (lf 1459212463387459588) (lf 1116992771199762486) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892521) (lf 1004413780731969604) (lf 1892521) (lf 1892521)) (node (lf 3440955) (lf 1062958370958917668) (lf 3440955) (lf 3440955)))) (node (node (node (lf 882786900221427845) (lf 3449251) (lf 1098987172675502130) (lf 882786900221427845)) (node (lf 102816082649227) (lf 1135020364117164048) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192721) (lf 1135024762163740756) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 7231871349203642138632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 1008895937198424092) (lf 1098989372906750020) (lf 13892968591)) (node (lf 31339772796967) (lf 8265105201110486532124) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843417) (lf 134153237528588) (lf 1843417) (lf 1843417)) (node (lf 14020088513050138345532) (lf 828739302619283468) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6107389979) (lf 981891933633462330) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 9298167911833444024360) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714764448) (lf 134155385225254) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 8117513229723985657876) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 1117015865977405536) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 8855301948771138011194) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 134153706717247) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 134154914824228) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 882806687403638840) (lf 1188959098322862084)) (node (lf 96218744414351) (lf 1135030259721961488) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 9298167937122211463254) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 7231952413996934955016) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 963877533915988008) (lf 1098997069622476870) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7895990182247599030312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 81370236452884) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513899808129212) (lf 846758097832935444) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127537679366701088780) (lf 1008913531800387648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 8043645202929371578414) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 97862910869554) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 972870983906312228) (lf 3457297) (lf 3457297))) (node (node (lf 1400995) (lf 1080949679992307728) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 7896134310629814681664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639378441399517284) (lf 122610042732624) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211601) (lf 7748515307749944885286) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1098981674580410410) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1008901980485435408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137682628) (lf 8855446067257749012544) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194343) (lf 134156257845356) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 117658683621392) (lf 1098993770148020280) (lf 13624254603)) (node (lf 1369155863667130384) (lf 9150368772665060474908) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 65426781003847) (lf 1004406080123928584) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 1098987169856929800) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 1116988376039227438) (lf 1098997070427783250) (lf 14429642899)) (node (lf 136902151184553) (lf 864783493069537320) (lf 136902151184553) (lf 136902151184553)) (node (lf 12839492374438441861148) (lf 108864469516324) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 6936804515414115024916) (lf 2023663) (lf 2023663))) (node (node (lf 8117288054694580748428) (lf 117660831105108) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231119008) (lf 9298276001523035996206) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1958119) (lf 882810542942093372) (lf 1958119) (lf 1958119)) (node (lf 3195179) (lf 990895278289027108) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1098979476093993010) (lf 1409392645)) (node (lf 12416524425) (lf 927847081589604368) (lf 12416524425) (lf 12416524425)) (node (lf 131405532717255) (lf 9298122896727891165262) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 747672307484622856) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 878301993364799516) (lf 1062952873400860732) (lf 10537246853)) (node (lf 3825623061) (lf 8043708243428550230044) (lf 3825623061) (lf 3825623061)) (node (lf 53332287348821) (lf 105012755988492) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315739) (lf 1098959682334261260) (lf 16846315739) (lf 16846315739))) (node (node (lf 14564139169) (lf 1116999922186387510) (lf 14564139169) (lf 14564139169)) (node (lf 103916399583387) (lf 1134999473396285480) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 860285396503117862) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 1098981673104015380) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 1117010368419266646) (lf 1826977) (lf 1826977)) (node (lf 1876165) (lf 8855401025763917086774) (lf 1876165) (lf 1876165)) (node (lf 16711983273) (lf 1004421477313478724) (lf 16711983273) (lf 16711983273)) (node (lf 3375425) (lf 1062960569982205988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 990889780731052082) (lf 4765048839)) (node (lf 12684976269) (lf 131948912214032) (lf 12684976269) (lf 12684976269)) (node (lf 1513271053890756624) (lf 1135026961187029076) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 138555110105330) (lf 1098969577670623240) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5435957261) (lf 1116999920441557020) (lf 7969939303522319876164) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 9298140883638609985564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 860278798225293332) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 882782498147827724) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698127515) (lf 1080971125435793466) (lf 14698127515) (lf 14698127515)) (node (lf 4362575901) (lf 7084369475098456277038) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 972882534281707562) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1098999265290321940) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 1135039058432458864) (lf 6509830161) (lf 6509830161)) (node (lf 13356277897) (lf 1008908577555513402) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 1004418179181199434) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 7231925408891845099558) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292932182020) (lf 92369915805712) (lf 8707746009480191049784) (lf 1188972292932182020)) (node (lf 855780147877691534) (lf 6420223628153316507676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 9298167939321234718810) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 7748461248061741924360) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1008913530189774888) (lf 134153975234634) (lf 14161436819)) (node (lf 8120639543) (lf 9297942731852075089960) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 1004421474092253204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 972858889278357524) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 1135012670153392192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 9298023799943902789678) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 990896933328093234) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 846774590507466788) (lf 3490077) (lf 3490077))) (node (node (lf 10773348921001831055364) (lf 819747494782369808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772278987) (lf 9150512907644345892928) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 16375341136) (lf 16175177963) (lf 16175177963)) (node (lf 3195219) (lf 972868784883367974) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 972870983906623530) (lf 1204359)) (node (lf 31338833174565) (lf 864791188308672528) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970471896088716) (lf 9298239982621621616704) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943791) (lf 6789032397843495747592) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 123156241842192) (lf 1098999267706241080) (lf 13624369291)) (node (lf 7718002739) (lf 8264979100320919928860) (lf 7718002739) (lf 7718002739)) (node (lf 103366625961301253300994070) (lf 945860934235734024) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249018041) (lf 1062924286098538504) (lf 17249018041) (lf 17249018041))) (node (node (lf 10134659209) (lf 837769597188259894) (lf 1099008065946878040) (lf 10134659209)) (node (lf 1531963) (lf 8855301938875533361192) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 6375997476) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 7748461254658811691028) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615890572) (lf 123158389325908) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 8265006136212335362102) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 972882535489667132) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 107757508788260) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 7969840214434912895026) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 1008911876090232848) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998051014) (lf 8855446074954330406990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 891787497707962376) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 878307490923020316) (lf 1098997068951388220) (lf 1171471)) (node (lf 4094107685) (lf 9298086840443081441308) (lf 4094107685) (lf 4094107685)) (node (lf 12691900407449987498068) (lf 860290892316508172) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846119099) (lf 972854491231846412) (lf 16846119099) (lf 16846119099))) (node (node (lf 972878685320429716) (lf 878307492936286266) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 7010609527555859234970) (lf 9150548923247225389096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 1004406082137194534) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 1098986071150592020) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 1008926176385433690) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 9150593966940080570422) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974441) (lf 134153572704324) (lf 1974441) (lf 1974441)) (node (lf 3522881) (lf 120952453726244) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 1098999267303587890) (lf 11208351879)) (node (lf 12617859212) (lf 1080981565829988368) (lf 12617859212) (lf 12617859212)) (node (lf 102157552558725185994768402) (lf 1117024657037197396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 765686708812726280) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 819747502097350696) (lf 1098997069488259140) (lf 1204243)) (node (lf 101717107859607) (lf 9150666010240467468316) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961290) (lf 828743699524943892) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719037) (lf 972854491232206860) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111115) (lf 927847087293972544) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 837765193840148526) (lf 12953559227) (lf 12953559227)) (node (lf 876579) (lf 860288695843356722) (lf 876579) (lf 876579)) (node (lf 3227913) (lf 91264834125860) (lf 3227913) (lf 3227913))) (node (node (lf 15100813469) (lf 783712100156669968) (lf 15100813469) (lf 15100813469)) (node (lf 14564237449) (lf 8265105217603160948794) (lf 14564237449) (lf 14564237449)) (node (lf 16846250155) (lf 1004423676739420234) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 7231952430489609371686) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11342520453) (lf 100066497314832) (lf 8707755016679445807160) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 756690504942682140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 9298276029010826690656) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 1098979473275420680) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509573) (lf 1135014319756378152) (lf 1098997069890912330) (lf 46731190509573)) (node (lf 4362543145) (lf 7896026211044618059816) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 134153237594132) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 6936723450620822208532) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 963883580894396494) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 1080959575597416494) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 1004406083345154104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 846777889042399268) (lf 3490079) (lf 3490079))) (node (node (lf 88858040197222780681601030) (lf 92364614205456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 1008911876090396736) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 1004423677276291154) (lf 16175177957) (lf 16175177957)) (node (lf 3424597) (lf 1098993768940060710) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 7231925411090868355114) (lf 90117)) (node (lf 100616656707719) (lf 1134999473395925008) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611403) (lf 8265105220901695832128) (lf 15906611403) (lf 15906611403)) (node (lf 1941733) (lf 1062968272133914712) (lf 1941733) (lf 1941733))) (node (node (lf 1812045835) (lf 105564055535632) (lf 972878680488017976) (lf 1812045835)) (node (lf 7583834159) (lf 9150341751067296202780) (lf 7583834159) (lf 7583834159)) (node (lf 48933972254741) (lf 105012487553032) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872528070710259286072) (lf 882780299124572168) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1237015) (lf 878307492130979886) (lf 1062968266563715152) (lf 1237015)) (node (lf 106115288719529) (lf 837761895305265192) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294557) (lf 105015306240036) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 765693305882492948) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 1008919579315667022) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 8855419035764380090414) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 945860937456959544) (lf 1941733) (lf 1941733)) (node (lf 3260709) (lf 945857082320945188) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1098999266766716970) (lf 1335443)) (node (lf 3825541157) (lf 1116992771199516688) (lf 3825541157) (lf 3825541157)) (node (lf 61028331806791) (lf 1080977167783460942) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974385) (lf 666607514057605128) (lf 1974385) (lf 1974385))) (node (node (lf 1206973497100812292) (lf 136352529055760) (lf 1098986073834946620) (lf 1206973497100812292)) (node (lf 837769598262853778) (lf 864776895999770652) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211661586583) (lf 1004421473286946824) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 1098997065461727240) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805747849) (lf 100066497560630) (lf 10805747849) (lf 10805747849)) (node (lf 94902964506261946789871642) (lf 8855364989270316662824) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353181) (lf 122610042732580) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 7231970434992514236436) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 138551552344148) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 981884780365381686) (lf 1728707) (lf 1728707)) (node (lf 1974503) (lf 891820491177246788) (lf 1974503) (lf 1974503)) (node (lf 3277113) (lf 134153572483108) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 8707746006181656166450) (lf 10000375941)) (node (lf 12550758539) (lf 963883575726948368) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 981902372551442516) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 1062924286098178056) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 963877533110681628) (lf 8707755023276515573828) (lf 13892706443)) (node (lf 1387141673934684180) (lf 1116978477548601372) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1777879) (lf 972882532268441612) (lf 1777879) (lf 1777879)) (node (lf 14020102025499227553884) (lf 1098976175008923660) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1946378251) (lf 963872585778118714) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 9298140890235679752232) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 1004423674323501094) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 990873288056635412) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826959) (lf 1135026965952036954) (lf 1826959) (lf 1826959)) (node (lf 13893165191) (lf 864793388674187322) (lf 13893165191) (lf 13893165191)) (node (lf 8255283307) (lf 972886383981690950) (lf 8255283307) (lf 8255283307)) (node (lf 3260741) (lf 134154512121892) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 8117414170323392626744) (lf 7305658333200028598407)) (node (lf 15839232140) (lf 1135026961187029008) (lf 15839232140) (lf 15839232140)) (node (lf 120410953375891) (lf 9298140915524447191126) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 7231925392399170682888) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 927833893154439208) (lf 134153706799174) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 7084333443002902364200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 846758100181942292) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104127525053) (lf 747678904554389524) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 981890282822516800) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 7600923345159537033262) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 882810542271004722) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 882798990016725028) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 85767544340496) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 9298239979323086733370) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 118753162035263) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408207) (lf 8117414160427787976742) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 828755795293700138) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 95663149137936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832672909) (lf 8855419045659984740416) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 1062972122370768988) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 113262784528400) (lf 7969939296925250109496) (lf 9597722763)) (node (lf 7583637521) (lf 7895990175650529263644) (lf 7583637521) (lf 7583637521)) (node (lf 1761367) (lf 1004400582565707784) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 8707745983091911983112) (lf 16712130745) (lf 16712130745))) (node (node (lf 1499287) (lf 1008913530592428078) (lf 134156257165392) (lf 1499287)) (node (lf 136901614297257) (lf 9150422822457658785832) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057693) (lf 105015977410596) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 801722102901522452) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730837) (lf 1135020366734786638) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151800) (lf 9298167915131978907694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1004423675531460664) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 134152767078436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 7748461271151486107698) (lf 1409359877)) (node (lf 101716168335497) (lf 1008908577555300368) (lf 101716168335497) (lf 101716168335497)) (node (lf 100948774286038799349235726) (lf 8265105228598277226574) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194349) (lf 7231790284410349322248) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537246859) (lf 878294296783290396) (lf 1098989372369879100) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 9150449837458353291292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 134149546172424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 6789068428839538032652) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563844233) (lf 1008913531129298998) (lf 14563844233) (lf 14563844233)) (node (lf 103916399648939) (lf 1008898681950863400) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 16376127524) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 7748479269057321205780) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 1008923977362178134) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 1135007169977679926) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081637) (lf 107758515519556) (lf 16712081637) (lf 16712081637)) (node (lf 3506491) (lf 134153706717220) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3506553) (lf 8117477217419641045042) (lf 1105927)) (node (lf 129205167055019) (lf 117653516222480) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756686) (lf 1008926169741606996) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104933028069) (lf 747672310303211528) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 927837190347636870) (lf 1008913529384468508) (lf 972885277557784644) (lf 927837190347636870)) (node (lf 30239992635415) (lf 9150548916650155622428) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 134155385012236) (lf 16711950553) (lf 16711950553)) (node (lf 14020102025498287898684) (lf 8117396131735627300876) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10537361555) (lf 1008908582051905594) (lf 10537361555) (lf 10537361555)) (node (lf 4094124061) (lf 9150666016837537234984) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397716005191840) (lf 882810541734133802) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 1098993767732101140) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 1135030264486920288) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 9150449853951027707962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 134153706922054) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 134155183292452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 107215269134371) (lf 7748515317645549535288) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 1117024657037197328) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 9150666042126304673878) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 7305739390291907379208) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 981877088682983464) (lf 1098999268645765190) (lf 14161207443)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 945860935041040404) (lf 138003407855819) (lf 138003407855819)) (node (lf 9335178535360133824700) (lf 882786895388770324) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280084) (lf 1080969474624847936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 8265006131814288850990) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1004418177570586674) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 1062942977795899428) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 1116978477548142608) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 8043708263219759530048) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441600868452) (lf 120952655151184) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244369) (lf 1098986072358551590) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 7305793452179133595690) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1080959575597105168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120959836651660) (lf 9150593972437638709312) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194319) (lf 134156258107500) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 117660831105040) (lf 8117540271112959230008) (lf 11476787339)) (node (lf 1466419) (lf 9297942725255005323292) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 882810539452432392) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114393) (lf 7969903241739952013320) (lf 16712114393) (lf 16712114393))) (node (node (lf 12282159239) (lf 1116999921649516590) (lf 1098999269451071570) (lf 12282159239)) (node (lf 16711688377) (lf 7896071247040891846696) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 111063492804644) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 7231952420594004721684) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939732) (lf 119857706909780) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 7600923349557583544374) (lf 1597507) (lf 1597507)) (node (lf 2023655) (lf 1004411581171810364) (lf 2023655) (lf 2023655)) (node (lf 3309867) (lf 134153035546660) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 7231970451485188653106) (lf 2483134469)) (node (lf 101166412513416) (lf 105558753935376) (lf 101166412513416) (lf 101166412513416)) (node (lf 113813078204559) (lf 8265123242996786741326) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 828737101985251336) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 837759151358033948) (lf 134153035710524) (lf 10537246853)) (node (lf 4094058533) (lf 8265069172313467502620) (lf 4094058533) (lf 4094058533)) (node (lf 66526426882133) (lf 860278797688422412) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 828739301008506892) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139145) (lf 1135007172595253302) (lf 14564139145) (lf 14564139145)) (node (lf 138001394393259) (lf 8043744278822639026216) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 860288695038050342) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 882786896194338836) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 1135024764781297750) (lf 1269911) (lf 1269911)) (node (lf 1613957) (lf 9150548930943806783542) (lf 1613957) (lf 1613957)) (node (lf 1876137) (lf 1004423676336767044) (lf 1876137) (lf 1876137)) (node (lf 3408193) (lf 134153975185444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 1062947375842721842) (lf 9597689991)) (node (lf 15906349227) (lf 136347495596048) (lf 15906349227) (lf 15906349227)) (node (lf 1728595) (lf 1080987063388209236) (lf 1728595) (lf 1728595)) (node (lf 136355885498596) (lf 6789167505832317108232) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 2214731785) (lf 1134996726765027356) (lf 8117513256112264724548) (lf 2214731785)) (node (lf 93696104730989123407757334) (lf 8855446047466539712540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 860280997248581652) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067049149) (lf 7969876222341210996748) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627475) (lf 1116999922454822970) (lf 12550627475) (lf 12550627475)) (node (lf 8389140541) (lf 819750795330633774) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 990896932791222314) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 1099008061383475220) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 1135039060579942512) (lf 6510092321) (lf 6510092321)) (node (lf 1777863) (lf 1080966172667183162) (lf 1777863) (lf 1777863)) (node (lf 16040943819) (lf 972888583004946506) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 801731998506172454) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11342520455) (lf 107213658325008) (lf 1098986073566511160) (lf 11342520455)) (node (lf 1071961176664260774) (lf 6715371533333206204444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076883) (lf 9298239996915272777818) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 7969822176946659196936) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1080956280485314600) (lf 7969939306820854759498) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 6863008542915004121128) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 990896931314827284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 990873288056274964) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 1135014321366990912) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 8265069182209072152622) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1004423675128807474) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 97861903990820) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 837761893560287248) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 9298086860234290741312) (lf 13893197963) (lf 13893197963)) (node (lf 16980484331) (lf 16376389712) (lf 16980484331) (lf 16980484331)) (node (lf 3227987) (lf 1062940778772955174) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335431) (lf 3277149) (lf 990885382684540970) (lf 1335431)) (node (lf 22542605918217) (lf 100061195714576) (lf 22542605918217) (lf 22542605918217)) (node (lf 129757137633420) (lf 9298276011418640646208) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040911055) (lf 6936606350433440595976) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 123158389325840) (lf 1099008063799394360) (lf 13624500363)) (node (lf 102816619585683) (lf 8855274910680699322396) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 1004418174752014344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16711884985) (lf 134149546049544) (lf 16711884985) (lf 16711884985))) (node (node (lf 12416376981) (lf 878304194132918326) (lf 12416376981) (lf 12416376981)) (node (lf 33539064487979) (lf 9150449844055423057960) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 14965932068) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 7969822183543728963604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 131952334995540) (lf 270363) (lf 270363)) (node (lf 680003) (lf 8855301946572114755638) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1004421476776607804) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 945863679390810148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 8117414167024857743410) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 1080969471201902608) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 909801896485879816) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 1098999267974676540) (lf 3154255887)) (node (lf 4094107669) (lf 963856087936303132) (lf 4094107669) (lf 4094107669)) (node (lf 1549291054346977364) (lf 846753702135431180) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9298289549712696230074) (lf 990868890009763852) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878684649324680) (lf 927843788759089210) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9224227824150620029098) (lf 9298122875837170237480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 882810541465698342) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249018097) (lf 1098987170662236180) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 1080983768276009050) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 9298167919530025418806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2039977) (lf 134155385471044) (lf 2039977) (lf 2039977)) (node (lf 3547567) (lf 129749620490276) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 1099008063396741170) (lf 13355835527)) (node (lf 15839232170) (lf 1117010363385823248) (lf 15839232170) (lf 15839232170)) (node (lf 102158438002440724053245970) (lf 1135039055815114836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 7969759126551875895304) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570207763) (lf 837761900606865448) (lf 1098999268511547460) (lf 5570207763)) (node (lf 135802102669479) (lf 9298239962830412316700) (lf 135802102669479) (lf 135802102669479)) (node (lf 104575551798932480008470554) (lf 860288693830090772) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224522429) (lf 134149814485004) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698373275) (lf 927848738507571264) (lf 14698373275) (lf 14698373275)) (node (lf 106115557187741) (lf 8264979110216524578862) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 1004403883919212594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 972868784883023908) (lf 3293449) (lf 3293449))) (node (node (lf 1581217) (lf 819740897712504848) (lf 1581217) (lf 1581217)) (node (lf 1613961) (lf 8265123232001670463546) (lf 1613961) (lf 1613961)) (node (lf 15772246187) (lf 134153976143946) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 828753596270444582) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122437) (lf 107214597963792) (lf 1098987173078155320) (lf 1122437)) (node (lf 4362461225) (lf 7895963154052764991516) (lf 4362461225) (lf 4362461225)) (node (lf 51132995624981) (lf 9298276037806919712880) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756623448) (lf 7231970428395444469768) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 5704491029) (lf 819750800632234030) (lf 1098999268914200650) (lf 5704491029)) (node (lf 8120705081) (lf 8264961092519480180776) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 134155385077780) (lf 53332555817045) (lf 53332555817045)) (node (lf 974943) (lf 7969741118750436147220) (lf 974943) (lf 974943))) (node (node (lf 121508719730843) (lf 963883583041880142) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 1116988373153251374) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 882810542673657912) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 882806686598234148) (lf 3522847) (lf 3522847))) (node (node (lf 88859811084653856798556166) (lf 963862685005709328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 1080969471202066496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 134154513014866) (lf 16980517101) (lf 16980517101)) (node (lf 3539285) (lf 8707836071577133973542) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 801734197529428010) (lf 286725)) (node (lf 127005875314855) (lf 819750793317302288) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832722061) (lf 8855401031261475225664) (lf 14832722061) (lf 14832722061)) (node (lf 2072813) (lf 134154915668056) (lf 2072813) (lf 2072813))) (node (node (lf 2885787659) (lf 105557613084688) (lf 990893079265935416) (lf 2885787659)) (node (lf 7583686673) (lf 9297915703657241051164) (lf 7583686673) (lf 7583686673)) (node (lf 51132995510293) (lf 860278797419986952) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756377656) (lf 7748515291257270468616) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 5838921751) (lf 927848737299611694) (lf 134154914824272) (lf 5838921751)) (node (lf 12953526455) (lf 7896044225443127574568) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 122607492284452) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 1098971777499217940) (lf 2105567) (lf 2105567))) (node (node (lf 121508719763613) (lf 1080977171206242382) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557171361) (lf 9298140893534214635566) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007269) (lf 1004418177973239864) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 972878680487821348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3473761) (lf 6936804531906789441586) (lf 1597587)) (node (lf 2751766537) (lf 1135007169977434128) (lf 2751766537) (lf 2751766537)) (node (lf 44535523106831) (lf 1117005965339295822) (lf 44535523106831) (lf 44535523106831)) (node (lf 8657969261) (lf 6124985639985762959368) (lf 8657969261) (lf 8657969261))) (node (node (lf 1206980094371930122) (lf 138549404860432) (lf 891816085681651772) (lf 1206980094371930122)) (node (lf 1089973376620322978) (lf 8043645193033766928412) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571270) (lf 990896930509520904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 1098999264485015560) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458901) (lf 107214598209590) (lf 12416458901) (lf 12416458901)) (node (lf 94905178124558541550665770) (lf 9150512894450206359592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520860) (lf 120959097602084) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 7305757411287486660628) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 981902377450422358) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 1008906378532257846) (lf 1613893) (lf 1613893)) (node (lf 2040039) (lf 909834889686761540) (lf 2040039) (lf 2040039)) (node (lf 3359035) (lf 108857020432420) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 1098986073163857970) (lf 13221601413)) (node (lf 15772115115) (lf 981897974504865808) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412305) (lf 1008923970718318676) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 134149545689096) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 981874339434151964) (lf 1098987173883461700) (lf 11745222791)) (node (lf 1387141674337337364) (lf 1134992876326518812) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 16711885015) (lf 990896930777956364) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 7231952416195958210572) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 4362575931) (lf 8855446054063609479208) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471083827036192) (lf 1062954526560845862) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248821441) (lf 1062930883168305172) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 1080987066810892384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 8043645209526441345082) (lf 15503909063) (lf 15503909063)) (node (lf 7315742795) (lf 1004421477447696454) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 990910671452045348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 3441023) (lf 8707709980683172020280) (lf 1122313)) (node (lf 1433647) (lf 1080987063388209168) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 8855446079352376918102) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 1098976174740488200) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 107213658685480) (lf 1098993771087544390) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 7600842277067709333544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 1004406080929234964) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 801722100888141844) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 981891934036115520) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559197) (lf 864786791604420654) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 882803389875388466) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 909820588183601188) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 981870486713761808) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 9298276008120105762874) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639371844329750628) (lf 118760074313808) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457359) (lf 1098981674311974950) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 846770193803214890) (lf 1106053)) (node (lf 8486322024707362447522) (lf 963865983540641808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906414733) (lf 9150566950839874437184) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 134155184103516) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 10939432976) (lf 8117513249515194957880) (lf 10403029131)) (node (lf 7583834129) (lf 8264925057125391384604) (lf 7583834129) (lf 7583834129)) (node (lf 48934106587207) (lf 860288693024784392) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018101) (lf 1098986070345285640) (lf 17249018101) (lf 17249018101))) (node (node (lf 1761431) (lf 1080959579020197934) (lf 8117540285406610391122) (lf 1761431)) (node (lf 16711622839) (lf 9297996775047603634216) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 122608163455012) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 7969795161945964691476) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730829) (lf 1135020368882270286) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 9150666020136072118318) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443547845) (lf 134153237889080) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 103359462211620) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 7969822200036403380274) (lf 2483101701)) (node (lf 12416524455) (lf 1080966172666970128) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465358) (lf 8855401038958056620110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248952557) (lf 666607517010395144) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246859) (lf 783715955829489692) (lf 972880879511273532) (lf 10537246859)) (node (lf 4094107699) (lf 9298023790048298139676) (lf 4094107699) (lf 4094107699)) (node (lf 9076798001593970114710) (lf 134155384979464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 6936642381429482881036) (lf 16980599003) (lf 16980599003))) (node (node (lf 14564139157) (lf 1080963977066709046) (lf 14564139157) (lf 14564139157)) (node (lf 103916399648923) (lf 1080956277062533160) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 16375341092) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 7969840197942238478356) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 1080981569252753494) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 8043744286519220420662) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974501) (lf 945863680263340100) (lf 1974501) (lf 1974501)) (node (lf 3522875) (lf 111056043720740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 1098989371698790450) (lf 2617319431)) (node (lf 129204361715851) (lf 119852807913488) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513262256791076880) (lf 1080983764853276756) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1135043461982863588) (lf 7969741112153366380552) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957193) (lf 1080953531236483100) (lf 1062957271447371844) (lf 1140957193)) (node (lf 65424633258023) (lf 8265123215508996046876) (lf 65424633258023) (lf 65424633258023)) (node (lf 2040025) (lf 105013292859412) (lf 2040025) (lf 2040025)) (node (lf 139105067245805) (lf 1098979473543856140) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 1008913531397734458) (lf 10537361547) (lf 10537361547)) (node (lf 8389107771) (lf 9298239969427482083368) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 882798991828877354) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 8117540251321749930004) (lf 3195139) (lf 3195139))) (node (node (lf 6509830173) (lf 1117024659922944112) (lf 6509830173) (lf 6509830173)) (node (lf 14564253893) (lf 9298023806540972556346) (lf 14564253893) (lf 14564253893)) (node (lf 16846266603) (lf 134155385487430) (lf 16846266603) (lf 16846266603)) (node (lf 3227975) (lf 134156257165348) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188972292462395396) (lf 89620666875920) (lf 7969876246530466807864) (lf 1188972292462395396)) (node (lf 131403384971407) (lf 1135039055815114768) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 8855446081551400173658) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 7453313342881852227592) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 981891932425502760) (lf 1099008064738918470) (lf 12013756563)) (node (lf 4362543159) (lf 8855220874082240544808) (lf 4362543159) (lf 4362543159)) (node (lf 120410684874907) (lf 1004418175557320724) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872510601273245884) (lf 81369229459476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280076) (lf 1080971125838446656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 8855301942174068244526) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 972882534818578482) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 134151827439652) (lf 3391773) (lf 3391773))) (node (node (lf 2751766533) (lf 1134992876326060048) (lf 2751766533) (lf 2751766533)) (node (lf 99740291233317385788735498) (lf 8265069192104676802624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 122610311200848) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293521) (lf 891803991053746214) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 7453367404769078444074) (lf 1597573)) (node (lf 1384489) (lf 1116988373152940048) (lf 1384489) (lf 1384489)) (node (lf 129755929673868) (lf 9298167925027583557696) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194287) (lf 5460866824533992112136) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 119857706909712) (lf 8707836081472738623544) (lf 13624270987)) (node (lf 3959873587) (lf 7084369465202851627036) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 1004410478170505224) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712114361) (lf 972852292208951304) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642887) (lf 1135002774548742190) (lf 1099008065544224850) (lf 14429642887)) (node (lf 16711622825) (lf 8043645199630836695080) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 122609103093796) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 7305739396888977145876) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939724) (lf 119859854393428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 864791189650931766) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 103360469008444) (lf 1892551) (lf 1892551)) (node (lf 3309873) (lf 891820483057057828) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 846774591849726002) (lf 4630618117)) (node (lf 1400875) (lf 963875879145439248) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 9150566958536455831630) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 846751500763168776) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155205) (lf 878304192388087836) (lf 1098993770416455740) (lf 1155205)) (node (lf 4094058517) (lf 8855364982673246896156) (lf 4094058517) (lf 4094058517)) (node (lf 66526963769431) (lf 860285394758287372) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 846753699786424332) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302433935496) (lf 1135014320695902262) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 138001394393243) (lf 8265105207707556298792) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827031) (lf 1004403883113906214) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 7748515297854340235284) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 8265123229802647207990) (lf 1630279) (lf 1630279)) (node (lf 2040049) (lf 1062957277017636932) (lf 2040049) (lf 2040049)) (node (lf 3440961) (lf 115454224498724) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 134152364621874) (lf 10134560903)) (node (lf 15906201741) (lf 138546787287056) (lf 15906201741) (lf 15906201741)) (node (lf 50033618231379) (lf 1117015860944044116) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908754148) (lf 7231889363602151653384) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5435957257) (lf 1135014318951071772) (lf 1098993770953326660) (lf 5435957257)) (node (lf 101717107957927) (lf 9150593952646429409308) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 860285395295158292) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719085) (lf 8117450174931155845132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111123) (lf 1135009371618508858) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 8855256906177794457646) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 1004423674591936554) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 828753594659684388) (lf 3178761) (lf 3178761))) (node (node (lf 1319069) (lf 1135043458626453624) (lf 1319069) (lf 1319069)) (node (lf 1630345) (lf 1135009369000935482) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 1004421477716131914) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 1098976176753754150) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 95668450738192) (lf 891813886658396216) (lf 1122439)) (node (lf 1071961176664260750) (lf 6862945485923151052828) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 9150666047623862812768) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 8117396129536604045320) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1116985077504344104) (lf 1098993771355979850) (lf 1220629)) (node (lf 66524816023607) (lf 7084369471799921393704) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1004423673115541524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 134150350995476) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 113260637093966) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 8855364992568851546158) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 134153237839922) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 972875381952888868) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 864783491727163408) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772377291) (lf 963875879145603136) (lf 15772377291) (lf 15772377291)) (node (lf 1941739) (lf 972892981051457618) (lf 1941739) (lf 1941739)) (node (lf 3277139) (lf 134151559315494) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1062942977796210730) (lf 1597575)) (node (lf 3825541159) (lf 963870381587218448) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 963883575726997582) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7231754255613330292744) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 131952334995472) (lf 882808886426894396) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 9150422815860589019164) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 972852292208812040) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812229816) (lf 8117513223126915891208) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563860629) (lf 864791194952532022) (lf 14563860629) (lf 14563860629)) (node (lf 32439015923739) (lf 9298023796645367906344) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980386013) (lf 115461539381284) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 8117396136133673811988) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 131954482479188) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 9150449851752004452406) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1062972120223285308) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 972885277557686308) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1098981675117281330) (lf 9463472261)) (node (lf 12550791339) (lf 1116998268757737488) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998050958) (lf 9298167932724164952142) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 74772159692808) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 89620667334684) (lf 1099008064067829820) (lf 5301739535)) (node (lf 3825508373) (lf 981870486714220572) (lf 3825508373) (lf 3825508373)) (node (lf 15101272279) (lf 882810539720867852) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 134149814124556) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320429704) (lf 927848738104918074) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227824150620029082) (lf 8265123222106065813544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537232) (lf 891817740720455718) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249018081) (lf 909808493958610964) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564823) (lf 1080983770423492698) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 9150666024534118629430) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664420122792) (lf 108858027147334) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178821) (lf 16375218212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 7231970454783723536440) (lf 11208417415)) (node (lf 15839084684) (lf 1135024762163740688) (lf 15839084684) (lf 15839084684)) (node (lf 102158438020455122562727954) (lf 1135043453861691476) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 1098971776693911560) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 878304193193394216) (lf 1099008064604700740) (lf 5570256915)) (node (lf 135801968418983) (lf 9298275991627431346204) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 1004403881905946644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 1098993767195230220) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043618171440365453450) (lf 105564055699520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 8855274920576303972398) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 860290894866645042) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 990883183660941348) (lf 3326217) (lf 3326217))) (node (node (lf 1843361) (lf 837755296490422288) (lf 1843361) (lf 1843361)) (node (lf 1777801) (lf 9150566947541339553850) (lf 1777801) (lf 1777801)) (node (lf 9224444023324234301610) (lf 134155385520202) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293515) (lf 7969822193439333613606) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11342520453) (lf 102265520603152) (lf 7969903268128231079992) (lf 11342520453)) (node (lf 3154452497) (lf 8043537106642709839900) (lf 3154452497) (lf 3154452497)) (node (lf 46734814781461) (lf 105013293342740) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756623416) (lf 846751502105542664) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10537312403) (lf 878301994572759086) (lf 990907372917112912) (lf 10537312403)) (node (lf 8120639529) (lf 8855256902879259574312) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 105014500835364) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 1098969578475929620) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 981897979403911246) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 1135002771931168814) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1004411580903374904) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 891813885987192868) (lf 3178789) (lf 3178789))) (node (node (lf 100617059377319) (lf 1008898681950502928) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722117) (lf 1116998268757901376) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 134155385585746) (lf 16980517101) (lf 16980517101)) (node (lf 3359063) (lf 1098997067474993190) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 1098976177022189610) (lf 548869)) (node (lf 100617059360903) (lf 837765192095219728) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906463885) (lf 9150548936441364922432) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 134155385634904) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 107215269134352) (lf 1062950674377605176) (lf 5033271307)) (node (lf 4362412049) (lf 7084333436405832597532) (lf 4362412049) (lf 4362412049)) (node (lf 12544200349672429731908) (lf 1004393985495842824) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130805) (lf 7969876220142187741192) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237139) (lf 107214061338670) (lf 1062970465587003472) (lf 1237139)) (node (lf 136902151184567) (lf 8264979106917989695528) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057749) (lf 105015708942372) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 6789203541226405904404) (lf 2105535) (lf 2105535))) (node (node (lf 103914386137229) (lf 1080977173353726030) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 8855446057362144362542) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876165) (lf 972882535221231672) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 990893079265738788) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7231952437086679138354) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 864793387331960848) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 1135020364117213262) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194641) (lf 6789068426640514777096) (lf 7584194641) (lf 7584194641))) (node (node (lf 1206980094170578948) (lf 138551552344080) (lf 7969885255928744820796) (lf 1206980094170578948)) (node (lf 1089971177395601554) (lf 8265006121918684200988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191327264458147414166) (lf 1004423672310235144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 1099008060578168840) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563942549) (lf 963877534855512118) (lf 14563942549) (lf 14563942549)) (node (lf 94905178124558541550665754) (lf 963862685006069800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 122610311200804) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 7453331363877431509012) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221260487139394) (lf 1080963973643927606) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16711999657) (lf 909834883244310596) (lf 16711999657) (lf 16711999657)) (node (lf 3391803) (lf 972886377069330468) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 8117459203021131530290) (lf 13221666949)) (node (lf 15771984011) (lf 1117005965339246608) (lf 15771984011) (lf 15771984011)) (node (lf 62127843434513) (lf 1080981565829988436) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 6789149491433807593480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 981891931620196380) (lf 8707773037675025088580) (lf 13892706439)) (node (lf 1499191) (lf 8043744272225569259548) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1004423672578670604) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792889672121417788) (lf 7305739392490930634764) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 981886984287633466) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 9150593959243499175976) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564942040) (lf 134153237741606) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9482761497348356702400) (lf 134150351355924) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1318945) (lf 1080987068958376032) (lf 1318945) (lf 1318945)) (node (lf 14430036103) (lf 8265006138411358617658) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 1004423676470984774) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 1062968266563715108) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 1098981675519934520) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 1117015860944044048) (lf 3154468903) (lf 3154468903)) (node (lf 133605361344659) (lf 9150593984532266614870) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 6936804508817045258248) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 963862690173468712) (lf 8707836089169320017990) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 783718699776720936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 882810540257738772) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131196) (lf 828743699055018004) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85835946946058649289785356) (lf 1008911880586788928) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 7896071250339426730030) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 93463857414180) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 1008892084880637968) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 927847081992372288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868458) (lf 118753631862864) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490127) (lf 882796791798988838) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 8117414162626811232298) (lf 1138821)) (node (lf 8486285992611741450374) (lf 981880382318559248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611341) (lf 9298140903429819285568) (lf 15906611341) (lf 15906611341)) (node (lf 16175194347) (lf 134155385667676) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 13086916624) (lf 8707809059874974351416) (lf 11476770955)) (node (lf 1369129474180055056) (lf 8855220867485170778140) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 65426915254343) (lf 846751503112175624) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956283609) (lf 7969885227341442498568) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 8707836095766389784658) (lf 12282159251)) (node (lf 12953526441) (lf 7600923341861002149928) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 107764957872164) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056383) (lf 1098976175545794580) (lf 2056383) (lf 2056383))) (node (node (lf 6936696433977169445004) (lf 117658683621460) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231151776) (lf 9298239972726016966702) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 134155385372728) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 972880879511109668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 8707691962986127622194) (lf 4630585349)) (node (lf 11342766217) (lf 1135009369000722448) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929432590) (lf 9150548944137946316878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541484) (lf 1098959682065825800) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1155211) (lf 819744752848519196) (lf 990895278289190972) (lf 1155211)) (node (lf 3825623077) (lf 927827290783072284) (lf 3825623077) (lf 3825623077)) (node (lf 1777753) (lf 860268902083624972) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 666609716033650700) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416458889) (lf 1080971125167358006) (lf 12416458889) (lf 12416458889)) (node (lf 138001394393267) (lf 1116985074618368040) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 16376389668) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 8707709960891962720276) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 1080981571400237142) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 8265105215404137693238) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2040037) (lf 1004418178778546244) (lf 2040037) (lf 2040037)) (node (lf 3350935) (lf 972888576092618788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 972875381953134642) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 123151745450000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884099088) (lf 1117012562409111636) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1135043461982863588) (lf 8117315064743311228936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44531361882121) (lf 1080971123422527516) (lf 134153572581444) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 8855419025868775440412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 122605478903828) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 846753701128798220) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 1080966176089964602) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 9298275998224501112872) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 93464864358442) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3219847) (lf 1098997066267033620) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 1117024662070427760) (lf 4362346513) (lf 4362346513)) (node (lf 1630405) (lf 981886979388637242) (lf 1630405) (lf 1630405)) (node (lf 15906726091) (lf 111057050402890) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 765703201487142950) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188972292932182022) (lf 107212852920336) (lf 8117450199120411656248) (lf 1188972292932182022)) (node (lf 131403384938639) (lf 1135043453861691408) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 9150593986731289870426) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 828737103596027912) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 1008898686447255592) (lf 1062960569982255178) (lf 14161240211)) (node (lf 3825655849) (lf 9150368779262130241576) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 972882532805312532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 945837291111481364) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663780156267462668) (lf 1116998271643877440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 9150449847353957941294) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1004421476105519154) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 828760191729549348) (lf 3440925) (lf 3440925))) (node (node (lf 6778331173) (lf 783718697226534928) (lf 6778331173) (lf 6778331173)) (node (lf 14698537163) (lf 8855365002464456196160) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 129749620613200) (lf 16175177963) (lf 16175177963)) (node (lf 3162451) (lf 7969885243834116915238) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 909820588586516522) (lf 1138823)) (node (lf 2751782949) (lf 1135002771930857488) (lf 2751782949) (lf 2751782949)) (node (lf 129757137682572) (lf 9150666030031676768320) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943823) (lf 630578717038575624) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 119859854393360) (lf 1098997068682952760) (lf 11476885643)) (node (lf 3959840787) (lf 7084387479601361141788) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 74773166686216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641107641) (lf 990866690986868744) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429905047) (lf 1135014320159031342) (lf 1098999269853724760) (lf 14429905047)) (node (lf 1116998273120780456) (lf 8265006128515753967656) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353243) (lf 12818448420) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 828743700665794580) (lf 1958111) (lf 1958111))) (node (node (lf 8117414155484147122316) (lf 123156241842260) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 7896071254737473241142) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 1004418178241675324) (lf 1892519) (lf 1892519)) (node (lf 3326257) (lf 909834881834975268) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 7748479285549995622450) (lf 2483200005)) (node (lf 10994736881380318601250) (lf 981890277923356688) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532684431) (lf 9298140911126400680014) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 882780298319003656) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286285) (lf 864780749122306076) (lf 8707836083671761879100) (lf 1286285)) (node (lf 3422855189) (lf 9150512887853136592924) (lf 3422855189) (lf 3422855189)) (node (lf 66526963769429) (lf 860288693293219852) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250171) (lf 76971182948364) (lf 16846250171) (lf 16846250171))) (node (node (lf 972865490509791368) (lf 864793393975787578) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 102816351084699) (lf 8855401018067335692328) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 860290894061338662) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 8117450179329202356244) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 1008926174237950042) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 9298140897932261146678) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081577) (lf 134153573490756) (lf 16712081577) (lf 16712081577)) (node (lf 3506497) (lf 118753162035236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 1098997068280299570) (lf 11208302727)) (node (lf 15906349197) (lf 1008923970718318608) (lf 15906349197) (lf 15906349197)) (node (lf 102158438020456222141603906) (lf 1135030259721961556) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555110105316) (lf 7453250292487068925960) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 82209907356971112272592904) (lf 783718705078321192) (lf 8707836088069808390212) (lf 82209907356971112272592904)) (node (lf 135802102669491) (lf 9298167905236374257692) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 1004400583371014164) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719069) (lf 1098986070613721100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627467) (lf 1135014320964337722) (lf 12550627467) (lf 12550627467)) (node (lf 8389107741) (lf 7084387489496965791790) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 134153237774378) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 882796790993436708) (lf 3211529) (lf 3211529))) (node (node (lf 12953329821) (lf 756690501989793808) (lf 12953329821) (lf 12953329821)) (node (lf 1777861) (lf 8043744288718243676218) (lf 1777861) (lf 1777861)) (node (lf 16846250187) (lf 990902981514461258) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 6936804525309719674918) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11342520455) (lf 107214061027344) (lf 7969885253729721565240) (lf 11342520455)) (node (lf 1071961176664227982) (lf 7084306414808068325404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369429) (lf 9298240000213807661152) (lf 48933972369429) (lf 48933972369429)) (node (lf 9150697582724241866934) (lf 8707691939896383438856) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190509587) (lf 1134999476013858856) (lf 8707836091368343273546) (lf 46731190509587)) (node (lf 66524279136297) (lf 819747496795750440) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 1062954525352886292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 6789149498030877360148) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 113262784577614) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 1008901980485746734) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 134155385323570) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 134152364376100) (lf 3440927) (lf 3440927))) (node (node (lf 56628003266567) (lf 927833887449874448) (lf 56628003266567) (lf 56628003266567)) (node (lf 14698504331) (lf 981890277923520576) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091621) (lf 1004421478253002834) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391829) (lf 8117513239619590307878) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 134151827750954) (lf 1204363)) (node (lf 2751782921) (lf 1008906378532012048) (lf 2751782921) (lf 2751782921)) (node (lf 44535523139655) (lf 981897974504915022) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 7969624018563054534664) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 131954482479120) (lf 7748515319844572790844) (lf 1155085)) (node (lf 133602945163411) (lf 9297996768450533867548) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748167) (lf 972882532000006152) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 1098993766926794760) (lf 2056315) (lf 2056315))) (node (node (lf 12416376969) (lf 927841589735833654) (lf 12416376969) (lf 12416376969)) (node (lf 67623924949035) (lf 927833887852838952) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304989) (lf 122609640030244) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 8707691946493453205524) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 136352529055828) (lf 778273) (lf 778273)) (node (lf 1630403) (lf 9298023804341949300790) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 134153237921852) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 990899676335603748) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 882803388868755506) (lf 10000343173)) (node (lf 11745452171) (lf 1135012667535654928) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998018190) (lf 9150666037728258162766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 972852292208590856) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 107212853379100) (lf 891820483728162884) (lf 5301723147)) (node (lf 4093943829) (lf 1008892084881096732) (lf 4093943829) (lf 4093943829)) (node (lf 15101272279) (lf 76972189941772) (lf 15101272279) (lf 15101272279)) (node (lf 68727732019261) (lf 7231925394598193938444) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 972878685320413320) (lf 102265520816186) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9224227824150619963546) (lf 8855419032465845207080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106389051217826615441096736) (lf 105014501179430) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249018049) (lf 1098989369685524500) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826967) (lf 1117012567442522202) (lf 1826967) (lf 1826967)) (node (lf 14430101703) (lf 9298276005921082507318) (lf 14430101703) (lf 14430101703)) (node (lf 1925227) (lf 122608834707526) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 972892974139195428) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 846777890384609336) (lf 13355901063)) (node (lf 129754989936780) (lf 1008926169741606928) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438020456222074355730) (lf 8265123247394833252438) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 6789203534629336137736) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 864783498371137576) (lf 972886377069412422) (lf 5570453523)) (node (lf 135801968320663) (lf 6715398561528040243240) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 846758098034458644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527037) (lf 1098997065730162700) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1286173) (lf 107215269298240) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9150422825756193669166) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 846774592856358962) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 134151558971428) (lf 3178765) (lf 3178765))) (node (node (lf 15101075617) (lf 864776894657298448) (lf 15101075617) (lf 15101075617)) (node (lf 118760544960648) (lf 9150593969139103825978) (lf 118760544960648) (lf 118760544960648)) (node (lf 1941613) (lf 115455096930384) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 1098979475288686630) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1384585) (lf 107214866432016) (lf 1098989372101443640) (lf 1384585)) (node (lf 7583686697) (lf 8264898035527627112476) (lf 7583686697) (lf 7583686697)) (node (lf 51133264076869) (lf 105015977697340) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872528070710259286072) (lf 7969840191345168711688) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10537312389) (lf 837765199141748782) (lf 134154512121936) (lf 10537312389)) (node (lf 66524816023593) (lf 9150404808059149271080) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 122606686879780) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 6789167512429386874900) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638229) (lf 981897981551394894) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 8855401021365870575662) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 101161445752888) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 909828284765110308) (lf 3195173) (lf 3195173))) (node (node (lf 96218610196615) (lf 1080956277062172688) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463941) (lf 1135012667535818816) (lf 15906463941) (lf 15906463941)) (node (lf 1974509) (lf 990910678095855704) (lf 1974509) (lf 1974509)) (node (lf 3408215) (lf 1098999266498281510) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p38152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f4937c5690c9d200e41488028f3b21243ce526d847a0ce2935c14f031d49a60eb838ea4cf076c1c7526583ba132409e52638e3609bc0e2526180c2167c1e5525f818a030401343ad872a0eb292ec56b003a083a92dc37b0cd6042c17252598a521cc42a0446d874611b292bc10d245d49560e58347028a05aa929c7290a5a493422a880b101a218442b881f0ffe47640ce849aa4a31ca425b85092476493e0e6882b02d61dce3dd8772a49b0524353845509b93e6e357833a9ddf3bbc7cd8eeb08f63e7a925c4b70966300a2a2c5290a89492625b84b31669491e308860f0af149161bd810b05c1490e0e68509248314a439491d9247f19ec91ec823108f2124423523b8a5207342848540a473165c2de52379e72436423b90d4a46b3d4486d847d222511b6322846ca4670534055818ea4631cd42fe86e6a45f14d433883c5095548b677e8ff908fa3faa915ccfb1bfa11f46dd52299e6242d423e90a2a44f0774264813888db03c423652258a0614246375223828e115426d52218742176c2bc521f8a6213240ee87370a950cf61bc833ca43b06a40d98134a43713240ee854aa433482c0ea81b30325485e073846ea42b485423c84731f3948567df847f1f35484e02b8210a42314cc29a8468a41f16742cd871aa41b08f419d520b83aa04d2904ca3d182e481e1428b6ea40b0e8c073846c9de71abc19e4eefa40a3bbc23c8ef2a40b121423e8fc0a32f1cd48cb5203874611b23adc81d0eb5480686290c9083e433a8ffc1e70b2e083219fc379067d47f61bc86af067d47ee0a78194a3f31c7c362427786fa09da8fbc37703ae0e22863c5c70b92431a8fac27323e7187430c857887530e541d4423b83ca021411d454f8e82153a1c8c745072147c68a7875ea3df034406a8e18a3db1c8436251eb821a12a28f4c3790c6e18ec1a051e7806a0eba8f2c1a9036604da8f1c1e5011208ea1d7c57d075d1f1640e87c4a3c306a40d9813ca3bf162436f864ea3bb1b8432846bb8ace15a435d513b8b3e44ea8edc0fb02d5476625b8540a3af1ce437451d58e8a077c1c7436986d21ce41c751d38e4a0e0a8e8c5290e5a11242a151cf872a15f41d551cd8d521ccc38d51cb873e14dc29a83caa3871d148e151c98d161a6438d51c7811208e28e2c27f051228228e1c53103be153a8e0cfa30afe43727abc225043e3d5a09fd10b0afa433a09dc13b035604fa238c0f108e10b461b982d0a37f00bc1d58069237b1d5c3df51bb805e0eaa8dcc39f00b603241e551b7804e450c14f82e4a36b118c60f51b38a52150c0b491b190421db642b876ca35f076c8d6c10d02791aa635586a90af146ae2e98620841f079c107513b83ce44ea8d4c3770e7e0c1c1c851a786ee0e428d2c5850d2a16f28d1c14709bd10f629b80c9087946863db88279052209a8cfc04301c2009a8cec10b03b60c1409e519b8d4e0524193519986f21adc8cbc60f0e35465629983790d721c6a8c9c64501e20a9a0ccc6350af2199c3294197832e06a40cc51918b1e01441de518f843646360f0806b23171dfc3abc8510ead462630a862ea30f161484b51858086460e0c38100a3031cd4372517f83c2179c8bec8330f0145ee01480cf014545e62e285e4a2ef039401351758b8e17928b9c1d5027145c61d585e922db1f04419c84110651e3e8b6878ea2df19d408b82e48fab1f548b6c84f0f7945ae0918119038945a632186b90551459e33a8117095145960e681a70a821dd4430881ea2c71f54427875ea2c31a1c346871aa2bf184c317515d835a06ac13b871105cd456e30a8276a2b31ab427951578a62153a2f5c597045a0b6402e82108bcf17ac2a985e6a2ab04948a9c11b038945362e285e881c3038c07081c4887b187c21e427586fa09d2376c5370c3e1102375c6eb0dfe1bb2899c1eb2265001e00380032299454629b843c8fa320743e847dd8fba1e3a3e4c84f0fa91d2e3a587c89ecb171c2e28f64a29f213c3c750158e9e1f5a002c0050006171c11c47f5821a07123e5c5c70b8a40523a8c7510fe91d3e3a787caa29b17141f4514b8fb221043f951498bd21f543eec84f10611e2e428878a84e30df413847538ea61f723c8c78b10a21e423c4c84f0f11451e07381008ed3209441f8768a28b044408a8026a287044c0878026a28304240838026871f0ddc1c7513f8d5a0544279513d8b0618ba89dc061042144e629983ef087944de1ad81d7071d44d63d2886110a52e7607282a68caf1c1c381823f04e9194632b85610ca12bfe5ce82fb05da0be457f4b9da26a2e741778b1aa26b0bc417e8af4a117294c52784b5149541ae845847308fe41aa845d06d08f2422a899c0e50c760a9a898c1ab03660652897c1d5021604f20f8c1ad036a06520f0c1e103e144b68969131225d44a68949133055a0ae47b95133a06a0abc7c651319f260abc81e512da25a0ab415c8f76a24f1c1c37f814f0679243e487896d110e0a14481490fa24e243c140889ea25f419c896cf8b056640c2895c283051a281a894d0291f020acc82f512785060a3443b51258e0e1c14891c05900ba0712890c283051a285288fc309021604ea88ed11d096e12cc62f511d98de12c46304f4980860402754c47508fe3d2270ad11d1c2a00a40168ea89c2b447471180331c2944760158031006e385a88dc1d30705) (ReplayFast.packedGroup 6 0x4a9a995c5fd0c5d4ca61e1843aa64f06840b65325821604e2991c55f0ade194a990c3c3087d4c7e4068820a63b05b43b887b6a6371d048ec53198e6a17f48c452eba5de08f41c781a9035a4baa98bc70b25914c56103829b004d4c4e11e91fca5d3051497453118296053401352e9869e4ba23f1c80d0fc54c3e0a791fca61b1634329530b8e021c2437453098ece20da983c66d0e354c16359833d260718fc38d53018e860e3a97fc7b7104e1512976c14f25d94bf601a80a6a5f71adc19f52f9847a4b240da91fca5ef05141a3816ca5eb142c979c723076d4bc639c9266a5df08f437f8703067e06d496452ed847a4bae964870b067d4ba63528328a5cf1d042a647f58a6a1fd2972c74124d94b8e41c87b2a5c303fc07e8026a5bf12fc8d652b58e6e4ad296ec745259d4b6e3a2854ca5b3054495352d78f0e1f1a96ac1bb02694b4e8a182e6a5a31ae427b52cf83b60c3c8d345f98bf215e2966c10b05c94a4e3049292a5971acc0a982a106814b2611e8274a58f202c3b552c58d8e4b0e3b9885ca58308d412e52bf835a06ec09b52bd82160b9a95dc057041d4ae6303862ea5074a0c1db52b78b2e083a95ac1d90a421532959c51d0a994ac60a884f4a55f182421652ad8bbe106a955c1470a0a4aa635184dea54f0fbc27a52a5a2fa17a294dc1cd25354a8e1f9809ca5430fbc21e526d83b249b294fc15b0d7213d294ec71109554a6e8e89299a36205b294bc13b02160c5a94ad1a1076d4a4e05e842ca523051c351845509b94a3e30a8274a51b187c13a528b8ea21f0a944c35905514a1e35184dca50b06ec09e52838d8e4a0641c882087230ddc1c85277899249ce0ee9156a4db147c2a652638ef6207a02ac05300aa0712929c5830b7949360d3882ea487184c21f52418b0648e2911c3bf09554836391850b0a8147d613b915b0c3a16f28ecc5ff2311474e30a8272a38f1eb441551c581e2191415451bf801a006408051bb86fa49ca8dbc37d24c546ce1bd91b6a2cb14a48b25171872a45c28d1c1e724ed465e32f9252a31f12dc920515d86fa47d288dc1cd236521a61ca91be90cf00b48c74865896e490a431c52b2445218639491d890af0de493648558a564932428c6ab232d213e1be920c90930a2c8e2484186de474a1d7c395075d20fe1ca91ba905317248e3481d8e8618ba409c52b2345150e0d7915c846f079411b423983ca08e21f6c39907d90ede2948542872f0e5c1db43bd872e0ef2169c37305a507ee0f181fa83f3078c0fc43e987320fa2167c373059d0c961b883248f770dbc88d438386de0e0a1d5c39507550e9e1ca83a688b70e6c22d43b9872e0ee21ddc3970775115e1cd845688bf0e6c22f44598736116226dc52b09b5137e29584de885b14bc21644d98a5613623bbc7bb0eed1ee63dd87b88f5b1eec3d647a18f761e820d3c829034d1dc641487708fcf20a43f347af9052204a3cbc7af0f2d1e1e3d787868ecf1ebc3b3475d8f5e1d723f6c81d0fd91d9640e8764907b20fc41e47e5907e1f923fcc8490ff11e66424879890032124400483990ae2152406c85710191fde42b87f68f4f215c3d3477b90c21dea3a6c8610e99202e430880a8ffb21843fe47e190c21f823d2c8610f491e6e430879a903720e440d4809907220223d1c8390f45206642088188fd721043f547d990821f623b1c8410ec5201e42888068fd321443f44779909e1de23a4c84f0e911fbe42787ee8dfb21a437e485f90c61bf2417c8670df920b643286fc8ef7217c37e455b905e156a3bcc82d0ab5069e3bc81a68eef1dec0d347758eee069a3a6c775034d002e3a6800a8e931d24005527f839a14a42a1882110ae215435286c486470dc4191432786e20c9a194c3710651138629584e089bb14ac26e44978a5a125a24dc52d093512662968498893b14b424e442b8a5e10aa214c52f085110be297842e87cf0e641f343eb87320faa1f2c39907c911761cd845c8a8314a42a0453d8a5214f229fc5290a7d3aa62418ea8a4b3074c92c4f9b86f23e6a8acc53322b1153e298854e8723077c1c8521b8a62486a909c1e7242547ae29a91eaa44307a49104ef386f23bca90bc3a3242d47460e891d0a3c717248f144718c8a11c28b4c1eb22d1466e1b8919aa3230e5c8c8515b86fa456a89fc51b227d09ce1be827284f30df413c44418a6e1102277c53309dd0fee1d083fa973b07ac5ce443b8a6e10ea21cc537087110fe29b843e85c70dec17142e786f60b9a174c37b05d111a61d1846886830de41a0433b86f20cea19cc379067108460f38210841b079c106421383ce084a151c1eb05450a9e0f582a688d70e8c235420b83ce082a256c535095912ae29a84aa895314d425442e186f60b82172c37b05c9195e0608656a26f0de489b42ab83d60aaa152c1eb05490aa60f582a8849f07a412743cb873e0f2a237c3a308dd129629a84a4894f14d4253438b86ee0e2a1c6c37707190e261bb83888a9714c42a5527d8c2644e227bc53309ed13ce29984f289e314cc27844f58a6613d22a4c5310a91151e29885468a9b14c42a65261873e498292dc30d24b5495e2619256a4230e8c908436983ae0da28b3c53522cd464e0f59192a2df0dec8b745eb83ce17aa93dc5850c9d49e602c820ea4ef165c108527582ea0712939c0e701c247ac8dc52718b0a)) (q (ReplayFast.packedGroup 6 0x45b42f2544586f60ddc18b803b042a4b5aa21d43f19f1510610b92d6a87f0de41bd8d30a87b007c151543b86f20dec9bd5439809a01b2a19c293282d50c68be85e4a85b02242e4841f07d1506e11281e09b6f03340514d459a8a00bc0148cbc9a8b324c01a8c808ec31d843ab806a9a2320d43b29410991340541f44c85990a0dec1be91ff045a32246888d0728623332688cc89190a0dec1be91ff045a506c6888cdb056e3562688c2bd286532360de81af027932261bd8c8506fa47fc11781af045a06f49ff8c89190a0dec1be91ff045a343c6bd8db722660abc6b14c89990a0dec1be91ff045a08bc6888d45191a32a489982af19113516688858106f632141be91ff045e50dc2cb821300960854a104d1186f632141be91ff045e50dc2cb821300960854116837906ee320c6838d2b1a2250b4658806b0eb21d743b187c7107e15f46948d451a160e0451380a9069e460e3028a3e9a8b06f40d786df0ca2345e349813c9a230dec642837d2266340c2cb82130032003468891831a1534461bd8c8506fa47fc1178c831a8a34441168d0706f21c640e08377070210fc68b80d5144e28c418d841f1a02503c6895437807600bc64154358c7215e2a19c2af28363352a18c2b12836340aa17c085010e352ca078da4a85b03346585409a81207823c7c78f075550960279424a8570a341428b64a853162436e864ca84f138c2345425819a01aa9fad3f50759508e31c9204a8434fd41d5541f8dbe1952a0ec04f00d9506e1bc837b06fa0a94151856928330064109541786f20dec6db8d311ac55056047824ea827063412d5411810a028aa07c37906fa50362ed809b049d4fd63e3875d00d94fce2e483e8a3171d443e74d47a31607826a2c37b06fa34fe2cf8061042534ee0438d3a9a7b021c0534d3b8f0a1d940534d378c721932699c37906f633f607886450555178e41985e2990b321467e4d318c760a92668c085014d32169fa93f31a620abc6998315190932ce3b18780990b4fcc6988d47056634dc1578d33056e33449fa8215025232140168cb30f0a07842bf940d1a8932ce9f98d31056e33441578d3302523214016875b0f8a32cc69d8581075532ce9f98d31056e33441578d33025232140168d47025a4fd410a81bd0e32070438a858d0ca634fc2b4863900da32cc254804b009e100469e91510795503636f8650a81718e499654098f0a1f141d5540783123d22a02c6dd0ca134fe03880cf1a7d500e371836ca80306f40d7807f27ff0f5c09e53fd893e48129fdc07f0279116e31980df08b54fe6266869ca7ef18e490b53f5a7e634c41bd837719fa0abc69993f5062d4fce1bc837b27e54fd634a8d46a7e70a9431d8d46a7e3015c10553ef86a621029f6c3710d4a1dea9bfc1ad036a4dfa9f5c349020a198c14a82ed05a221043cd87b0a7d300ec96bc3a725ae07829f3c1e903ce09ca9f2c46509594f8e3a192cea607190c98153e18d4a1b1a9a5c02724be4d2a9efc1c902d9080613a8277048208042bc53dd821a04da9edc4fd0d461c8c0e692f506ae4dc29ecc095011610529c2c1d1017a4e142a253d783b60e229eac04d005e01b48de83a8a7a7056c35c84f2a6e71c8c9b953d18e7a1a729e7c73d27894f360ee92b38e6e4aca9e5c1450d4a0c9a9e4c36123f94b6e0ef92daa78f1c8c27e83b6a78b07642a553c386ca0e3a892c703224a09da9dbc311276d4f06285816ca77f1e743d447a78f4e217a9dec50b16614eee28592c4a77316041d653b78e7e469a962c34f2589467e04781e9233d4ed6282850318ad4a660e6814709fe4a642a053b3822e12b2941c6a325054ec632f867ea75f052c0c753ad81de03ac0e251ed8d4614048f653ab86f2053c0e25321818e184c99053a9829e0cfa9d3c15107ea13d226fc6a30e62052426f93a59016214c36253a3984a11145294c3f888a2fc2530cc35088a298261dc1d50325291e5238c7514d6111461f4a47948e11242238c3a948f299c2218a46a743187c064843ea547030c951539f947a44845355369820a4da29ced37b22594c3e1b1930ea7370dac30280b704c54e660a78ef2a72f0bb451153958c76194a9c9c1470a06476a989c14f26254e460828663034e1e7c168538f818a081c13b5387a70e0554151536b8c3e4daa9c6c271271706ec1745387a3264e1c15253898d461b1a9c3c64309e545a6384916905c94dde2839376a70b10b49c1c7e510494e0605b835f23f54dfe05b818ea6fb0a548cd537b81ca0a8a9bcc11709554dde8f6928123a14dd608684aaa6e715049b8d2810d894a0e3919282a6df497c13b536d87460e84278536b819209da9b4c66305a14d9e1fb815909e94d7e1f7935ea6cb03ec7a85363820a198c926536182aa07129afc6ff0e0613d49aec1b522a14d6e07d8f46a6b31a943518bdca6af0c0c8d393558e021c0c99f5353a58605b29a8c4c923854d3e3b887aaa58b051435292c502d94d36963816ca4ff142c93f534b847e09d29a4c10d24454d1e14982e4a68b051c26e5343836a13d29a0c09f04b94cf60fe827304e21c4499e533f83fa09dc99ec1bb05cd4bae1ac92eaa51b0324946533b806a0eac99cc0a30ece1f1a99bc7c7075520762ff881ca66b0efc21f530586f24c12999c03f00aa009a998c3bf08714cbe9408540a65b161432952a78d5a) (q (ReplayFast.packedGroup 6 0x4f0e0eb93c2a89b12dca2655038cc20b42a80c35f29ff08f4a2854fd811e022c13a54fb876e4e0c21754f982a213caa7bc1d90a9153d615e8e44a9e71c443858647248d53be35894eea9e306cc0d58190a9df0544230851909e553b62e983faa9d7172ca74c5830af13dd602d81c49db3080c1734e1f9db203540688e1e9db33a540668ed89e1b3dd478682b31de13dd615f82b51ee9539e7a382b720a9539682482b71e7532066408cbca9c7085c64254e1a41e448c10854df89fe1502a63c4b5298d319e294852d18cd537614a82c0a9b7185c2bc54d98a260fbc9af854d035206b427a870b22a1535e05e84470c1210baa6ac1df0e8a152aa69c7030e161b929b0c53326c1513e39f944ea9a3051ca644a439486110c52c54cf8962215498f853ea99b07340b554cb83a211149e354c9839a05b297bc1cb25ed531e39493b0a98b123422d54c3860a04e2a60cb27096a2caaa5fc63b0c9d5156a2a8abea97b0aec68654bb8ffa210aa5cd4b91a0a0afc6b054b9856e0ad468654b79846314c2228a50a96b00041d654b3847a4f22a58cd2f056e35daa57c48108f637daa56c0e5020152ae00c82a69afb14d429b8d7d24c234d2a0fc589283d52a6a5482af05723582a54cd790566356aa53c75d0fa5529660f8507186d528e299853701220feaa50c53b08a1527e1538340a92f525c56d549d8a0a526e2858c4aa933007c0804867809a219aa4bcc7309fe31daa4ac7590ec6028aa49c41f290952465e4828516ad523e0c585310a6651c2a20c63b288113566278c5509fe2b0a269c4d509a64932a46c5350a6e35249308dcca917350c9308dc6a66f00d40538767266d5226268845ca90f0394154482d908e20b28efc029019e1d848ef4a45819e107c5228a40a90b01442c783baa9071f646ae4a458a6a14cc29b8a4308aa29123bac8010ee952062e287f30ea21f643e183eb00060ebaa3fc28d17ed51f62988533158a314427f8c56a2e315f48b8547b8a6614dca3cc09b0bb60feaa3bc0e528eb18ec15454738f860ea2a38c6e10a4951be10d93d4a8cb133432854638a6a14dca319465185a111452c546d897651ae40387be814348f429e406980d20284a34c7630eb1519e35387a726f9519629a85370886112452154638a6214d429b8c2b18ca111c52b546183a61cc435184fd06a64fbc97186c4a8bf00a4066945d9a8e01c2a2dc26703f5516629a853328ad484631c9210a8af039c2354471874611c29e2c7230d95148639b852127895156562945389fa2af2a28c6b902b60cfaa23c57d288d513e0ed8313234d5136294850710c2512e91e867ea8930c2417353b980a207ea9d9c5971ab14b5e35684eea51715a410851df819e02a28a4c6bd0bcd0e6e04380a281bb0e6c06e80830e9137ee0988121038935c60a884f69abb021c2e283e88477171c11d4d5985aa08423c5c6af0dcd002e3c5800a998b19d49d94cb9810e17148a483e8996f00cc0168e1c996b0dec1bb8215288532062c0803b196a0acc1578cb9196e33e40968cc5198611fc64092d69aaf160401d81e09903321410d8c809a3b4a2c1d64c818252320267cc37906ee062c68e4cf780764ee2673c137046204e2670c731076d336e3958cd38706340433f4caf999a34cc6578d63056e339a657cce1199a34cc6698cb5056e32ba66ac69723b9334e6ac8cd319aa12146b88d5d1ae9334e6ac8cdb19a533ce2c2863919d71a4c3294cdb856e336c6798d5d19f1336e23c847f19f233ac677863919ee0abc66d4cf78b0200ec34b865123be1af46fd8cf699a7094466984851aa635746ab4d599ab235d46ac82b719f135662c0803b1ab233541d687c70f0e512222ec0df08b951262c0803b06f60ddc0f082af042a510c66d4d59856e160401d837b06ee0eb43e3878703c20af410a8d5928871a5418b4d5d86f20ddc0c68d1d8dc20db222ec63308b933866668d331a3a357415b8ce0a8831b74a1bc5890ca934766668d331a39505e69982b31ac54fd62c0803b0755347615982bf19a9342e2e385e89a031ee44264ccd9a66340c6808d1d1a1633326fdc5c722e1342e15a8d0a9a3b34cc6878cb11bf634046858d071a060dec1bb812d1a4234749fa8295068a2e529facd0f025a348468e837906fa0ddc5ac8bc3050228a268ec04308ea11fca0b45558aaa0eb2680cd331a1e37ec6838cb11a3a0de41bb93f5199a340405b836c9a0300e46588d2b1a021f14a2053f584ae34a42be8d1d190a04a46419437009a087c9fa4d01906a0de41bb825704a234a4680857d0b8e02dc1b686bd0bd1510636f83af1a513476a208d1d06f20ddca248d25031a512c1b6544188fa11d4666812d1a4137ee658837906ee37eca209443289a347423e8ccd030e0db2a26d44328820de41bb944906da06346925443a886340aa20cd032882510e1568d0aa883510c68e94492881512e3708d2aa89312146669433808650caa21c479288334ac3708d24a82f347469280e7282d50ce0c39146a82f06240804dfb9a0632c464282c906f60df41568d0b04a234041338b529b1b1e240fd4d339a660de41bd8d311a5534ce1498d330b02505a699d4332876510c6c6803b1a6632146fd9440a88b085c0f04dfb890611f46fa86931bf536366998d8d08fa50fc6fd4d8da88a0de41bd82bd054a18ec6c65447875a) (ReplayFast.packedGroup 6 0x2ab427f8c0eabcf3b648d955e1abce578254fc34506a20d4c54f566383d20972b30c57f28b9597e12f833d049d31d61758c74aae70734ab94c7586a231d256cca9105062b62b2ec661175d2f760a3814517b9596e133922cacb31f4c3ae806eacaf1eec3da88470d09592e2be9524aa430d4ca90531d83960d4498e962298eb4bfcb258c74acab2fe460a9365154d594e1a8834515355946b28828306a20d4c549565186a20d4c56d563d8e321c2c38b87032c79593e1a0836c98eb31d497f8c16ac9b31d4609964b85062e22b24c7190e2e591e046808b03895916076832d0545590e14a9368ac83119c279563f89864dd2b1ed20f042558ee28491a0ac7312dc5bc55b5839a56d2b1bc4c3235958ae25a81052c5558d615482e8ac67009401192cb248d58c60da8340ac5f57e448e562da26a4f82961c6a30a0a051c961562b89fe051c8b2562987464f4c4e156278e0649b2b12c50916214e360f481e703d64e32725ce4b044a3d62b11c1cb06a20e0ab10c4c323d5587e2308646ac3b07442228544ac371ca4afb923aac3308947264fff843e3ffaae2c5072b89585e25b85092b330becacc561583960d544208d019a0254f2b09c5690ade1882b08c83923f14b0e0b592c323f1583e9ca82e4ac1b193c896560b85ca0b8c089820eac133bd4b03c2171df958160d4838eab931434ae455fd8e3e57f2b01c213046558062a0937310461bd4affc8470cf557f60e695ceabf705141a591daabf3079c0f582e2abef48f434255cf86ae142cae78540abeb14b494886a310bf203442f55f38b2216f2a6dc61b29b557c684a8627210557be3819276abdb211c9d855eb83fe018aaf4d3571989579e1d1839f09494d5e0f583a30c8a15e22a1c30326ae07f42a155e58a2613baaf1c6a702921372af0d1450955577e31c86528d0b1a143788680aba70774ae955dd82a20642aedc0cb0389574639495d0abb307344ef55d78a2e13d2aeac0fb0911574e264854eaba314f4ae7c8231042211c41c867f0dea47e2ad6d5ad0a7d569625595a50949573627b81b30959572e35181472b931b14ae3d2c302d5570638f95c10d094cbe99793e0ab8b0d4c8d055c38a0e28ca958c51b25615396a72867eab83539436555bf8a56519aadec7290a8956e63cd95b8ab77007c00c80caab731e941678267064956de08b82e8ab6b0d5cab953c5a65e4f12ad9c1050935519e1b99466a49f493c1db55b1880e10eaad7c7291695539ea738fbcab5b46c4a6455abab0639123c6c78d277156a639185070a81569e285835523415696088846eab4706cc17455a189ea13bc0aa9202a52b1cc494a87baa9cb20e44224faba9ca3eaaa2ec02d28b9567e07681c4ab3b1b0484c559b84ce402aaccc3512341565e13381e4ab2b056c0a9846eab27170c2f25591822e0b9aac7c78703c136366c6877c800b00142f45409807650222f1c5e30f011da62e385e5000b20c441b914f0f0e00140f040d78ed2035a9dcc58f277156363f3842eab17072c1aa8840ab0f00ccac39410ab1300cc052958799660782ac2c14726a64e22ac1ce2f056e39920cdc0fb02df05bc0cd81708edf1c843b78771108e216c8fc95818dea19f2abfd2df247a19f2abec1452af703ec9285579860a0a92abbc3130ca155d63ce9502aae7142c96f91b102e155c6421867ca4ff1c8c93f556fa4c246e4138556d8e064b3aab5c001075555a61788a18aacf31645fd82f5174d559617b8b9aaac72c6417a8afcaac3305c1788b9a93ef27fc4fb955f888627f2aaec72d2531556e02e82109c6308a410e8e30aab3047c0e25557a38a0ba2aaac5170dc9554e0ad8340aaa3018410751bda37a01c216cc05d05b1553e71f821f1eb555363819272aa9712dc5195549809a5492aa3cbef088a3042aa2c4b714a1550e330944caa830cb4154553f852a540aa9ec71f0cfd54ee0688eb8aa73477420d55379d6e033471e47d1a2da0eba3c8c79103f51e363c687d123210b6616c8210aa6b00bc8b852ff83a64bfaa99c4bf26e954c63a583bcaa5f00ac71b552d86ba0aa28d0d25923421eea97fc73125fe1eeaa95d44b0a8954a60fe93e4aa4f1d941cd40a98cc21a0a052c0a900060292a92c02f00d646f441f5523904a20f4314552185f6419aa8fc26b0c41547633c8650aa3717148b854ab85aa52ac6ac511b81f6446aa8cc14b01e54d2e9f3934a840347cc10053918a5a4e4226fc35309bd4c560f59314a36715d48d9550b8cda542a640cd331901533e27d94cea8bf0894a2f5517806a0eaaa26c71f28994a0e27e9282a7d316049f45385888a4e129e0c1cd27814d962869364a32f12d48cb527f869a49faa75c59129d5537e0e694dea9a313fca68551580660782a89c035075945362be914ca76b13fc9da5125818a4492976c35f25d94a46281929090c7140c43148618a522182a24c743234d3b660898ed8a7cb042ca244cb7807632da9e5c66d27c94e9e1a793caa6270d8498952f58a324e9a96fc1cd25e94a9e28b92a6a5b3077496f51e78a324b62414c39523cd07960f288288f771cc43dd513f8a6644faa88d5112a2625541a388d2aa270d241aa88b2aa2324dc4b8834f116d543e04285c70471543624183acaa1715dc2ba9145004e0f1c255550981c20402a83c3f3018610ea9bcc67526f154162c885930e35)))) (q (q (ReplayFast.packedGroup 6 0x1fc8c18ed917de45dc56c4bef90ce0bec487871105e258bc8c1810b2b264e7c966809f0e5207448738bef247e3fec72d50e78e220bc417d9183259a112491f90e71cb548fe38884c323d604ec8f09357238a03d42ea95b52792481a873c44903a21ca47fdc65f096a48fa7f7c5b90ae6219c0b3870300fe3fbcaf48ad89fdf02dc03f85b9121e16cc2c887111fde172c119862103ce536c7fd955d04253fee1e195b09fdf074403f85b9121e16cc2c8809f0e22439c7f78ffb1db255a45f7912116fe130c726908297df1c442228bef2aba536aab4c1d1089244845bf84c31c9a57c2890c7290cbe12d4a954ffba1ce1644388912116da3fec261963f26920f1c3108bef04261754222959b1fb53fee72d84b51ff544869cf87290b221c44142844916a21984abf9121098658fc9a483cf0c42421c73790690b7e54d2890ce5b096a5a5a873c28d05022a3c1a896392cad15ce2dc8867121e16cc0b38591013e1c448908573272e0becafc8ed902164b348bb807f14762b64ac989df2bda2ec426191eb2ad204ec8f09357238a28c407a85d52792110c87355ed896a197c17d87112bf20734aae94db1462110c91fd23f0a8915ce2dc886702ce1c0c03f85732bd31324932921b0276041ca034d4789864d222b9cad900fe243c3888d47098658fc9a491eb02760f1c2b9804301ce02bc01350e7ab6a28fa6a3c07f121e1c4472d8d472bf23b6408590e72b2702ac970920aa1cf448425a865f0d0621343dc884b104e439cac989df247628caac9d6232b1b0a0c4ec4d479cb612d405b8d46aad3185c1df95e8aabb57e405780b5236545de3888ed92bf24f9408592cd03ba08bcb248135008645daaa6c0f108dd460e8c18b9aa72f4e5cab48a3ca72f0bec9cb539f955248261428a86a40f30641428b70a3571604a04468194321a045105183850a2d420b3c5b902cd328639194fa82e30d4c1a889ec82cf02dc187816707a612bc175809f0e22219c184963f09922b647fd8ca116fe197c30281709ff75a5c394870b0e06351c0e88b7f0892197c0b886831096210c413879b0a8213e4374834306c2336c5cd96431791351e3948d4724123fec42589df1466209c91d51218e561c9c51d50f7913a0a0c441476f85022d52340c283140905c63b7966d0d02212c3b890f7050230645548bfb039203ec2868170a1ef2db45479615171d1dbe1468285150e2dc43b78b64a1cf27a47478a3a8edf14341ab876f03353fee14189e906a2595a0b3c0b702cd3fbe4b5828512013a8650b828314d93a4e0ec915682cf55340b34e8f83965a4a6a3ca0913b228140e586612d25059e18781670c5616442e586210e22219c56c8d47096a4d2472dcb7f17632ec45064d478c5616442e5862104ae08c4175871106124d24b4b8ca101aa112473f86052cd932866a38729241221343dc969b0506277cafe918295b32b646504b7f96fe0a141408c049a8f28244ec95a70c0a285a0b3c167061e0bac2c885b910ce351c7268ad995b20a34b4c4e4d896a12dc726828505022fea726c6070e222dfc9ba83b5077e18842ea825b06862d9414687bb16ea1edc05e84452b192dfe5b3828d16fd351e64e8ca1ad22299264ec4b718f7282c519828314a12ec651a828314b12b666088281170d219e9cf8867182e0a045c64867a242481a0b3c30f0b7208b411882eb0b2208543888867079e0c249ba8d4702ce31ec31091ab0baa096c1a18ad901aa39347508e8f1d26396c313841f04ce2dd256ccad90c4e2ec45328a3b03a6336a56cd0e715b2107c87b4c7b8c0e107463d80d5194232747268e3f1d423a3c2bf8627290a59d45d887cd0d0620cc42195930ef531ee20e8ad90c4e59d4b4d8a5917bb57b43da4ad99ff6439c750804d2cb252120b3c045121e027c38587032d02291c56c964d18f6073405784010816450421d86e9036a06b41a1836109ea04dc5ee80f502ce1db43d987bb2aba305a6a3d1031f6e3a54016857f1fde31d66a3806c90cf16e4116823105d6164410a83092d1e18842ea88672ce2096c63a83432cde03545328a3b1442074cb45568f87be0c241758215077e219cb388c75176259d4341884d0f725a3cb4dca3b2c4627a263acc7501aa29aab4cc28516d55a5e394969703a2151441188470d0602a432f8bb1051a2e5ab4bc7292412212c41385452d2b074caec52098d0602a450ec65f143931d656c8c7524115a4e1a88cda98f731ec890920714795a46508828314715a3e06a966ead1b096c1c7808f0352435ab45c66119b5219eb37862710cd5a2632f8a56ad0f0f0c031566fa196440cb378fb6ab630164ad848679d42035443355cd8e161c44ae656858e3e3052aa0c7190e2e1c4417481c52b3e5502997c50b265d567e38c871701d2567ab41c0972cd55a064e6896f050624422b9c56d0ae61882b3fc72b070559f65538bc7069e3052b3dd05505663ef2b3cc59907955576b268ad92aba3032b36d6512cd959deb298bc906962aa263dcc7b182d59d6394872b1821435e3858251067a59aa433cfc721ae160443356738afe013c8c6c02d231959c671f8ea11d0e59be2bf94089fdf013c0268fee90cf3a847e388671ff52ec632f8661176131eeb268ad92b4e31eab36cc1906ae2aa2b35c5d5049d59a62818c08accf3064554834f17912b6656c8aaaaccb) (q (ReplayFast.packedGroup 6 0x5b268f28190ad8f5b1c146828313dd5b1e571828513e9132e39e84cb0a955b1607f80fd06fa497c0e2814d25c15b0e9f3802724be015c13b56c1963628041468b4a84f3079c13c56bf80e657aab5ec309225d5aee1a68353178532ce6598cd0ad73140422a9112ad6f042c09a55e98c7211a2a7bc51f29ed076628f81d909921522168c7b50f621e743d295e905a1555e2d185ad0d51045e08b937922ce5544aab56b5816e065ab59c70b0dfe18bab58c5ab0b421aa2b57c10b05d15ab60ee84cb2d571cf48ab56a98626194ab53c5830ace17348e485bcad4b0894b4d4599873e1662b3eca77163a0d3c5804adb86922b6a54cca992cf95a8e396872318312a9628484fb15495a865538c150a0a3022b4fcb3d1692141453f4a7d8a1229f2a86c02b2a195a762be9516a32f13ec8cb551f8baa547aaa4c5df2a9156c639495b0aceb1c9cb3a569b8afe5452958c6ad2561564633a9590aaa3167caa853cb82224f2a97ac6b525e94e661b1939889a714ac26945998b3215e2b4cc7290a815a5e8b683a6ad2b102c1315693935e26f422a899cad230efc9bc568fa46e120c23a8f4aad172fe455184ff17ed5a1602b965689db0264276815cab8f571c77a5683807200ec776568184f60a245bc56718b360832a91c72d2a460edaabfd57f1631547e2cd951ea7e702249f9566f88ee12048894a7d89f629f2b36c1e904b5597623a8fc2acb3102c37256578b36083a251c4a309ed594e839847d212159460278868ac0338bc746847d1d3d571e23e8fc2a903520422e55ad839a56b2abfcb09068e2a02aaed1410279553623a8e9ea37b20fc01791bcaa97437488c847522292fbe0f58bee8c8b1914aa64e2b806e38aaaa4c57d23813fb6027804d1fd953a69d6846aa99b197c66d542b828e13fca6653498b0255228e3c65f2cb93fbe32f84969c9b0e7c1ce83de953339341a48355153139365f0834715ad327611e814f06be0cfa5f2c23d06c2096a5d8c09f04b12dfe35181470a0a1372363d5c70d8d2b760738646953b4b7c8e392e8921f243c1a483551539243e56e834717c9059e38192771c9a17fc7268703259e059c388890f16fe0c249668bb10c0a2b640e88867240e01fc64e95ef05f6580264ec589297d2dfe72686050e064b3c340886717622b6448782f103a2198472685cb0e22481caa18c9d095e12d47f78b7f0b324d243104c9da40e0744a95954b08922fea5d8c703259e243c7268bb12ca1243e38192cf121e39342e58711193a0c249f292cd053a57e4a744fef895e12d49ba8b7e993b059c38192cf121e2b647f7868110ce3274726860505e20744903954328553fbe3858fef06be07a49d4542ba40e5574a154c9d8e064b3cabf890f1c9a059c7f78c9d2ca318147505639ac7221329a7c34b23364d3c9c954dd8f325372b1cc7b92c4557be73c80cd1d9954ae394952aab731ec43d295e92b7139362dc8e4cab870db41314e4dabde3932a48c1b3037602748a0539fa40e59441ab939e9c9b1c0c96788672b863934b1c8ffb0e064b3c43395c31c9a2b64b29939f292205141a5957b2855594e140828d2ca62d7454781452af62de2b1cc703259e2b640e892072a965806a48834d0d4a5924a15d42b17f51e8638c87170baa093cb41809303891bf61b8866105e20a5437e87a10f5a540ea8195e983420c9aaa5c1d105020a341a98b5d0d4a59245bc4e4d8e064b3c48781672cc63fbcb2b8e4c9fdf1c2c38b871103aa053c1af93a9031e0cf412180ff01fa4b848a0954b27553936ae181670e2239347f792cd2b9f097419582629fdf1c4438192cf10ce2b64903955d03a21c2c34082f11fde12bc25a8b7f00fe495c8f5934923c2464c31085d50681393638192cf10ce2b64ae192072aba07441758fef095e12d45bf92571c995576140828d05f62a3cb1c95fca40f55741469206ab871c0c9678ad92c022ec47508ffb0e064b3cae788672bd205141a5957b18f52ec638192cf2b9e2b64433834d0d4a5964ae18703259e573cb3687290a52181c38893ed0cbe19845d88681259a47142619166acdb1a941a687290a521c0c967860706121a0433093ed2b87214cae191f8acb31c0c96795cf0d4a0d340e9964918f5580638192cf121e059cb3187190e161c5c38896591d4232740ea814f06be4ea40c7833d048603fc07e914125c20714aa5c059018e4f94b0982a6993b219c56c87292d2a57a428583572c02219c56c954b0a163274acc565982ce595e1b08262abd357a44f4564d80fe08cab24c4b70a0e4dcaae7d5cf14594a0694091f892c312b44b056439d920334737562f853a0db2b16c1e904b158561ab8a3eabe3471466255eda81a09727fdc36b0e161c0c2918ffaa9d30814a7455e9ab1a277aae7d12b144d56d6b1692e88edf48bc2bc46818ede1a02556c34b069a2ab2ad8c72b2d09566e1ab92c2ab27051c98e4bdd8e3e073c17d8bdd27dd55fe87b8874aad30afc7a353c9a8564f245fd555da40e0a045c753c985022de291fc4af23852e7e1788b9e978b1a8c5e251d789fa2a928c1cf11204a0adc7bc517783a61512750cea1147d15ce1b385728edf460c146876ea1cf0d0c7fdc6050dd13fbe394939f2b9e481a5f7d59f004d15ce30291d681af035c1db41678e064b3c0b385910e2216cc2dc890f10ce15cc7f782f105f6) (ReplayFast.packedGroup 6 0x40239dc5170ca105660ac9724886b14a41e4852f0a5a30ac22684350c6a58fa21ac529079214bc953852d1856113421a810d00e2194a21ac52d0a5214bc21a8c2a8d230d9498044a3821a127e0ea8136886b130432943f9a6a61b121e4c4a307925b54251849f07f20f2438186ff089a4a9c9af83ef0dae454421a864d035a06eca11869102711bee39d87350c99128e24f83c9089a1a3c9af86d70ca1127e1e487010a5614b4294849f1a8e317a24fc44d0b0a0f2439b849f0cf20fe4326844c893f0f2424f852b0a5a14a462f873d18c1127e24f83c90e061134295852918de1a3cb6b449f879212f4b6a43f987921c0c380844d0c7618e424f84a30e7a1cdc3a28bd7095e0fe438086fb0a56067c379852d18c630046308ac719a614b42958bad18012f5e1e484a30e8a1cdc39e849f089a18ec38086f90a56067c379852d17b2318c6008c610b5613e45638c67175b0bac17a92cd17592b1e295852d06860d541a48ac7224e2f5a633c6c525c659fa5ecc3c9089a18e4381870107f1128e24f844d0c720f2438187010a5614b42948c5f07f30efc1fc449f889a18e41e487030dfe0fbc21ac4392e3e45421fcd713087d0f2622684a3079218e41fc83bf2e290fe693b84350a5614a41f78c4a8793128c93b84350a522f641fc83c9132e4a9ca6d83ef093d0f26226858509462f641fc9277086a149c294899707910fe61d183a1073e57321e4d4db07925c8435a857907f245440e093310e352f6693b84350a5614a462544a3a4ee14b42948c45086b10d4251851d2436128a21ac44d2a3a10d228dc15b25a211b48ca44a3886a19e422686510a5614a429684a318be113428b852b0a5214b462f86ad07de568431c935c886b128c22686f90a56149c0d1819f0de614b4294927718be26ac4d48c670a362b2407d84350686572463486ad2de6192432586e118fe5684a1183f918fa2f6263fc6ad2de6192432586e122b256840db83f917b3066438d4baf86da0fbc9684435a4ee14b425185290a362b2407d8c670a56317c226852723ce31fc6719423175e496c21a80e502463d2452b8c8f019e32ea5d7c52b0a5214b462f8baf2266357c14a8bd9266b056c8cac6b9067910d6335925b021618eca43815b25a2465421a81c4a5630c4c1c551e786ae0d446348c030c92192cb54838a8a37128c93b85290a5a149c226852b18be26ac4d48c6703aa146c95386550c6e14a42969277094614ac8f38c5ea54f161422652238b0a195228dc1510d5a5bcc32592b1227e146c1fc94230332064c0c8871b0dbe1004b634d418cd2130491144a3a54e128c0dd844d0a5614a499a89b9136e0efc2c28d41095e5c626a0c5290a56113425192a7266a0efc0648b81038206b40da85270986495cb8e937922462ed49fb8d4127ba07d403f8b3ca66b128c0d684bd22ad4cc638484a12e3d4a9e95383ef26614a9e25181bb0e2210dc25584c10e22128c0dd8437095a113431c81b5254e49ea251c4c3089a128c99a97170c720efcb8e57178e220efcad2513987425c5a251d1390e165ca40d983ef094610eab94c71124455b5638187012da90f262b4856d07925c82b93c3bf1a8e1c4421c572582aa009ab91c3f50a2e17cc2085721a9b610e421f83f903765bbc2bc571f836a10cc27b571d894e12940dd8711087d5c6e39b851d0a8d5c66b7792230e2219b421c971787e215e2b8ac43908761c44b89c1bb09594d0e21c843b0e164d0a9aec4ef09e21c2c9ae52d182b64b42b88c51709dd127e21c9151093e0f240da86b509ed5736ae684388d6b1ac435a8578ae1f184c8a8570d8b2619b42bc40038a5e14ac001570b9036143ab84c73d0a8d5c1e01a8db90faa0eaa1f6c52f0a5602242e483ecae0b14bc295852d0a52317c1df8c32ab1f1cdc2a347d3ab1e1f4a952c5c72549000e3e6874b0fb21ef41f38003075536e6297852b2e0934b63a583b8995714b429484770976036c3f788048f7f14bc29585c507c91136b838cab0a5e14a43df87cd0fd6035422647bfae0e32ac3df8db90a5e14b469657078f7e0f6c6dc5705810e0f9ab81c1630a1d036e295852d01b61162696c3cf1a595c0607380268edf0e741d8876ea69f13242d54dcb8e82151a696cdcb0fd3013c1dc47bf9a5a1604297852927ea4d3c3df87e9089a0a2ca0456ff8fd61e029a7c52f0a524d3ab7ec63308bd5bee39c838aadf3139c237846b0cda4dd21f5c5c507d551162c09444adef131403856f58e7a486a94ac1d325295bce324864b29b55bc61bd866b0e3517e62f885f88b5707742a445a18b5616842bc5123a246084ab77c67109555bb6320863d0e355bae336871b0c8212b2b74c69526594d3e9fa96e508954ba614a934ea26b1c7c35292e9226a1b12b73c4512dcb1fac3e056e38c6e18d438d56e18d2a4772b6fc6a30a021b0aa15c73b23114dc639185070d4a4dc429e4d8986aa50aa6c3cd891b0e0712333c6670cca15e2b6ec34323a95b6e33a84bf022d5b6618692bcadaf19a4b6ac3bf244606ec21f51638736458c6ae56d38b4a5b4ab67c72d2d9d5b4e2d786a8ada30efc9d056cf83a211242a256c7813e1c3c6578189030e1ba2038c669095501be23384f6800301c4000806e95db5b1c57689ff05022c6263dd3c918f5173e2e783faad9b1d149e155edabda1062b65c2f10d01))) (q (ReplayFast.packedGroup 6 0x32146f282978afe085c13386270ed100160fb8e031a4200cc0028c8506f20df410b969b0efa1e148a7876519663544a068d3d1ba507de69081f7046e1de46cc8c8504ae085c6618033052e01440268dc307a2327a002c7791b320de41bb815f06da00143028e02800b0ddc3bc8d9906f2057c1b686bd190a31fc690857f0bd2330c1288d5104ce085c00245e99a4215fc3878ded06ee0de43bc8d9902be0db438385df0dca31fc6ff86bd037a07040d781b706f6058c2f48cef106e4dec3c38d6d2d360abc65a8d869bdb0ddc3bc8d9906f2057c1b686e11c0932ce133950e98ff0de41be85c70b8a3544a068dd28ef338143bc8cef056a50fc6b64a97953e2ab454b47799a420de41bd937b056635b214bcc8504a631fc6a841f783ee380c14b877904ae330a3bcc1f71c060a5c1298d511c0a1b7c690803b190a0de41bb836d02be32cca2242979a420a5c6b682b31b310e5631c86548533062ca014297a87e38120fbc37906f638140fb8d311ad907de0fb8d208477138c9fb41f783ee027c1d28caf1bda354401d8e050afa06f41bc81c1035e06dc1bb82b3055e36646c3818706da32d435e92a503c107de6f68d510b8e15f41ca8c85198600d4042823b02be33440fb875e847737b46a88cc31a420acc6cc8085006a171c2be8395190a37d40fbd14f0476543c0f18299052e1de40fb87489beb0de41bb88311a161af41b64ded9bda36641598d209bdb0df41bc940d1c0a177c1d282511bda37d437084189bdb38141be8379281a09446f68cef037a07040d781b703225b841588d869beb0de41bb836c9bdb374c702870f036e33e427a8dff27ee37d42688479290137662b7846e9b8f14d4983432786ce4c02192c09f27810b3e14a8823103e1e743d28327064a068411a82cf03e609ca6dac7411b6717fc3174da58a161a941a786c486470514191469183ae1a426d1c0e10202047493a4d91807e5c026c6cc85043e320a6c5c1af037a04da3fbc7f7104135ee394962a9ae71d0c1c54d63888a4b7a6afc3672df535662ae85690ca935561a6879a9a971c2c38b87032a0a4692658d6531e4116c62d385b10af132066408cb09a8b104c2e7841a9a87062c1314d33a08a0adc79c4d278c4e45e2687c4751db933d62b3855f0b79338e2b585630b79334e2b685650b7909e60f48278997b459c89d4cbba6f25544ac84c9386fa1d0430a871a98c30bec1a982c0987319ac1724c35a622063a3c8c4c903f701fc09d400b801607ea11bcc8518c2324c10f804d1a66358c3c88db5186a352c2e38c391a1e15fc01681e10efa453c3c48237052a07e2630cce3186a30e41bc837d197608c46308ae09977343c6998d63055e35ea630cc351a66358c61c837b06fa0a5456f4c359a1e30d465e8cbb019a324c6718cd30f2236d4642969b0efa1e249dc8c60997732ec671cc85042e343a669c791190a1c64383837b06ee334c13d827f03ea18bc5cd4cd386fa0de4a068da50f2236d461a8cbd0b8a32ec1428cc71a1d029e0188161014d331e2bf94312d3532ee61a8cbd06fa0de4a068da50f2236d4687969b0066549c3c24c359a1e0944a0b8d908f231e44a0b8d0e8f2332146c882531a9630e43c88c93009a087c12b8cbd1a8a30d468747919b22094c6428257197a343ca1780330f220144630c3d51b451e466a58c851872085c3c84c39990a099c6a54c2d807e54240bb916a9487528c20847619a4e31846d983cf1b8e31846d987611bda10046ec8cbb0a6214d429b841f187230ac6168449148530e63b08c611b6610046ec8ded083e32ec2988537198e30e41eb8e010962308a663cded198e189c7054cc798c236cc2068760997731846d98761081a329e38b87050c5d31866308ca7191f1604112940898c337b42c0803b0ec231846ec947b080e355470583ab0f8220cc313917498c337b41ea8dc70b0200ec20f83ab28121ef410a874b290a350c02b85970446362c0948d5918c233d23b0ccc700661d846538ded197636cc2c08c8f075a1f1c3b380d1014650440438d5528f6376265dc76107b6329a647ce0f242237e423a83dd1c0131f699c883e8ec3331c0198225019a323c6ec8087014631f43b04c8fa8f63554ac385810afe36cc1ff8e0a98ff099c61a4c7d8a6a14dc026804f291531be2da865098c30adc6b94c378e464f1261ac0850f2130a60aa80f28f2330a42a985510f2208e2614c1e118021df42ab914f047130066c681e08f370bc414a86610d4a1c7cab8879b0f4a540a5ecc295274e03ec5b9d4dd0f51203628581cd26e51ffe28088548de3140c9a2461d8a064e4c96388548a8f1bc4377845509361374226c80d0ffd10d61be861d0e350f261e484c908690f2621a91c307921be4297852b0346067c379852d089a30a45f5854709f22dcc61b81dd2d5630d460f851f15620d54ae48c6717af03d4175810d244d2dce28e84348a8f16ac21a444d886a151c22696ad0ca1151e39b85150a8d10d61e4844d0a5e14b42948c2b086a0f4c0868b73095218d4334932c96e714b4294852f079230ac22692a7086a0f141e78983130214ac61986390af22dccb91864c96e714b4294852f079230ac22692a7086a0f141e983d50a5630cc4c189810d6a149c34a85bb235e58dc5908bed035e458430c827b16e52eb631c91ea958f011c080473d807e) (q (ReplayFast.packedGroup 6 0x3dc1ce84108d8f0e741d083e38c0a10421c9c3a3074213bc4b28147039225b4220895b088e1cb427f83b710421db4b9d809f072653248738972872725b439684ff039211044ad8447028e0edc410876d06ae4f0212fc3a30742446c38580f709de259430a896d110e11044ad84470c0e1c4405e839d016e32747fd8419127225cc2ef83710d4e0524390839312d2074412f4393ac4e446a12fc52f073e0e8c9e384fd19424a0c40f834310161dec89884dd0922258207bd11b0c2a25b4443870b0e2211044ad80bd0a5e0e7c1d184f90d8e25a40e891d1103e20ac40580f71172146464e896512be24e41b8814910aa5d643bb40f78882256c88d861512da221c22380bd09f25d34363896923a2207c3f092af10421db40e886070e5a53ec43583931b4a25cc28b860512ca257c1f1814704be027c06b8169009e00ac07b87490eaa01b212fd3932bf60d0c12f4da5910e13e488d861512da1b1c4b491d1104220e43b6872d03a20e741d0935b06ae36944b293890bbe10529adc40f2ead1b1e4b6844112b6111c28f851d11724d6c1ce83a10d8e1052a91c10d094d446e88d839d0742548c88d85ff2ec15d8e04f8414aec35d841ce83a1016e1052bb0c4f90882256c443911b263625a422281d11172462498c871d12e60edc410876d2ead5d7e1ce83a12a4717fc208511b910e548c88d575d81f65722ba7c34f028a1a94390850d07f1548e4b6844112b6111c1ce83a12a46104420a851f0a3a22e49adc95f0aea00942b194070caa4d6aa91d74f12da177c30289730e421b1c04f840f016e095412b88b904ea06d40d6936d0a9a25949778505258a24e2363c96d0c0a25cc39085df2e9e0e741d0841309f2144c28f89651172257c0a386a306ae03ec363511b92da221c220895b088e25a40e8872d2a4622e488d897325be20843b688392eae177c1ab8da525062592badd1ab1f715d5e285839d07420e8cbab8414a23725b4396844112b6111c1ce83a10c0a104420a84f90a2e027c4b2895f028e446abacc10312c15d5e04f8cb512724b444b2835729a136961d083a325a2369449c55238882548c4ad425f84be08f449c552392da02dc0e88609088e0e741d084150826177c27c9522aeab0e7c1d19753821a130c25353e1869e4f82ba8ce4d099a338aba7c1c903b222e2ba6c96d0516221ab88c3a107461ab4b88574b8a325d12220c61f073e0e840648440ae9302dc20c57478c2610e2ba2c15126d95d0e45f9741816e5ceab9bc39f074202ec05e9736ae7f1c0c2a646ed81921bb2893d12724d15cf62ef8410ae770e741d08412ae7324946628990ae6f25dc3768906ae6b07644cc5733a8ea47140769158ae6305140e68729096a537c411881f1042211c3d2876d233605ac15893b0a74b1a8c948871f27494c961869324ae5f44ec9b5572d83aa4eaab95cbf9050e293ab94c1db0e865c9618291a6abbb0754aee572386925922b90d0891f7a0ae4859542b8bfe50aab8fc62715395c767d19073057a3ce2b72c28d162d5a7e6b68ef5056a3dda53eca7d2d3d113eb72844eae330a1c5325717a81a1062b89c35f24d55aa6b548b44ae030c1492256d9a2d60642539ca75150a355453956d7839a13fc92756c781320fea199c5d90666093ab55c8f311ae0a0c46f56a993fa0a145755435873e0f14a1a9330ad03172c2e6871aaccf569c4eb563791be21c414088d6abb7591caed562b8b120e52af8c2b92171573630185f50af154eea9d8fb6ab7b29b41438c18ab6f1c048d355b5851228caac3ca65050e3042ac2c6ff0c8d55c6271852497c71c8c28595b495b713fc8d04a9bacce2b6c54d835517c52b6e1a38adaaa4f08fc12e551d964611145a2550393d20a0454740f181e2459a3eed1750fba0792a6ec51722b1522e370841aa90b090412d4fbf9f3a3efc23e8ef0a90312c4ae2446f8c7211ba325c6490c9615e28fbc36523ed50fe1ac9476a85f112493f5411a8225b02a0bc1d52d8a04e2a08d41105160a2451e541194d60a1c60b540394a2500c5965409a1723cc424190a2a8070a1c5fd53c585160a3458853bf86fa030404c81c4979b0d5c5e6535d95de0a145005353896e12c459c478b8e721e2a9a2cf530906446299ccd0f1dbd4bc61b392f0a66319a42545307ad022d9413f8bfaa58f4b1c13e827b14654b1e5b2828714154ac601a80d1282137b62b78dec9093212496392b0a5c725ac1458882a58f09f413d8a3aa563284c1438b6c88cb0e7c1e28111095211942bc52a793ea0bd44f852a584c6023c12d52758bfa096a042c0d1006a0214051875f0ece453c3e382390aa60eaa8f3d1c522dd46560868669098a12a2707c1cd09fe0eda705c5971c0138168c385bc9c070744ade4e018216556a6ffc6752b6d34ce6998fa29bf3076cb5b4df5848a1adc1a04ded848245726f2c34d052a4df49df9368844301341104cbd997a4982110c22100d9374e10891ff00b209d2005c2670015370e2c686549b3318e4271846e9adb35b415b82bf207935b679882b31e1d354626681fa9a7b0774085830927f5348633596d899df12cc3414cc3861e4f5a65ac145069e05b264fc5052b0931fe39f92b08ef357c48b747698abe15bc32a45e98462420a0fbc1f714060a3458e41f785120a2c51f400583ee380c69087791b32001466182511aa2) (ReplayFast.packedGroup 6 0x16e413e88e0915717ec1ce83a10821229e257968e90f7221c07b8903050a25b23cfc39f07425d1a3a6c10d114d1d260a2834f0d4a5d722b9c50b039a1c8c2589291263e150228ac8b511aa35544584393860a261c1958388860f1d244ad88d4859f145449c40f781ee0c1c3a6879f10f622ac1c984f907420e8c2b9851f25d60d948fb836927860bac37f87030e7e35c41678cc311f10b3e1678d5519862372167c9cf1392254c9ac91d1069a0b3a45dc35b224d15ce10a8573278522ae1c9887b119e2f8c187839310f6233c22088bb088e13e44558d5f11a922ae1c888cb0746076c8d393b707121c04468834305e2574425784b523d6230a43dc2c710f61a449f188aa90f71a4400e856b042a08448ad95d30726110445d88cb088a574c46581ad26020d0ca2482eb037613e4a2788d110f6574497888d490f70e7c1d184af096a129c461479f8e9a03dc183839309f21e7c43d91f706ca24ba498c2db042124be0eb92eb071e1cfcb66869117b224c4182892e97b30c144954931a3a2208441c8305126a246c49886a5069a47e243dc575004a22c497582a9130d1e7e39c83691162076cb92474d81ee0c1c43d92eb072611043a680bd131a24f4a27879f1aaa26223a6d2eb072613e43a6879f839215d4012944f05521e7c4c38931126a246c38f86a5069e5d74492498783b60c1408595b705c91e7e01283a1074605040a381451292246c27b8305021645a23a6c4410f3e4bac1d083a30e9a05040a381451292255c27b944f0d3e254c1ab871f0cc247e4178885912cb211c33e479f873e0e8c294852d0a5e260c4bd84bf2a451d3697581c908822f64415884d289e1d3408181050f3e25cca278965069e1e6c4e48d6313111e7e1cf83a312ae254c4a282f10cc254f425784a68e9b0dcc3a681a70ed61e7c3d5898712ae0d5c8ed8940930f261c4ea82f12a7d2f661b992eb03921ddc0828bd912e532d6388827297b3513cbaa89451aaa26c24b9d75513692596a278105020647541a188a7128a1e6c4d848a7873e0e8c25f84a6913f111493f487ba5e203da3a2c92b198a26aa1c9c393113647541a1839105d61d149e192eb06ce21bc43f88a7111e2f64182887a87270e4c650889e87270e4ca2788a28a870d7463f43938e5a13e41c9886f039a11044458443076e209c304852f073e0e8c975887f06e2150c41786610cbe20ee43d8cc51125150e1d083a30d3e1a9435388a7112e1ce41b3960509ed0e4e220888b0a5e13e41d083a3072621ec1b9854311461ca4330883b113e18242218873103e1dec34f8d71112e1a8c29188a690e71ca429e84b52eaa224a41dc74306d244dc934883b114d150e39f93c28727075c1c991a911450e4e1cf83a3198a224c32f84b50e52150c439844111160bf4b94889f0886512c29e430781ee0c1c1c9972910f62594a2788a30cc20e4cae9889b0e521104445852f0aea00941cf83a106d224e4437889709fe25a41a1952d06ba21fc14a9467208e109c82549698e86499a4b2c3930e86499c453944f11460e4cae9889b0e8615d4012856307420e8c1a1883b25a244dc44b874910de0a9c32781cd258621ae7e582b720b120ee1a1887b0f3621fa1c9d44f0882222c44f86090a5e0e741d088a30e4e338c2a1887b10d60e4c1b986610ef6535440f883b1136110c03f86290bbe5d541878cc3259e04ec20c889323c21ce40c384b526da229c3a4853c8727259425788a30e4e14bc43d83730c121984435877b103e110c1c9853c90d715d401283a107461a7c27788970d4e1a8c43f88a7054e21aa1c9c88f0726259696d889a8727142427d886f2e8a225a183c0f707260c1a4b0c96113921cb44e749618e4e1ca44e348b99aaa24aa2b9c73f19c50e4e1b28cc3016e4f0c38181d706ca0e2400e856b03e209dc1828210860f03dc220973b013e4bac4b4839325b625cc4b088b9060e32844b243078aea00742b1856b0e7218142b98d5f06ce0e3c38586eb035a09dc10883070ca5256e4ad89ca92cb23e414589d291731d2465088b892c32584128896499431d0c8ec48b9839222e465a88dd0516254245cc76d10424b7c478828b138d0e4e96e92eb013e11044b98393194222e4978895691734b7c410876d11720d0c66148b9a782534445c4ca1888225cc2a181c9028a49fc1a58ca109fe534494d876b0eda1e94410937d076e24bc39485b7126132861d083a325e2270c96786ff09dd0e4e2a181c925d6027c4a6892b25e2272c1c98cb50ed61e944c3c295274d25ce1ce83a1082217fc4b989c7088e260a4b9c4450892261a4b4c96925d6150c45888b512e64bc46aa88d492d30e741d088ab12d210425f1c28b115525cea2788d092d317fc14588ce92cb0e841d1936d09de06d4385827492c30e841d1936d09de06a437f838e92bf0d3c5f1495b89fe270a49cc3a107464b5a45cc94902824db2435c73906ba58147794393a5d60e4a3a4c7490a0a142c4dc4749919613f446343938a860e4c46588b5116213f46aa88c711a24db40d493b68727141428589b9129a24ac9b68d5503524edc4e4425f84be1434285899884bf22fc28388ca81ef0e741d080f70826221c88d87030e16185407b825f11720e4c4b481c907460e84277896512da027c36389730e4214143a485df2e7e095c12a92c503520cfc49c47498742))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc0c683e92e12132c44f8ce31395227e26584af031a0fa4b848999113e232c0128015127226e4281895a99c712bc0c683e92e12132c4cc889f004a005412f895a87d3338c1f484b3099606342578999111e574ca6a899d051a21ea671c3e9113e009400a899f0202338a265c3e9096212d44cf83e9096216ec47285b5111e0a2c4ce43e99322227c461818d095e15d42b183a107460fa44d594d503ba152c43d84cb0e3a1bfc39b81cb09de26d432689a706aa1434b3795ca92b704040c6839d07463aa479b88e988ee434a44fc4af113e06349e7895b0b7626acba289a7132213ec742892711d20bbc778831310f616d414489ae9de306341ce83a3211a11d48374e858b7623a469085b524ba26bc14480f692b712bc0c693cf2e8a057c4ad9743031a12bc1ce83a3096226e422a85bb11e23a141868d2124ba03dc17c906b21193a16478818d003a15ac1d1892b04220bbc742908d1f823fdc094821b1d393a16257839d074611fc90a906b1fd204a410d8e8492b712bc0c693cf2e8a0e741d1895b09623aa44dc84551e6a1204869495b831a057cba1489f92b6227a671d2af031a15d42b1839d074612cc45389c9243e19324add2af031a5d142ba85630746194cb9a84b3139226fc90f96b913a9227e77881d9135514862398f34831b1484257889f031a271c4ad89b1873a0e7c893495b8b7623c4a27895a831b227c810818d0962267444f84af073a0e7c1ef807f19c640840c684b1289e412c43d495b851221ea44fc5b50a4240840c690e720424abc0c64521aba65ab4810818d12b6027c27c84af0a4245a428991c30a3a26fc43d89d5133e051c0e5929106aa4d32290d021031a12bc25991c310f6412c4ce42cf91964bdc4a6418d859e21ec0c68367059e21ec2908fbe831b14844d582cf10f626c44da85211356063446182cf01ee242443d8893050a0d644d7879f128a227c4bd4521859e48fc43d418d8a42256c0c682cf10f63efe4d589b198fe3bc2290c95b031a3efc167c2cf13564a0c77842cfad5a256c04f84f9095e26c439582fb24d2148416788c32b26269a934c9b112b6027c27c89b5274e49a446153a786a60bec39583a10746072c98e8c670282051c34f84f7134d4b16839847521214b0e0d98138a55f12c425a899e9de3264425b89b09aa30c546a8495ba55e256c96184b1096a3bc2961c95b25864abc2da90e7a1ce27224adc95b25894e261b7837501ee242a99cc0b92e6d4b1696192af138e12c44ce495ba5864b1499c895aa6b726e4968894ca6b3098c12e8359049d4ce696192c501ee0a3444d531f8c12182c980c9830882242a962d2af096a4b14146828501ee21eca278912a58b12c444752af895e3d6c95789ab258712bcae9839d0ad60e7c1d084152d5a0f7c03f9252a1530a3414290a8a55f26441f4c4b713620fa4941c5b50b7626bc14488e8a4d326444d884b70a3e26aa8f1c523119546a61a9887aa2d3147c4685137873a0e7cae9912787be01fc671511b860a2e72873c4b3133142a607b8908a13f1104483504b851a223a823c4770906427a810c4af1eb53efe8ea887a9f5f251496889a69f4f1a8c39286c49eb70e7c1d195229de316d44cf4e4d839a30da68ec03b0b0234726b1d3391da5347668e948897c7088c10e8f5a97bb19ac1714adb81ee241a470c41f2a2e1f546ae4793829e0ce222fc52d0a56117a3afc3430ebd1d4e15f8f4e87d3513c43d438987d20e243c9836b0aea158c32a81d91c9a0e7c1d187530252047c47084a7134626644c8836506be223c43d894103a22f749f5899f061a24923c9c3e9071215d40128563002a04043c9865511c222fc4d187531c9a04bc03f82eb15b6267c67195fd0a9e266256dc2eb06265ab443d95a713311e4e1f483892e2200540128101068639343c988e10ea6265445f82eb025e0d9c959887b15b626623c9c3e9073a0e8436f86e108211d4e2ba8025073a0e8484b82af20ae43e486c82a927ea0c6419587bd17c640821f4c389073a0fa485093f50f8220cc85c83a121520e7485085750ac6195435e914d0c0a42da1f4c3e907120afc15c8575004a158c39f8f0d1e363d3c329830d054d1cfe012801502010fa61c4974105720afc72685750ac6148c32a8f4f0252425a1d4c0b708250e261d483891f1e0e7c7d383a11f5e0e747ce873f1d720fa43a98f850ebf0e049eb887a87d31d7c3b387c90f8e0eac2a9808707d11d4e1d08faf010e393405381291de11cfe3a98f6907520e247c783a11f5e0e747ce85750ac609547e385c522e21af47e4864f0d2a1cfc7c243899f1e0e747ce8e4d00723bc409481231f0a0e246b143a98ea63da41ce8f9d075200d41288eb887531d4c7b4825107423ebc75c8087073a3e743c983a90f8e1d9ca9d80a28f2700941ce8015074648547df810103163f123a9c3a11f5e02242e487530f2608e41328e4d04ce411c7ad475387423ebc2e48089073e3e9c3a983e987d2107c7db5047845e49726d2c57d0b8a179441888350f921f1400383aa9ae300b42bf943103c11cfe1a1838110f60e2e39f838a9ac70e0443d4be3a29e478a5ecd54f042e58624b6c5e522da20fa4adc89b050a242a497c28d01ed240e38486ff0d3923861ce83a321b223767a7847d2221233e49a8cc51369221e291841090f721ec44380f71206) (q (ReplayFast.packedGroup 6 0x14fc00e88bf0aea158c081864d063200941ce801507460404154834d0a2a48a44c3836c8043132c00e8103063214fc2ba80250042232c45f856b10f60aa44c385148043132c0ce9745004226644dc850107d100860ce9745099614fc010899509fa0ca46aa892480435d1429f84cb0aea158c081864d063200940108571073a0e841d185070ad648d419480f70556093c82c9023063642ec0c38412833b13e428c9755033915ae35281d32e450fa6265853f065222e20cec329099614fc0c6819d07d226ac3a289b91256151e256844d0ffd0fa6265853f065206742a38d55124d067649c853f09961c7c3528371031a0b3c4cc899513222494305814912ee06743db882f0c1a241c07b834907d10ca629f84cb0e3e1a941b8818d073e0e8c66289390ad60b3c4cc8995132205243058977033a1eac3db882f0c1a241c07b83490f760bfc19482eb11ca08d499e419d904e200c3d785410a7a4aa40ce841f0939182e0c684410f3e241c447899d2d9e182c931456b873e0e8c66289390a7e132c38f86a50aea158c081864d06e20e842b589ab0e8a26e43ff84550f5e43d4872882f084e4c7c4c1879f138d15ae1cf83a3198a151c26586a50a7e0d34b2481d11125151e265853f069a465c352964903a2225a1d4c39d0742147c1d444cb8206007446a974b0206007446a84cb03b2272a265c103138614fc4d1919712e50fa617a87ba803b040c29f818d003a268c26583e913961ca40e6881287d314fc081801d1346132c0a2856b07d21c9c39589d310f65d7c28989c30e7e06342a381052e5224d22b5c3a107461a7c35395e513850fa629f8371020600744d184cb113e0e7c1d083a30ad62634220879f29b2245c4e997151272270c30583e9136915ae29f8103003a268c265889f0ad6274cbaf851313861d3498d89168e9b14bc1b8860d105e1ebc42a873f8e9a26d22b5c623099226c2265c3a1074613e428185091386132c4e5401d82be0e841d1801d09f2097c282850d132a132e9b684ef03521bfc2a6401d869e14fc38f86a5063206342ba8025003a0b3c15486c50f36216449288470cfe0bec4c3887a803b15d42b181030c9a1a9429f871f069e44d43628859108e0634406815f063200741ce856b0746132c914836d06fe03dc39f89a70722084cb2d890a8e7f063417586848997057c39f4103ae22040a1f4c85f10a90f8e1ce83a10c0a5d22167c53f073e0e8c265410382060e741d0851d07c5040e08182cf10e6225c2dc828711d90b3e081853f07d21d142fd86a70a561cd418c8371073a0e84208841509f2148c04f88730e560b3c3b592b90ef521ce7fb887a87d317ec18c853f031a00842b8839d07421ca41f48873117e3d6c27f88210eda105404f929925ee0d0c07b824f04b521ce2fd839d0742221a1f4c5fb073a0e84443853f232e0fa4baa88c287d313ec29f818d039a1b0c7ad41038a7e040c4ce89c7137a465cbaa89ae820725840818995137206341f488c7039a1424409d23b0d8720843b695fa87d30fa41468896820725841b8853f073e0e8c29586a702061d144cc931f105e1ebc409892b198a26ac22a86f10d85204e2958961263e14fc3a2882f100626640c68777895a1b1ebaa89aa8d87478c36344ad88aa56ca081c961020612b2265c65f0cc25ce2256c6a70a560dc429f839f07420e8c447919709f6224c41d8661095a1dec40f887308865c5444544ad8c12182c445844110ed040e0a486a70a560dc429f818d03a21124b67881f0206197ca6784ac8207040c29f44ad8ef61824305909f12ed040e29590a9031a5b3c415881f03a20e7c1d186c310261dec32c84ad02061ddc05d80bd0995204e304860b0997242422084ca8d870634b67881f0cc21dec304860b125e0e7c1d083a32e2a241229fc53f139e1b0c489828511451b0e29f89cf204203da29fc95b1392267c1d083a30a7e4b44b88895313aa1a9439186c30a3223440e6834f028a5d72361c95b139214fcb8889d50e460e8c1d092d112a606341ce974511a207341a7973d265d14fe3cf898912b627244cf818d073a0e844df84fb0a7e204c4ea87230d4610442ef86c310b6209cb0e88a28d87256c4e487230d85204e455853f937e15d42b190d30a46194c468814712b627240e6899f09f61e7c4c4818d0e7e03ec873876b0eda202c410923b0a7e1bbc409841f2095439e2fd839d07425d8c0b450d392b626fc2ba85630c9a275429283a312b627243cf89891146111487f879f1312256c4e494cb104220e422286a30e46267c27d839d0742434c0c484150bbe1b0a869c79f1312267c1ce839f07423d1c23e9200a0970e7c79d495baba6412c8b488a30392273c146887b2dba412c8b48513137e051c28e89d50d46256cbae899ea097273c96d887b20430a344514ff783b60c9a7f4c16708713f061a584ff2e613efe0e982fb22413d6e39494de913f0e7c1d1865f113d3cd61ad87929de30c144d34e8586a60bec3dd49a78aea00944d34ce387420e8c3bd93ed0d464d6a4d3c98725124f5a3a2c39f0746197c330874492b71c8438f89ce927314b429589a6924302f405d930092130e7c1d18921198a25ea41dc39f074620ea47ed2d112ad233e394818d073e0e8c33f94c7113f198446744cb873e0e8c47e8cc5121106362578f5b03190fa61b4887a831b) (ReplayFast.packedGroup 6 0x121423e908c87d348dc45388dc87c7005435986b70b410e8e2e39534874311fc23990d4873f140c286850918e10e760e681cb039228e21c4c1eb03d21ae41a0437583960724441431b90922bb2183c0150376030c063813d1b2204e2167c35306a22b1212fd403278a56d44fc418d8bfe096a00ac015031a13341c4419d8cc612b207bc5092bf501a63e493f2804b131c9e8401d8e46150200ac01500d2148c1f1401580d25c440ce8015003a265445f84ff1331007600e84fb0a12231a00ec8cb0a0626e200ac0692e22067429f818d01ee097c16793890e8a226c46589b912421b1c0a381c90a56005449584ad020a1dd200ac19d113600744a68069065221ec00a8309050e23c200ac069003a06744a6832910f614fc2ba80250ac60e7400a83a30ca6040417d8cb0859f0634394886124760744437425f833a14fc0c68995117e3d6c4cc40f780d25c440ce853f031a03dc183831b059e097c4ca888f117e266499c8d7b124a0ca4acc887a8653076c1828328859f0c6c07b830700d25c4422a88c70a7e067403497111372208c423818d298e0bacacc82cf10f50ca639c835d07190c6e00e975506ea2644baa88931186051c07d819d0d8e0744410876d00d20e741d08169013e181420a430780d25c4400e894112921154baa8944859f0d74b7d40f781ee208cbaa88c3059e264207bc81f1016208c42380692e22067429f818d0cbe03dc4cc88cb13721bc4377867a859f1fe40c695d481ef0634411853f0cbe1ca4aff406980d20ca40ce89ca80d3067407b82cf0a7e1c7c19483070a5e01a42ba85630c9a00741cf83a1074625349c4874525a226e4b6f90e310a6338c21390f081ef0e841ce80f709f25cf207bc31b033a03da1bac3a107463eba07bc53f0e3e0ca4183852f003a06341d083a3129a4e243a292d113721a8c362885910a6211c671953d0c1a242c17d80f686370ca435f831b06ea0fa449591a906520e8c1d0801d129a4b444dc853f0e8a4e2438f83070a5e0b3c0c6837f01ee242c306882f10061dda1f4c4c906350dd6264839f07463314167832900d215d42b1864d003a0e844a689ab25a226e422a90fe8653063429f8069059e0ca4283810310561ee44118847003a15d401283a107463a1443d8375054e0ea448d92d112524f6c45d88b087531984178953c86eb063429f8069059e0ca4283810310561ee47428ef110f50ca629c82cf00d215d42b1864d003a14fc0c6839f07420e8c4ab92d1138613ec0818823108e233c17882fb05fa24d443d88f9198a330c4da835b08aa1494889431b831a0e2218cc455093606849434307833a0b3c03485750ac6193400e853f031a0e741d083a3219e43fc882847908fa44247a383070e3e0c6449e898325a2040c4bf85251042062441c84150bbe5b7a18cc39f07d10c1e1cf83a10746255c4c692d12e2a270c22a89b4859f007429f83a107460b3c4a089a325a21c7c4ca852b0d46097c18389770c1606744cc4307833a097c4d183a3074200744a092d1132a1a8c295853f0e3e0b3c034818d133213f4081881f10561ee43bd860d120e3a1407b425f86de0dd456d4069803a14fc1d083a3079201a4167894113464b4438f89950d4606744cc830704be25da183c4410c160dd4483425f888a223a034c069033b132489b4069833a01a400e853f07420e8c29292d1116a2534baa89450cbe21920cec069063215d42b1864d0752097c1d1819d2225097e00e83a107460c1c12f88fc833b0c640ce85750ac61934194841f003a0e841d18479084224f4968831a88430e7c1ce83a3246a063488b83e982560e84220879f0872059cba843a98aea158c326818d07d211e41d443e9831a0e8c26491108753132488b4329873e0e8c872847921d501a6034974086370fa422a897e80d30c640ce85750ac6193418d8329007203d41d1818d2222057c1ce80691d3e04cc65882bd1f8501a61cf83a321ca013c0348edd081e44542be80d510d101a604380cf00d10ca618c839f0aea158c32683a3063643940c6911102be06747a581891dba021c01a812b1d3e033c02780688637146428f8319033a15d42b1864d0a7e11f418d83a908aa0ca218dc51f073a0e7c1d0841f1b923cec0c484150bbe0c6c4dc8445112d0c6e21084d708aa25cc1e4871f2dbe214c3bd86610e8a111441d431986320c6c28c85750ac619341ce83a321aa0c6418d83a1073e48041d484550a3e0ca6194879f07d10ca619483e9aeaa25ea194c39f07420e8cb8a8893065226aa1d4c39f07420e8c4bf851f0f3e5c544dc889706531124b49431bae820c660ce85750ac6193418c831b06520e741d190db21aa1344463850d2c510ca62ba85630c9a00741ce89571292140486d431b8aea158c326801d073a0e7c1d083a325a24d0c900893c863315d42b1864d003a0e741cf83a10746480418c852525a224f44a6879f10fe11244a843198aea158c326818d073a132486c419d8aea158c326839d074243242ba85630c9a0e8418c83a321ea11e40ce847d1e7e062c855818d21f204b43af907e86330c642ba85630c9a06341d083a321ea43e423c819d0992149218cc5750ac6193400e853f07420e8c9688957116a143487d8513129a0734baa89450557197c8c7419d874243ea081c7290a79008635783612461007601083a90996))) (q (ReplayFast.packedGroup 6 0x10b4140828512d510b687b8278868f0a0413c418d8ae206320fac967110611144ac418d831a07d421685bb068d10b62bb85650a821a3c4698351085a0c54327442d84f2079c0f4842c8a830d4c18a8540831b07d40c685bb0a810c2e0f581e706162f722a0c2790aee15940f381e90c9e10b67f2826720210c961e48d94831b0634192818d12e218341ab88b6864b1a3ca8841f583ea0634192868f116d0c960c6827904ca09ecb1b41f583ea06342168541064a05142a68936864b06340fa815f2a2210b42a0832510b6153449b89670d4a1c8c28586c48a9b09e40f48725039609ecb16825b11b623bc04f85df27750c963b8818d03ea057ca88842d0a8207a4192896717624f02192c77104f209ecb16832511dd1506216818d03ea057ca8895d30a9a182c2a0827903ce07a47f18267201d1506286854112b9182e13c82652d5515360f4966d081e09622a0c27b04f107d60fa842d91ee09e40c6827b12e107d60f581e90672053c0c681f5085a0d4c45b4495806a3342216c35703eb063413c842d0a8207d424a442d885a09e448e827b11b115060f3842d031a12541778fd728863f9224ac1eb03d20ce40a7838911be23ac45487250396182a216c1eb03ce07a419d83390e12568a0c6c18d061e0c9c1a3c57703d61594b06432786220e2a0c6c18d18fe334a190c1eb03ce5c020c6c1e903190c7e08696f6863b1c0c0d691a6859b49fc45242cb816e598a13cc327059a09e43a2831d088a1dd444e4279859a1d34193827903d6079c0f493e723a609c443887110c0e1c0c385889d017206d49c68341259e1cb444181d310fa21e4294831f05960c8445282ed252a141c446432186d621b417692950a122232165c37303d6079c0f49035201a0b2c7f0431f86861a3c1a34279864e079c0f4831f06420d0c13c93e704e21c0c0d6838f126e096c1a6860512e10c8618f82cd0e9a0c9c0f581e703d24f9c13887030e1606d40d683410642236c46f838f27860d9c454927f11ed0c86193831f27ce1c449c6870306424b3c48e4321864e4f9c0f381e923a60c7c166849512d607ac3858271036a0d0449b872d0e9a10b42698295206a3f4c80282eb06e602e430381d10a520c544b786fd0f360c844b8939106d61e3445b94fb0a122572269c1e72c991256ab693e6885b4f9c381854d12b24b3c471431f859a1d34193831f051a07a418e877511e610b41a183490a822742216c0bd03a2079c0f493e704e21c44303870b036a06ec9c6892d085a0bacb26442d8e620dbc3dd929525fe1edc27c84af0fce10bc21683b507c212ac27a89ad1376198c08284d2863f0c9c14681eb03ce07a49f391d304e21c2cb18894e863b15340f381e923a62612166c495064e1d344778775138a4f9c44c8703051a4b3c4b342cb863a0c7c16582cd24991dd60f381e923a51d3619381e703d2474c3a6475f896e56a23a6c21519a6513c3a6889d050e25aa3a6c28925c51d1624a83270a9a1d14365c6cb11311d1624a83270a9a1cfe224844713011bc67b98f8105623bb21a3c88310fa0d1c43646cb88862222312c625136e232428189968c4b189446284fb1179189627f8509132509e60f581e906720cec0da870b04f11536064861f04f1125619393e70e0649b419393e703ce07a413881ad0e0612542a64547889a215224ac32727ce079c9b581e923a609c405c81ad0e224e340f581b50e160d04381860709f2455c25792b30a2612f437887450d96027c207825b068612544c789b3128623043a689ac892b0c9c9f381e703d2474c1388711271a07ac0da870b0682181c24a89470e7e22ca24ac52f064e4f9c0f381e923a609c405c8711271a181c1b8854711a6274449989c10392051424a8663020a1a9c312924c8a8f0dc4297832727ce1c449c681e903ce09c405c860723a61a942a38993133622f449181490e4207249b14547864e4f9c388938d03ce07a48e98547118a26ec3a6c1c92e9d151e42a854702922054457877327bd1d16452887910fa2254446854711211bc64c5891f12ea25e449d854712f91b2e36586f1115e22cc46288bd0a8e234a378c6f1128e1cfe48c893f129e25541b986630e4257d2378c1e92cc6177c12c8343092a24b44dd89d10a8e266a24ac1c9092a268430e89c0892b05141b881c90a5e1a9439093e110b6214c3f381a70ef61254a6b45478cc6151a365c98f1366250c46089ad134a1a8c1a78721028a0724bae46c9879e1042363c1511a89182e0f4825b04b2177c04f8c9e864f0c9c48088750c160a1c46b460b8b72182a35fc1eb03d20d847cd460b864e2404305890c8d1f02dcb164689a3e20792326c5051f4d18360f581e906be1e4a305c28d10e915d61b381e924e915c60f485418c0a096a193c1eb03ce0c9cb8088fa864f513c2b8854111fe07ac4888327052a3554178902506ce2452193c91103b6150447f830f1aaa24542ba8327121915d63118cd28ae3150447f834b069a24541b488ac8a8307ac0f48f35115a15dc2b283591f360ce419d891503521bfc1ab838d0a8219540f585639ada3e4a2a0c915115a0d5c2bb856503ce04a463f830f0c9e235c29fcfe51f26086c740438982b60e2229ec6cb0dde1b2228ac29b0681135e39480a8899728044fd84b513f912b62cb822f24251106344868f0e35109e92494c08843) (q (ReplayFast.packedGroup 6 0x309c2228a5490f314cc29b8871088a5292438ca4d0a0e298a331d4591b5e37dc68f858100760eac09683d307ba1f1c6c28dc119361d74027822700d90b4633182ed052a0b441c1486d9a2a134468f473f9baa13446fb46cb9a4636c46b78df7115a375235fd4b119f517a625b923a8aeb0c3469085972576083c09d912f237d134e28686c4885b1cd49954389869246821bac097025e55621a3c445088e314a190c5e91d290c46140828715d50c2eaa893788223246c08884a68607161434a94be8597464c96841df8596077c3098db306060b2c3a1827904ca24f2181c5b905950b36356955485070a0c3c242cb8596334c18582cd059622840c6842d060621e41b38359114a355443e430b8596134c66942cd859a09e42168285064224b2166c2cb031a09e42168285139a0d9c1ac89d11aaa253a165d44f085907d67a68ea91e6d077e0ef82cd03ea0b2c18595d30622111413c827d0b7223ba188c1df03ea0b2c166830b04f209f42dc88e2861726144b5844526a22712165c34703eb0b2c0fa88a5031a0c2c1ac887c86170c2c190887886173554a2788a085970b3444e82cb10da0dd40fa88a511061c940c6834306220e2444a86a3028e5d7444641f5859a22742ba81df279a0b3444e81f5128209e2166c1df0d961afc16693cd11490b36166862308590b360c6834325b6470c27c851f0a26131c25e888d10da225445093a51121077e13c82cd050a077a141c75b00d9077e0ef818d114a0a0c1b38882850709e414182cc83bf0b340ef827911520a0c44188f310da1cfc93f887c83bf0b34311830b1152226443e88b3114a10b413c81df064221e46aa88a1276e09fc43848b38c4624fa454c2cd0d7f0a1413c431186da0632185c2cd0c4606341ac842c859b063413c8311119a0c2c16688a90d7e252c1ac828112cd1afe13c818d11660d1c35f835927c609f446d46bf926e0e2435f896327b625c2459c18d04f222cc1ac8281116d22a6166830b062221b444c887d0e7f0e2444a86bf27b62292166c30b119a0c4413c82cd04fa0a04454873f11de4f8c4b348a9916e4f8c454473f84f20b3413e88cd0e7e15d493f93e311ed1cfe166873f11990b3618588cd062209e44368899059a220c4a0c27b0b7221c2166c57505990b2e2ff82ca8617233418888f306161cfe2dc873e8617063413c81eb03ce2264441827b06be0dac438887d114a1a944a088791bfe0c2c4488fbf114125060c6834304f20bb414a95b90f7523ce1b2818c919b063447988cd06ca10b2479c311138a0634216836706b2274493f894e862309e4ae9889d12822744216827d0722250c47983110606253c4e68d551259250e1ac818c9283574c49fc18d06ce10b249ec73f2c6e09ec441473f84f2099413e96368d971cfc365493b917a04da49cc6b108ce53e249ac05f1ee924ce2d785a50af124be0ad86b927a611b419e492b8a6614c45998b35028e1cc4b6b892b0b6a2cda495c44913f5249e47f819091cf075490e818e86d30da495a8b3486d324bc1b48b1311ce075449382eb05da2be40858d2124b651dc98785970c96092c95d8d16924f0754a11913f166624bc1b48b1301ea148c49387b50f3224ac1a29381160924ae16082932732496c582892b15f124be1b48b1303a614e4a11913f16662ce4593842709f60becb4c882b0f72249a495cb7326f924a60638026924f1eec1a28b0526262ba414089fa924b0744b24492385ea59fa490c341038a09a493c491f888e557a48ec5850c721a54329491b894a4de433682a69233018c0134335866a0db248bd3d3080a4b4248ac59703ce161434691612dc617642bc45478a8e067226ccfef089a1362489c2fb1a024fba00ac015282d192e00a864a92230054ae6490d802a4dba485c0151bd9242600a8d908b6300542d846b5802a1ad2483c0152e19056600a8158920b005461a4901802a5b0a47fc015262123f600a96d291f70054b584667802a199a47cc0152d8923c600a92d291db0054b7948eb802a555a2d0c0150b4117e600a85f891cb0054aae48e1802a2fba46fc0152921237600a94da91b30054a7948d7802a53aa46ac0152695080600a820091a7005497048d1802a467a467c01523e5232e00a9314918f005499948c5802a491a461c01522b9230600a91cc833300540cc46a9802a1aa245fc015228522f600a9140917700548a24027802a009a2bcc0150af122e6b6a9276916b09ac12e48b1a2b20db2457c5070d8915062a084148dfb073437e464d86aa193207bc1cd01ed22b623c8d1c915715f447048a786c24be2451c3432d3d0e4e0ed8392913f1c646a5489b8076511244bc0c52d7d224e04790d68c1b15dc306460b8aee182a28ac1530a29223e39891769117538c6c64889899234f2443c6ad2bad21fe3a1918890f70c146fc48778a62324a037c15500dd21d639896a287930f246744873879236aa437c3c9192d21a61e48dea90770f246b44813879235fa3ffc3c91a9d1eae1e48d188f3f0f2465f479b879237ba3c9c3c91b9d1e361e48dde8ef70f246f84777879236f23bac3c91bcd1d3600a826504f2497a3a2c1cd249d035e0e880d68dfb1c8c997468f8a0a572a327c2fb1d1d183633795e689bf13f426f460b8cde46ca2b8c3451559159606396868a9b4a34ab74541883614641fd442d84f2) (ReplayFast.packedGroup 6 0xda617581bf03620da407a813886d30bac38981bf119a0b9c2cb95f90b0a0b9431d857906e21d8438681b906d2333ca479477048a0cfa1b4c5350a6e0bac38981bf119a0b9c93082e50c76161415c88e324460dc43b092110e0a14d40d886e1071a22946cd8d931b2e4e542468369162624ac53d48e385d61c4c0df88cd05ca16142dd939491b716eca5f48cd85d606fc0d888a9027122de31d9222916734bc15e8cfa91530bac1b887612266523ca548d05055a3432452c8a51152337415c8ce491530af415f8d78914b3424a5e8cce913b14d429b888c91330abc69748958fde5312446c5950795116e24686632316116a441c26304ba09141b64879844a35c2436cd23057a33c242fcda1056635da39fc38f062d1b2e6518c871936198e24691908c4b14cc29a86bf08e237f21b8c73f10be0dc4302889889a316a42bc437186e2189443c81bf03624fea1b8c73f10be13e43868705111a1ba4268889906e1134627c947b04a210621b8c62505d621e411888830b0a1a549ca86530ade223429985310cc60dc4187968b0d9606fc0d881370e7e484429a825d015e422ca518f49039e006444e886d235636bc2688da88d971cfc44192110d9651eca51825c8c4b22cc10a88830b0a229431288cd0cc6220c42f83710e0a14c40d885330dbe0e34b4582f9042e3422312c2151106198c42f85310a660dc43128705036222a444a88b7119a1b7c2f9838d0c965a2c2cb82f91a69233639f866309f21c5c0e1870503621044a3d91a704ea4c1a45bc2150b6a2252459c85f0e0a17ec38b862e912b220c2c2873f10be13e499685690ade22542de48a991061614452c6950ca6220c39f885f09f215a42b791a5112b17ec44a473f837e0f5c0d8873f07b604da43cc66306e214c42998878868f0d1c61048a18a6214d42138b2e8e7f0f6c02383d711061634331921106e206fc2988535036214cc29b813d0202007c45088a50ca615bc1fd873f115222b655f8abb096a2b0a454c3d71106484445085370a660dc402381bf036204f4080801f0b1a2294329856f07f61cfc2b4885f0e2e1c1427f88a926564692454c6630a620dc429a8533061e16e4b458c53051a422a452c695110522861b8804711060f5c0df81b1027a040400c801f05d6163433185310a66312c55e81cd0d2a22762998537183e14d462185311896194c62785690ade12d489091cb07f6371420f8dd490f329e459584ff1651198e441837110f2198c23d8473113a0f5c1e783db037e06c4299853719e23714563801f027a1a546f4932d083e15bc1fd8dd4913b198c23c8473111a36c444cc88309f2161434986530ade2256521841a8cc7220c90888951b5e121423f866319d922561ed888324220dc443c889919da011c08080e51ad6227400f81bf036204f444a92111bc214cc29b841f1ba21a5499183fa913b33b40968d85055e347a44cc88306e221e490894af07b2326c6f08899198210046e8841f079a370244cc5310a66058c06789e709f6279244ac3cf1b812236302885e91071c1438684f910be1814372485f86e2220c42f947c910714c4299839f110613ec2808ad6910714cc298839f15a2141c566487d89f614042818ad70bf62b4a43cc8790a0614c429985371562142461948798a6214cc29b8ab309f62ac242fc3710a6214cc42f9453157d217e298853329391ea62228be68f4f16ec32845b7837e06c41ee81348a4f03cc247c075004d0dc61b884f9036206e405b819086e3220c1b5945911060dc42938501091e21f41b285b71b0a1e9c0968df68f4f14d42988c6909661ea463c45b78a62305438982ed05f60be45dd8c79169254a42db8ad88a4f123c1b8888309f214c40d881b90e2614cc05b938106ca0dac0c88c090a4e0bb417c8bb5167a54a45c0828114bd149ea2c85270f4e11cc6c287a98d2a37f23d3c1c3037e06c40dc87a71b0e1a4c6c747a78a6614c45ed830d025a4dec5da82951add149e29885350a6644743288d8f025a381a247c371110614cc28384fb0a4e123c1b58365181d149e29a853306d6318a247c88306d60dc425884fb0a0e220c1a1853310f24bfc17582f9168621c424782ed176d123e29987170e264cfc1408b8486e3220c27c87050a6214d40d881b90e2614cc1b88c4b188602dc9c0836506d606445e78bf718a2074c9f58ba30846313c186925b28ee4fe2211c1d3096a197c489437191060d0c27c85310a6a06c40dc871306e2108c2478c49016e4e041b2819117aa2ffc35381d30e620b445d5852705f60be462e8b312a5216dc63d452797fe14d462487310d4e074c1688bab037e1c4c3dd87b10f4a466c14982e524b62254270c4b518b9123e1b5888288470dac62b437191060d0c27c85310a6a06c40dc85270a6e1af427e86a31842311405b938106ca06445e88bf901ea51641b881490e4a22346f28ba50f5207cc44c87a7112a108c448948c8847123420f848f0846217c27047a786e206fc29387131b0a0b946be8293084612443d3919a9133360429a853724c2516444a8dbf0a6a14c4622848d1bc11ea60df85310e260ba4149919b0f521e646308d2118a922560968e0711231a54328488d8a621c4c17682f9174a2caca948b770502293a441c4f9036206e405b819490fb14c429a853318d231c422a8c5690f314dc43c84fb09fa)))) (q (q (ReplayFast.packedGroup 6 0xe6a4cdc8090971266638a87070d39265e2e28cc6812b026404a88c68373183c0dc49959f0a085c7ee49939f02085c7ed4991843a088c7ac498f91520a9a4c6c5d707f5262e36085e69313421482f86c1210d26167dd8fb90d823e324c1c6b509e9260613e828716cd25fe8e2929f08e125f635f86e506f20db24bdcf4f056e415a4bcc979057a0abc78549799e2e0adc814421992f23bec10c8f1a92f30adc15e902c92ef3d047db82b7209d25d60ab8153004d25ce0148db692e312dc283911692df06b496a496b86f6042c0e24575861a19ac26687330d3a16942d785bb0c961c6c30c857492cf241caf04963a442174420a49618656471239bc47f0975152e39b851d0a95257628691f892b7558c17f956492b3143429e495780ba01640e24955a92a00024a9c8cd02e607124a8c2ed0f75253e7a88f4b08f23ce24a6c0c92485252e04b81c492931a941a7880c83af075c0a7835b031d2486135966a80db01b4490493580da24d248ac06d12290dd60368374888301b4220494780da4efa4a2c06d2bb5250e03696d8928301b4b40493f80da5cb200ac06d002924f60368da2926f01b46fd443580da10d2496c06d185924ae03694e8923701b4b7548f980da23e2489c06d2c8d23de03696ec91e701b4b7148ef80da448a471c06d2d4d234603696f0919b01b4a8448c780da45aa460c06d29c122ce0369504915301b498148a580da4eaa450c06d11a1227603693ac913301b4463489580da4c1202ac06d00a921b603691ba90bf01b48db485180da21423b0c06d241d1cfe03691c88e3701b4460471780da4582386c06d23311c1603691548d9701b48a940e180da038235fc06d0e35071603681c48c4b21b459745ef828a1a941fc45b784f609f451a45378cce1a7229ac62710f114c602b822f256d0e661aa929486e345f48bc436988922c82125d493083e520c3e641e387be16542de41c38ac216f2005c39903c6022400541bf8ade0fea0dcc5ef0c5d06c62b4865280db06e4036812d0d9616dc1b88761036201b41fe8ddd0816332c0e186250a6e0f640df8a450e1906c62db8cfb006e070c036824b036248ac2c083dd037e0eb43e3875d0d7d070e03683d30b6e37320dfc5b7195906c62db8dba80db0da41b88761037e06c42988137031616dc036853501ca0404006889d1b9901b61b483710ec206fc0d88531026e062c382824b0b6e070c365806d008e04040728d768d9716dc697406d80da14d62db81c31aed01b61b483710ec206fc0d88137031606e40728101001a14cc2db8d490a6a32546d7806d294e198a29ad3f523561ef410d874b0d9514c629885b719f604a40dc4531849616dc6fe870507aa14c42468dcc8a6316dc1258dfd08ee14c429a8537183a3114386844514951c362db8df28e0b381c2dbc36906e21d84b7081b886d30da42c281b90b6e1a540e19395297204a466b45b786d206e40e185b7191618ecb7445b786d206e40e186950b0a16dc9ca8d048b6f08942db83690b0a06e434a824b03861c149ca87131ad516de1b4858503721a540e185b7272a0afc6b7812d19ad1c161b4858503721a540e183710ec24e54a0296951acd0da60dc81c306e21d841b48d2f1aee368415f8cfb01ca1c147039407199604a4656870d0e2e04040af87131b7610247098df30afe033cac44717808e36ec389c47527d11c361128d2e8e0b33ec09681b88dc7015c29946bf844a5072036c02d009a086c0364533845a4eca1b4cdfd0497114c90894590c4906e61b48d8f06d2070c6ad81b90b0a18ec1b887610caa1b8445241b98b0a0da40e18d5b0c7607ac1b887610e1a06fc0d881b90e26523c899947705ce0cfc9ca86550b2e1a4c325824b027a08bc2ba41c386d21afc15a82b31a5e34240e1812d199d070e2c2869506e21d846919405038633fc1168ca72471070e34a92111a3e070c1498713037e07cc174869506861c140d8873e838714d429885330b720c3c0e1911d08aa518c68d41c383e6070c38b827718f51afe14986e329721b8c15b83691a121b8c07a829306e21afc3b046e385260da41b8876110be1b8c66e86bfadc21afa371c3710ec2523c69783710ec2523c0c583691b1e04b470394591bfa14c42998129195a2264665852506e21d84a4786bd0dc6384c2bf83710ec222546dd83fd079e37cc6ee88a11b99225623a882928de1ef444a948c91330dc43b0948f06e21d84112840b1199217e44c885f1a19226667283691af20dc43b0812d1b361a54686940502523674648857f005a08940f088990f0a08b43ad94391a71228620f8cb8913314c429a88a1084e21b69a98b468b6f0dc43b091dd0ca618ec6b0436985d60da42db88b310d90da644c858506d2085417583710ec21c340df81b90e2622a4a4795f905ca0b9c31d9477272a165c2bc833f0d26092c2ba48b3895e226417581bf0362161409c889906d2085417583710ec21c340df81b90e2622a4a4795f905ca0b9c31d939528ee165c2bc857504960cfa44cc8b31132238c01f82eb06d20be417e87130e0a0394095869d1c0e0dc43b087050a6214d40d8810103160e345fe8c070962304a471c3691a5e089c656436986d234bc1b488b31132039415c8da106e21d840c58101008e23368d58dba913322646bb436985d606fc389858506d21a4c2db960f1151) (q (ReplayFast.packedGroup 6 0x338e23f8ce296e743645b98f389a2f077c68b4dcda58e3c324b1c56f12c526564ca8dcc9e1b3c345884f1b935a42224d1c9a31f153c364fc828115cd35f66be84149df71d049394dbd8c7636f26fccdf91bf70d4c6fd4ef196ce44845b74edd9d2e08947dc4e8f85ca57e445f4e4f831a234c5744d6f9ade079c1704e1384ba573c1274c5d88f6317486a4e079cde08947c04cbd87a632f26bcc62b0c5a165c6bc4dfd9f024fa48344dfb86ae2a9a6fccad706a230526fbcbff06ae2a8a6f9c29d2819319e38f8c6691e357e44784df18a2a0db26f7c8f7095137b61b0824e9bd73de41128e6685430634150833e9bd303b40e24de7855e413a6f0c21d190936de6db8c8482af007c0ab949e960f2bfc57d92ff16362bd45808d5516392bee57d8b49168e35545834ddf9e1a3cb47c782b72071377638f867c9bab2d241ab8a7e85430914150833c913b1c6444e4bcd8ae22f3245dc8bb0951345e4628d1691f7063447d86952461025e04b824e99df197c6774465804611926e8ca9f2cf9373e18f810d098a0f5409e4dcda0da46ac7c24dc9918a1afa338c6710d7d17de1bd87350bee18ba37ec34f0df9371eacf82a29b8b36ec719821f1ea9370639a86e89b7f53b42028d8c9b7b18e40794dbb842e08941118e469b6f085c68349939ef6085c7ec432f865e0a924c8c991132536c64ab820e9b5f16b42bc4d059a0a393c10b8e4097c72f8c4ca4dab9ce608947c24da991e64cb26d1c6ad0d7d368638586e89a2334448ba4ccf8e12333a6cec57d2d2e17926cdd3d308da2dea6cbc1f3041a1d8664287609b2b37fcaa88cc486170c2c6ff4d93831a06540cb803f11fd0f161e283c7167926960ac84f0836f06dc4d24d91a77a29e2640c46d07d124e66408cae8b9f100c49c85ce9b1f14242838a8490fb363c43e839f1599363e62b8c4b09fa141443e8abe9237246cb7785789b1b119c8ac48e18c2a5a1244ec8e1004e227446c4d8786f207126c2c04311992b4627d8ad08797017c08683ca9b035b9ca8b4d7f8aba49ba6bec3fb09d2106a676c09902b20fea644cced11c9113e22791ce81131724044841f1912524a6bdc8bd004e038409c4d7986f615e45a188a92c1535de0f4811b01c2011c0e28063012e009a2fbc5ed0bee1aa464a4d7185ca35bc3808711227926b64d68f469adf2d0c1724d6b83b651226b4cb432599359e0dd81ad12de35861ee81389a2b04ac68a4d5b837617ac13b4d4f8bd604da6a5c00d234535265c0841a9a7b0f741194d398a2651e269acb4305d134bead58d2381aa539a68fd21d2d6e23ba68ec1db06ee46748f088ee9a371464aee4d1989421afa68bc5dd0af1345609682329a1b06bc0de81349a1323bc1194d05844a087c7ae4d01aa1611949e54cffa3262dea35bc6b70d6624ca67dc8b3234933c610f922c99db010c09d46838e4e1a0a674c7290e3e31da672c5812a923f325eec3410d662f72671cb731ea1337628495ac91df165c4774a9595560bc454a4cd784d608ca567d4970a1613f4567469d8e221c0c34e4c35921232bc44e40f181e245ba386c70d1869334e38a81bd0955333e2ee890699971acc1a04cbf8e1232fa660c50b23ad32fe2ee8b4296f71ae4aa94b5396f62d645be8d5516a532e647b9202995b0fcc8a84ca7a3ce459a651cb4b150257f45a64c9f803e032a312c4270c49326e3b088ee992f50641534ba38da62e8a64acb430d7d324e02c82109203005c4804c918986128a645c73311a1321e4b5810b04d20ba263cc761042131c60e681c913f9318e16d86be8223464c0884c5d890a253a2e6c5cd186b1acc2bc4901801a2402338cdc70ce215e24dec9bd182530b633082f12a5506860d0810292f725ec7e44c2793c628cc52795a714a9303e0e889250dea5132600c5011811286e5198a5305ea286a514ca5514a6286c6aa8a2897df13ec2838c0e90e321c427d84fd14a92f7635b857897b703348de4bcf83b62332520ca410886293a5ddc0cd00012ede35a961e976b138ca3c4bb1a8f2145c20d4bab88fa3b725d1c6db0d7d2e169108410970355c420a4b738906120486d4b438ce619bc2bc4b3d8d6a056427a45d78bae1afa599cdc72441250e0ea89429653034406a8e20964f03cc3a64b21819a3ae233bc6bf068222a433b4aed8126032a574c1d5031d2b6e08e812703892b1e02680d52c9524c64988ece958b063439a88eb0dcd24c606880cd1cf916762ce8930958707cc64288a905ba25042bc4abd8e661b9a556c21111fe22fc0e2490180322402525cb1b096a2c4a522c4630a49290e116923893f70354a9249e583aa1fd2150c2a10af12756333871a93a71b5447949d181aa46f2115c22b2575244e097811f1225273e097811f03890dd60498374939b08949a449cbac26235a4e4c7350ca101a6017806b00d21d524e3c75b0001126647f81c4892f039401341a19046207c400880b092e126437a81a109b90fe60a386a307f10e562c68394938b1ccc4e1c6a90dc9270645e9172937f15bc15249bd85e22e624ddc15909e526e60578417136f026c12e49b58d6a13ba4d9c7010e2218ba4d8c285180126be4858578935b0af47de49ab8d82442a4d3ca1104f628e24d2c70f09e9268e10b8fde934345f40f0499f8c4e0344b4d96ff08a126762bf8f52894f22ec253439b8066) (ReplayFast.packedGroup 6 0x252e049894aa39b22548e652478836491c20a40b385fa0bbc5d440ad816602b445e528395462fdc2828bfea4f3278c526850514a949d6462862ea4df567484d4ed3940627d41a489f2803b074400e4e879d0e0334769438993fa27d4501838913e51bf64fe89d714061bf44f9526993ea4bfc4fe526393ea27f4b338a029b8b41a406a8e688113371404491ab20d239a483887cb8f9614d20b8c1712c2a277a907c9f513ae0d54501516da6d651e289ac6c11d493dfe2e394469ec345b41d54f5590e2293a599d40f1665210e421867a956f27ac2228ab681133df47b08f811eaa02247bf508b85020bd456f4465aba611927fdd2c5212d37be9178579120e37ba7eec8f708d1119623285971c0204f40ea8c8d241a04ec8df92b7042216b494782410c2a4b2411f8d6b03be27946b4860b1152010c39a95c291d323a452d8e6701aa417a52dd08b14b6295c2598a66958f18547f049e583be3f7494744658b6a1192307ce65055e3912232c4651ad6183c93144659c62279423283cf13664dd431249e59ad6183e9078afe88cb38c42d6860f0e6a323409d89b3085a0f7c8af88511ff61192307c5a30b5a04ec71889b307be27943078613079604f40ea84658c4a47ac2328f49226927964d98e312d6635ac3178625257a323490691e113ca5b548f59193158e0cf49348340958f37441b68ac6a4db332c128833c91d315c454c84b711d141961228578958f417c7eb8e6720ba2b1c832526984a22ed2931d0951ce6420c06a9263079e41dc65d96731f09498e739925fa0da323c7c2525d96360a04577524f844608a471e524d816a01228d4d3792351492630a890ca48f0fbc2924c2f9232296a60ecb4705f62c5a48cc445123212dc2588c2e94b712dc2588a5a92334e8c22284b51839243e04e88df1231178e2f181e091d3243c474523fa3221c5a6d8c7611b612eb607482a692374fa482e4599821a19c448d8711175a166291bc0471199462e8c59096a46b2bdc1768b10a463011c472522b83b6239290fd0e1091a43f2908c3cf0829483e4d992bca41b06b494251f3a54e28026d5d1a31c6132ee6d58cbb045236aa8f8c43f018e4ada718cdc51b7638c28f7d1ef2c85479e4598578a3c7161c91c51d796860b9a8e6d2fb0af1374e2cb8dd2a3972d0c17151c9ac1647fa8ddc5850b7946de49985d98baa176438b51b3aaa20f7a8d4d55b095546961f88410a33f0a4c8b751998b5e1a34343871b11e6488a8c8c6370d9e488a65dc2231c7d045665d820b2aa2083408a96eea31757c47e4516b81d20aa2754c711271537de46e843897972d1c2248a0095a30e7c2838ad091d345ac5e5834f18350b3e1678df68a433c147b682b7200d07d675481f5090214820facea911d207d2671cce316e545f65e3834d182945de2a08d48a06b40d415b8f288ae315c454f8bc29883571c7d14c3d84822d0a3d4ca330f522fe2524cc41149229a42238c3c9493110c2248a488a8f2e646048c030a8e2f1a8b9c8f71265228e7d182b32089158e4518562a2d7243c5554bb1976210528b4c6d50d9a32528b0c61f2cf144e61e091389f7f06cc7df417b830a05ec0e2515d82b213da6f4c1512d8d32fe35a84f298ef1c4465f4c4194da31dc2228c4081d303a46f44c5d882210fcb63494fa46a31744a7515586ca065a54dca9b152e0d5c0fb50d784ba435c131515386ce098a6c3c0ed01d2361c1525145857a3cca869d0d31f6d450e11191aaa2831b7cb15513f8c0a09741318361281944f60e1932ca26f192c2925135976a09726d1c7391b45449e1ac940c8baf584c47945d38ba6175a891cac113c6112455f4dd99bb20fea87ccb2b165a11244fc50f7853e0ba24c6c98d29da234287ac4e308d543ae7ac91ab1fcd439e86791ab1f790c7621d831d0871217e072912c85b310d416c885ea1cb234463c50d7847a0db286ac06f0a49434e8d590caa19310f41b450ab887610e49d081ad03761e82854d5cf055137e66fc8449088605c4518491ba53a246a64ac37b1929427eb9793a09fbb09047ee49638ace157c4b1507f8ce64aea4fbc28b13ed40b6816940ca09f10fc825c7110e16191c46e502da66a51e25dac415176a106a0e1c5690385409623c9110a04359bc79849f7851228e248fc9f7123d40461428adea01f403c13f828b142d403e536827d171d2ad655a89e9088a2b4a806ca81169a2d1437e8b08953b2a0c5a38b4f153a2c2a4fbc9f704fe0a2c50a49f7971a09f4535491fa6ba2d2a1b4c9f72a3a27dc48f8368a00b237421f4fe3919e09da275c4eb09ca104a7f0d38f11a93f7610485788617459c322830a9fb355442cf854c9fa717146ce4fbf8356063a567c539159d34762988d1c8aeb0dec2ba4faf8a1a57526f0c10b2c69134e1ab84d2915f1c8c4574307835a0c1a482c18d120923e60ea88f8939718ac4e5490da7ce2432485c55f121508060ef82009187077c4614db79bc236da197c643065d33a63938ce89eeb073490645e98e5217a27aec1df0bf122e62239292912f12f445c46b18212225a037c6b100dd1d860f9876080e350d40384c7d805e31f27a7c3572eb91f762be87dc8c3b0d2c30e4f4b81de5be279bc34d26e1045e33a811691c70754b6445cb8b96238a79ac2bf1e413cb69ec80ca9e1b023c12894150543009c0a9c1530541))) (q (ReplayFast.packedGroup 6 0x31495f88f906da2f749ab8ebb0a9a0f7a2e6c5bb0c0a1944302874704b217442e6863f061207548fd840327c610de2e881d523f614640c685830b520f7c488843713960f2c09b8def02ee24d4446443783aa5c9c1e192d50e221c2c38c84371256191c6e383370486393a31fc5cd0c0a1d1c0ea8259047e08b49b5837d0ba206342c185a912220f7c47b83cb04da04dc0e281810d8d1736184929d0c0a1d1c12c85d1031a160c2d4891127c2104c1ef940f281a17340a993f91666263c31f892f22fa4acc95a853b250649e4146887ca7f310c431053e18c0a09642e8818d0b522444184929d0e8e08542c1840307be18fc6fc816725ab06348a881b501862254127463fa6564a64321863f02364deca1d81250d7e0cdc9f08620a53b181412c8215047a2a5c96a48f786fa23dc9db8d5b25390a860c6940d01360a829f6c6cd0daa33ea9f5c23727d233329f3c3df1a0215329f1d03500094f8621b81c4893b198425a8105093a52ec26b446588ca009a320c16718f64eec1d080050c8140d656c8867096e31ea785d035057e0acc7854a7394e62a0a9efc74916552c8674391ab164238fa678ccf12c0129e64eb8a012bfa280a53aca7514f22a1479b8a7ea7a3363c6c853cb91864f2c9e7c74d04e14f069e08a4ea77f0a2c9df53c5969e2d1c2858a82a78329a42808a5e98e721c428384fb051631ca97bc18d25ee238a808d01115f94efe547827d15014ef6145827d170d46f606791bc993f46fc4668c9f02014eee4338e5b096631ea68cc8f71a314ede8dc8276a76758040668baaa73f2ff41468c5882e34e7c0b851fb832a47ec04b53ad816a009a9d5c02f0072388a63ec00918f94ea632892d4a74f02ac0588026a74b02ac05881d511a624ea9ccc5d70ca54e461a28a74a71b2d0c90a538b819a3af29c4d20528ae15a44c15371899a0c5a9b7cfd9118615a42a6536d859e2a5c19d894ea60b27dcac34b2784e206d40dd8b26a1ef06d40d6818e996b32d487b4add84e6230c13887110e161d340728adc9eab0e7c5688c0115a7279c1468ad298db4c14b458f5518da0a3456053638e9a09d29aed1eb0e2a3aea87bc8c304e206ec87b874ca6b70ddc1bc8a96a69b0d5c9a64bcd876a535a39bd46b0e6d2a7e15a8eec952f2a5c54f8bcca6a714fc96a444388861124518534d869a29d2636c50b0a0a31b4604828d14bd4d2e0249338a693111c5f64acf88922b3a7ffcfff1d4937e66fc92d4a42f485c35f4929818624a299cc8df026d278622189e0a42b5abc18b4fc5a42a3f1294ed29d09513fe6aa684751ff12ede9bd91bf176e2232999c12d15d14cbe03782a29ff33fe410d8fc2a65759ec8594181830205dc0e2531f857e3ce290bc7610c41346690b84e51a32190298aca3314aa0d544f153139166494a8bed2f922fa4ad297cd2f921754c469bd8b9d0c864ea2987d09d27d23e32983c8bf05d14c165ff8c5b051a295296acf932356428a957cfcb25aa3e8a812d2530b2a0f7a320c8f724090e861d0864097ab5aec5ff834517a90e861d0902521b145f6957847f11452f868be8353068a2f826c8cd9116554be685c847f21454b8e0ea92e2a22746548b383169d770434254870125f1390672080cf1d750ceea2886450675190688b90db08ea444a19dc33b06721904aca530382a213c2600cc0118294c0656b850115994bee47b8910a5f31c243888670a5ef06540a688d2a5eb2e741538107026d4b8e0cb91fb290d312662483571d023e4c7f2946f2145351620984311a894b8652a8b7d050a316a95ad2b5217513b607784eca5b746ac82252d588f23f0a969c64529fe471295cc0351d6d4ad67e582b320b14ace85c92afa0ae0acc7e452a7956a279c2238ab2a53b1c2438887150ce1361e6c382a698af2e9462b4eb59902158a624cac1151209fc53c4bd19f223ba40b18eb489c331242708c56974b2e946228bd11bca312a94cd0b32ad23ef26fcca491bf20d5c55a5285830605e44a24f619ec21792931c55d0ace15a4a438d6891cf4a144734eb1850229c227bc6b509ed02262da80889753498c17d82ed1751306e017804d28412e7e5cf8c1a97572eac7585263972a0bc45fe4bab97563b5a8e6c0fd01fe05dc3a68ada9ebb4af457f4e1b8a1a29fa6e2ca0105e227c26dfca3f0a16277a5d9ccc9019a32a2583d2f529de15e244ac89520ca47324decbb305da301a498c9bd05da0bec5dc464f9262034406a8e1a88cb22f4031413596864af2044c2331c6235ac7ae8aff026a17fc23284af011247bc20d826313ea27c4500818b0c9d022671882331ad63d7457f85ff08ca12bc05b808923a64c6c98c823d04a2498c6e88b0701aa399a044cd6b046638c47ae8aff016e02d42ff8465095e04d4ae985a30b5a0f4c8df810101c636fc39a915f011136fe93186511b8a46ac7c54135846635ac7ae8aff1c6204ec4b784af22b617fc09a91ef082a097413189f513e22804a06835f0c9f198432789d6826b077c6b5896f22b608cc7ae80b5015e22f409a81dd016e38c409d84af243a2bfc2d185ad07a6018c92180890e6a19449318f1b01aa39e2044c0b503be02bc01380b70bfe5acc6b581b90c5e15e4786963304b602246df836c9ebb4af433785931eba26ca949c09709ed4a261bc8cb925a11f463e885e6a50b02c405588bd2415) (q (ReplayFast.packedGroup 6 0x238c18b836d06364b24138870b05aa0d0229fc6050016102420683ff113e018c1eb82592d6a16ac18b831b166610f494c856306d20b5429f46778cee1b1a487ca7f150612d453d489f80c6077c005822d113e094c3028409081a0ffc03f83b3079e0f5c2d492bf23ca238c4888bb7121d227e005806308125ad4302840d07fe162c9a7807f03be09641eb85a923ca260c599889e995b23748a84ca9887210ec02c963c97a307dcade8b4c8c9f3d1c87f847b2211018e031800b008e10240ef858b081a0ffc30285f50252049409685ab079e10d432780fd270221c49818bd10d160c34499937b0c8e1c2c65182531ba63202651d2b526562ca42e54bd1a4a649040e1859305524852327c00b0b16077c2fa812d008e10242d581290c0a0ffc206806317a21a2c2d28933020246fc59e80e501ce191c35b836d152e193c2e592b497a3494c920859317a20402640c90d063531268fd825897a3039490a4871a8ae05449c440638016011c20483d70b56046c18a81250c0a103411682310b160f3c438806304a62b7435dcc7b10ce1aec29e4063a5ee07c403148718016077c1eb80470b52244420485ab0c0a10341ff8231020201bc4388253176f4b2c1b6487184b221c411e8a97113f193c2e590ba90e314f463d812d062a16ac43386bb92e22b62320c1ff11a9172e43893c089d719b48f5400b8b06077c005823107aa04cc44f83770b9610d4978831324e2070c9209253238601ec03a8305025e047c094864104ae094c1c38359118622cc15286bb12f6539c0ac84eb038a0fa407990f914b624a45d6c9192779190693881c324820ddc1c786ff0ac63ad494c82a5054e03b45d690f925d60cfc9bf862104aa1904891835717a2085c7f2489f83be160c0058231176e1a5444f831719ea45a49384bb7801608c45db96ad061a12b41ea831f026604a418d936b04be32044bd8d3329ce120cb048368976f077c0058231026604a42c183d5062e33d492093791766320412f4bb3a71a0c5a5d7c8c304e206d46654b33952e08f40b84b2186fa0c6a54dc929087d29f61bc82a294f3056427b49cd847e4f3a4a0c027125232b2028c051147524be7ce904105664282493cfbd27d2433a19ac36d06f20cd20c7c92d031d23de53e8d908c7f00b40334621a01e2bc45a6828514050cd60e283350d7d173e4f889f31aaa280a2e6c563025a4aca29ed2071d41110e46192cb279d002e00584c9088653dc00544438c0a224400596ad0016110c207934e8887002c8e18442893b1544a9887548887002c302844304a64d3c81285df09f20d0c11682eb24ee0c2438e870304e6219c34086610cfa211442688390f7214f490389ed2c4628fa221c605204a08b431f4435920e4dd2005c00b016e002c12b860505d610d41898305061e494c2ca83df095e04b431044358016095c0c682550c0a160c21a869b0d2a1a6434583150b4a110c4a080af016a24449f3831a88874d6c6cf4435801609542c18435248257cc2e64435801602d4057840f0bea181412a8257031a160c175822d0b520c244888435025a19449b69352886b06341ef81d70a9a12720ebc9071a01025e06a80d11c2e46ac70e400b88861a6c21a81c30b06490400583770b96077c09685cf06ca4ccc0eb90f704b23f8c04b45cf88861814005843506ee1a6c92081c324a635fc0968305095e0bac3108359070e0a9445986bb09d6173c6788d2f1451173e57d85cf29cd18869298d7f038649043108563054a464c9758cf118924b82320c4030a4a158c165c2cb0549188694c93a91baa173e651844914f1164610f82171c79110e005944f204a10d6187800a818350348554051888628e2005c1df0c0a164434d8747095e160c2ef812d0016490492981c30636097c2c98d7f11863f8c21a8253047a43dc35d8a9b09d6193c67886fc801716442618121025a04c41e981df0c0a1a6c3a384af05d608b42d483091c2a012432888f70686094c3108911001631ec0288bb31a5632a464289cd046d01460b3864111524eccb008c41245a2734699400b8ca208540ef85df0d624dac13893cf124e030406c85cf09f2002c52495c1148d002e875901f21c643c4028858f00151886129865103be0db43108d9b12224b2c9e7846b129e31ea47bc04911ee4dfc031890491ef194431fc63f02e24d4a31fc259047a2a5c9a946218b06100c292815b19fe13da2c8c1df0c420c3434586990d2a1644302858306361694497863f04a609c40da80c1018a4afc469836d17ba464c889936f07bd18fe12f831b26d6077c4888259047a18fc47b917d19fa0e8247bc1d526d60df42e5858307be0f2c47b813704da060231fc25f03be160c54d863f28120f7c5db8524925f0c3443ed13b07bd1b1e4ef828b155119de143828913d118fe54d92f904bd18862c890248b9b09cc18d45918c0a22442dd81df0b9a094c11686050e8e17d42c886210cee238c08d858327c618fa33bc1d50806062c9a546218612181410a822d0b9a094c2fa859105d61882320c1df02ce16a497d449d95b2219c3408e5b07be0ed424e462186da0de42fa874703be094c2c186412c8a0cbc8c988b31d7619dc31092a3175e0f7c2928d448c832dec2928ad910ce31ec81a961b12e22c844f6463f83be059c6f786408b23077c2c1837d04e609c42c881b50376) (ReplayFast.packedGroup 6 0x27e44fe89f5140628048f9866103a651320ebc1d5127505de2608d68804b00940eb8409269e0ffc20684130a7e499c0ed870302ee04a41e880751b2610e44964177804a104c29f92670e06076c0bb81d7059e10249a783b307fe103430185f5248210dc2b2864f257e4f743128a5b22a209dc5d692988acb077c08080e701ca4d742b28bd914b62ca499545658c4a173221bc1f104ee3122209c1d7059e10241d9840d03be21ac6a2885f02010b3e0eb83d9004a10249a783ff081a05dc30182cf0a7e04b48aa92670e06366c49642cfa7ae0cec18d90c92e41075e0bb80250c06002c16781e300f601d40eb886b27ae0c6c896823f092d0b3e005886b03ae0954012800b27ae05dc301812b06760c6cb9093a9047a025c76941d79a5e05dc012800b27ae180c12c80b50636490456e4177804a330c031807f0bea077c1198ee103e632140bb840d07fe0f5c1e7840904b248349a7843b082505de661806300fe16a4119817707be075c9a7888924ca100c69f843d0795075e0ef8177004a330c031807f03ae095409d82330e8e10dc6a282150d762ccc03e92f9059d10de03f83df00c2478409d81f3190a16a42fa8ee10c06100c21b806103e632142928f3508c211b468c8d6922c258f221bc25500fe04ec89788d3047e10da209d51f1d41075e2d485f51dc208cc3018259016a02bc1ef860d03ae1d4a0bbccc300c621ac0128cc300c601fc0ef85f51dc216a426483d30dda09540bb84130e8e08cc093811d1332159446f91bf0425237e11e88de8acb159462449998c0617d403e8b431be60b92376ccc300c608cc10a8259016a02dc05784070c1a1bb46fc9720804b17fc0128c7f00c524b66f49298804b1814435802503be16d41c585bb099a240c2c185a52e1217d4496840d07fe0f6c0238d4523c2040427a80e5194524b612f8eb50741009643585b50bea180c2048403081e077c49985a50b76199c012838b04b2133434e899903be3d4403d812307aa01d449684390126032c3a688d321a93d461ef831b225a5c8421e935706d232f47184eef84d22bb2446c88d07bd24be82890af05663ee210cc39f15a107d677781f5043224ba79ac4031e6313dc2924f0d80f6048c4664ed59f2240ec15790629a8b075407f91311a8a01d409e43c187824012727c4b709662b22497cfc5235624ba720ce4f23563902727ce89019e3b5270ed1bf259a58f26d1c2af20b9363643594872259254e298895299c74e744354ca9895e338a376c6ed195135de359926c83eb12bc0fa4d1f83be3f8a063c0c7265105560aa8d8c9a1b0ddc6d1478b86ba1e2a485c1df1215125e0f584969a031c7c33d4ccf83d23c3265cc1291aed30d60118c34955b079c5564bcf8ac23402036c37900d92b0e3888cce92a7343468f43f98a0a0fe2260c1eb15850d16021895285a30d141684071898201c2586c4b72c3508161bb8bce82ef13243028cc30e8e018c03f81df02ee149410294ff0b52244446fc37d04b208cc11f89211c9d0816264860502ee14942018cc30e8e018c03f86030bea130c0ef825907a608cc2d48ee103e61ad40378c85040a272c65c9289252508168558ca9053a4cd20bbc4c90c0a330c3a3806300fe077c0ea8b0d11be047407f81770806180c2fa825907a608cc0f98205190a38744774de9868e27849b28a4895a351545689300840b541c1028ca891bf0df48e68b0c8acb01fc0ea913111be06540ff85651bd1237e90c913111f10b3e1678ba911bd290620481e2840b17d48eb860d040a24421a3d4b7068e2902770c58309a13aee6ea89409d6b4d5c896487190e215849024ea18e8e393e454912c9c3b2d0c8eb82e5040a547c5614e1590d62e748964def8e064d8a6eac3c31535366e20983cd08712ad6975891e93c32ad49538449156a2784953434788920d1a6a2c8ff032934be005886a81db0a9c15280ed23f934ae18496b699ff15a4337960a99fb233c13a4c73a71e081c38888f098db0a145134c4b83aa2c3491980b113812ede7c591ab20e521ae5db886b1f260aec77a4bb7a0ce3cd47c54b0d83aa239c91993af159f01ec2474a85896226f253fd34d161a0d2c542491ba472070c461433ba47238c2089c23d067501de03b82030226159246fc91b1ef122fe0e895d880fb01f499e93550e121c442e885b3192921ae15e82b91e611d4e2a68d3e8c531c9c31446c785fe0bdc50c42e7a44e04ec03d88de80fb4cf40fe823f04660b9c03e88be8d1303a4151464fa1721d4c7e4461b9f8611dc77a45478782186c21c44c78a8e2fe2031c53f00c6131c53f97088a034ed45678c4a80c7018c29f86c704a6181400583ff0812193c44f928d14922edc1af8501238a16ec12f836910d6141c98245018c0a002c031853f0d8e094c1ff84090c9e2edc0af889f251a29241328257260616ec12f83690d12172c639850118d91a268118ee121f6034434480a498db0a1c604486b90d63d425dbc6c704a614fc44f928d1492002c2048063062a097c1b493650ced193e5db835f29ce4714327831504bd2ede1b6929f22123d54636489f862a0c6a363c53f099a1814005840d04b2018c53f96b51666227c18d86c725a6158a53fc409001529ee14692088d8f097c81090b88a7f14fc1ed800a8a7f002c1eb853f04a618140058409081a227c03192bf23ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5644aa8877887a310e48a883d1079a4afa63fc0fd2a3131d6012826285df0bbc91a4c638dae1b3c47991e698971cac33e4c4986f604b46cb808898634c7c8514c29809a086c4df45e38afe178a4a2cc9b128a04840444be3806634eca8a4bbd8d2e4e525dbccd12612342a4c7c98f1ac52eb601f813893a7480c1d0462b8ac21574a5545ed8e6a161436685ed0c56274c8f34ba5a3264f4c9c34b3385f619f2169c2d303e64daa56bc1dd097e152a55cc82b0f723a12552caa50e5a56ba552cb450e4e2d1a54fc58120e52a167c393e920dd29f6835906f211a11d48494a418e063682376c6ed1b21287609d81dd2461272eafb95a8937f00b463a49a380a6032a4ccc2db0419263e6878ed692f3255c2ce46fd85b61bf24acd36b0c3e318a4a9c7012b0924b620696588ed32a943b449278d2644f2365c1750d95175e93892230d1a175a488c931175212dc54246e78e061c2c373432b86561a22477c47321fd22c64588fc88b23164472542e185c241fc96648df81ce501a460d2230d9e1c5a458d65d1f450bbe17c82ef1729228e82d8fcd056e3d4a42fcce5238121660f38061004d108683784211e3906c62ae81b08f4f1ab4ad04769acd22a9a37ed51f0d7d1bc619b86888ccf39141598e648c5b0bb417d8bbc84cf3d9c1338f588c0725e437845f5801609722efd3d31161172eae789bf1c25162e7858f73153e3e3229fc661143914065848ae1050a27ca260c24504b510de29891b287834b241b6431d8836104404894ec860f28dc51c84fd147d0b9e6609664859f3d5c71b82171c9104469bc811084af07f49b541819146428a028c0512a8e11249a4417794ba1114618413594fa263a04ecab915ae11144f6409785aa158a03ec08b0195009630281770b7619440128177059e01f41ff82e704ae094c0ef807f027647849068181008e02742d488e502fe011c2c5836d295a2f7203ec2e7059e17fc0bb8215004a095c12981df00fe16a42c190e7012e06045db939700fa22240b387470bea04d20c0c07f030208ca173c2e7004a05dc16783d70bfe085412b81df060e2edc03f84c90b52025c3a38583272e01f42fa816702690b9e0128177059e34f41e983d7095e17fc10a825704a60d0c2ef8365072201fc26192cf03b60b9c946831d12a6100c9af945721ce0f0495791ab012e172c86d43c1a2460f042808e408783293c52a85cb1c990b9e0128365059e0e4412b817707ae17fc03f92cf0e3a130c25782150686177c1738307148e29244f0895910b2216c04b8847104e19ec2f49688860f05dc10a83d721cd0b9e1a38926859f17fc0bb8651061e018a0c0c1f3190a01fc8f0920d259e076c8ce870304ea23ba0bbc605086e009412981df059e060403a807b07aa05dc2da85a5289e2444173801f2a0e0c1c9b1831a860f1a7431d925b095a4f3c4e542e7804e4b2c1b680fd138105de0c0802500f60b3c2c1843704ae094c0ef81772ba616ac93981dd1236494c201851f0e0e151c64f82e682ef00942c182530bfe246c18d802503020f6c1ea85ff0bea160c929924102ee164c21b92bd03be0b3c21a85df06ca0d643018afb0c4a403422490d282ef00940c085ff24a6164c21b9241257a0f540ef8583059e17d421a81c304a6246c1ed825713222f8c93881770a8e0f041f78403060e0e842708a5b016613041ac831a89832e9429d80d11d9505de52382fd134504d60bb8134830306042d282cf0b0610dc012825704a6077c2fa89110cce18b429f87030e161c6434e813b23c213048f4836d03aa03fc07e88e511824f3c95189ca8a7f18b40128253086e0b3c0c085b5241a14fa316d44f030117c69278e0683030b3c2c18437004a077c2f88391030229042d5418184a618b431581810a9e3a4c0d481af06da22a466545f1859e160c21b81df241a17fc92981c3067649c492b83c106d21894882453f84ea0c6a260d12f2c5e4b32167c4cd0992077c0128253086e130492985930b060f7419d924107ae12bc12b85df257a14fc167836506b21bf404b821889830f741eb85830be2168c316862b0112374c6bc84c1251e06ec6b84753a576498c9f846eda7a2386c5a446bb84fa2dba167caff23de0b3a28ac515158d180e26586fc886f009421b860306ca17fc2b280628c07160c012843704ae094c0ef85ff00160ffc2b283db07ae018c1bb831303b6246c92983b30a8e327c99c44378bfa10da2fcc0751275159634a9270886f0d9c36f806284333a6c0668eda83eb17fc00541818b4617e2012c605004a1e9c21b85ff004a16240ef860327ae06041ff839503ea10342048651286e356412c934f136a133431d823d1a8a2a5c12f82191da907d60128181086e0f6c2b241818c060df421b802503be07d432884cd0d7602dc07e80ff04b235143a6823f117a060235dc0250bfe10dc30181f5286e18dc31d884f0ed216240ef8d692c561944b5684cd1ab24f5c1be91bf152e08449b586bb1e1a06d479a84f322523b544f0839f068d1aee0ef91e11c623cd427988f71da907d621b93d70c0617fc012858903be159403a807b0ed258ac32894371ab21334b56863b189635a49098b2704be08fc0fa88bd004e30a489b4603886e17fc9eb831a8b9b007c0a9824e8acb519409d453f9afe494a21bc891004b18142ff8024882716dc50642cf93e2) (ReplayFast.packedGroup 6 0x19c446c8945025a0f4c69994e72b563eac646c0d52ca125163a19277004a18bc308915f12d2076c1bb83df079604dc0739185128a05d46a44945a2be462449a8f2d038919c63a1802522be26cc4b4972903b60ddcb2291932c4219c41ef8935111919c66b581212e5225a4b2280252d661d0c8af91890c5e076c1bb83590f420a8c12e8019128913462d984d08c0318043548670990300b401b8e2c933b098c6f6825c927f59bc88b45bf8b7e3ce477a8c81235516fe4ce8c810b7e38bc1e78f3b009e3d1c06a8ef5005a343c03585510eaa1d2c49f499d99020f3c79d8f470b7e38bc77a804f133a343a49fc3bb083e24fa640c5bf1c5e089477a4c4981aa1d5a590c57d1a2126660278756927f0ffc79f4227844e26fa2dfcef50b7e0f6c79c83d5274214c4b0391aa8b7f0f6c79c858100763d1c1ea8f3b0b7e3cfc20f83ab0f7a1f043a587c91066524c9f98efd1e0a450c79086e30ac6094c6938f528b7f0f6c79c91ab0446085c7908efd025e047c3718531095a251c2b180251e7200ec2c08f4707561f0441991ab042e3bf47a9862722ea3d8478285bf04d225ac1288d7c91830abc05142cba3260b2c968932e85cb06ec1728c928baf40444f84541815e125a19acaa914f6277a0ccc7010e121c440cc41c195b2396c25a8866836f06dc11b81bd013e46ac66641bd911604a46db41b7836e06f4387871903821c1c0d7871506ee02dc496935b066a367a251c1bd035e4ffa247c7190e0e36ca0dbc48f036e0df41bb85b50635123e24781b70a820f5466984a31b6e001438381af22ae18922a0c1b7191a128e1bd9133190a07cc38a83772429123e0db870f0e0e0df41ee83d70d26312489e41b7891e102c20085b9280206dc9fb81bd0e2a0df41bb812d000a12a418a93ba891f027c10a8c85046e33349f58581091e04b4002847f08ea01fc6148c9911be3292247cc8503e659321f1d26f20cd014e02988c687a30444236437583be4e92122c26d04b907c60ea81df15d24ebc56791e4832707540ef8193032e4794046814b007a123a055cd51099a04ec0ef81d5027201ec45e944f063600940559526831f07542668d5103be063c0f88695027204ec0de807b117a0f549cd80250156097411f809b0876175a0f8c18f099a07c424f813b0bd60c4c6a881df048a0c6c138823f076622f2122c4cd03e2063c09d83131aa2128c24f8d8b03aa077c05694f10a3224ac1f4825e83e3063c0ea84cd264a12b403d81f10272041c266869d1aa2513c64041f183be01ec03a88ff03aa3544189811f164207120c7cd511ace0c4c0c780c90635063e0ea81b50382133495f80551aa24c941ed802527b2330406581899216055e05b854080c707540ef8379029e13340319325031204dc49f813900aa16d42d786b70b4a01ec39f818f0e9a009c49483752c26055a0c7c35f02a5062603181d503be0d7cb899233016222f2084c3fd07a1024e24f810903aa077c9d2971280c7063c08d893f03e2024c07f80fd0e9a0c4c0a781df0d2a0d7c12288c10312018c01283e31c26597a031c06304c523060ea938083e3063c1868998831f0de40a788c1118e063c0ea84cd01fa03fc124808b06be07c2460c8c1099a44bc4ccc35f1ac523060ea8379029e133407e80ff048609260ef889911c9063e07f80fd099a053c0ef818b1332358c460833d22661a740c78ebb1ae1063e0c4818b01fe03f40a7837903aa077c3a68249031e23926b8c18b1ac603fc0ea81df1ae2229412188bc9ae3483404989a291830de438589030d6623026b1c14f26220ce24ccc0ff01fa13340a781d51a4244bc4b5874d0a610b9e17396a084730024025823904ca083a3b0c7090e021d844cc421ba002086c7e64d45a62e213a2a7c377000a334c18d854f0c4934f60d681bb027127ee2bf8c28915758fc265477fad96219a3abc2252319028e05189fb2091028e0518fd51a8a39940268f77043600b482a88ab208a34f403587550eae1d2c3bf9493209a0ffc200905b2d363b0a69ecd451a7a39924fdc0a31faa3514732804d1eee086c82a83cf208a16044fd4d4591560f6c8224d3b8f8e1e1c44d4d0f81aa46321b8c57f06e2226a455c0a31faa3ddc10b91aa8147343c76188ab01463992455c8ab07b6351482248ab845e0f542cb8e010a6209941ed904500ae343c76181e71eee35d41119031004a04bc82d969d0f7a453ca87900704d20714824807b20aa4e840ac88ab28f24132687cf771a1e34ec73283db208a0f7401d905520ae3514111903102520094787905b0906189ca2385c704a2401a6a2d1ab1eed34ee7bb82251a7641240278d4520b6103496d4d459eee08942bf918d1a7b035482a4d3b9eee08941e792da9a1f158c7bb8d0f1cca04a41ed903122864112687cd3b20b610346879044893b1234027918d093a01aa69dd03d1eee15fc69d904507b6102c82a8e6520b2189c01682250d8245fa69dcd0f1cca34be094912c9a1f323c7bb40dd9006069c06e849a99cb013c4df476382524b321cdc76522f5028e7bb822525b6028c82d80cd1eee08945dd87590ec60e6c1ff904c814703347bb8225005a15fcb5287850eca028c004918c92db15f44b64cd18afa3d82665c7010e864852660c957234511062c2869318c649ea0ccc6bf08824c8c0cc4ca3810e453498492fc9937)) (q (ReplayFast.packedGroup 6 0x1c12070c00501c11afe00286be838b00140e249158e82144c90d45b1800a09ac48a45a78ca2149e05b85270086094404789f1000a07a42ec868d0b0a16c42d388f30202038c2478cd704da231a4f8c005016e149c02194ad0b0a176492d808f04a24f5c0f48d59020246fc91191990422039c071848f0c6e187c136829919f22284463915d03ba38c44f896ad0a4927c63768ed48a4f19443fd81e9011e00f445e865113e21a4c91181390c7206a429349f18ca218ec4f2c00503d246da4e6c525080a45721cfcad1276a0e7ca4d8c5092fb12142df494b81f616fa49cc2af120b0af47844155803e4c8c329815507f52386002894b049d03b60768f9a9167003ca4c488b807e52b23fdc4cd02751c36384870c8f2f001467d86d10ac91c5600787148f1f0d7c38cc23d04b5126600281d509311c5600f89cc8c831904486470f9e3634c43014707821600521ccc50b073117de02195c28b9b39741128f6c8ae30014459454fa59a2ea229ac40104b90a6614c8a96894744e4656449d898611b224ac4830b7d10960ea8904871719c418b437ba5c652b2148c613274247c20f2c0831e463ca40128f2f03ca3c9c2e28ee907b614d471441e581063c8c20080831e463ab40f283db1c51079677480251e5e5a940128f2f1dd215fc3c287651e52033c8bd80090ead02162be878f03c9020e1bd8e2901060f547924083876a0dec71484950a6209940128f2f0afa0e9466f8f292742189c1c58ead006a0214a8b80d119a23c043de87c7089e4cec6c08557176a1d2c3b38797084a0024041841b1e56029414883bd09f2124c398848d22c90e2e24a837b1c5208bc2cb84ad0a62015c0c6803d093a0e2c47085b50bee53f425186e31dd219446b644a39ace182c4f2438b86f638a47948495045e12b491c830d07165ab4788836905f2014224ec49506f638a42c28ee91ada1b8c43544959df23ba401d889b0f0a1f1401291cf1e5d123e0c68579049e1acc2e64443a4ba2f3c525438381120c6a1bdcc8f1dd10de6016849c85770ae415682bb1dc90dde11e84428673574c9a8837703b20ce4560828d15450ce61bb93cd06722ffc1468c5a86730ddc0e496ad06f20ce462c8bfb0e3e0d541c1825f1112559a19cc377088e0a345f38377051a49dc1bd96ad17fa14143518339279a076421e83e12556202c42991f906864bbc2b8437b86ee123c223849529b251fa1bcc37706725ab43da884706f6123c3908447092a53645fb8c4f2da20de224ac37d183d123e1be8c4c86f71ecc41c87b70f5e051c28292a907c210f41bd864d17f50dee223828d17cd0ddeb5693cd03b2278c5298a5506fa29349a8931506ee29544f1931506f50df6289934e86f728cc0e596ad1082097c4448a1a86ef1414351837686f3310c32f8b3286ef58443d94339a6a231ea164c0470086106a14cc23d067206d46a242378ee61fea0f9c0f110b106be2bf8226800b0014383837d06ee08dc0d78315091e0f5c93b93e2835f07cc1be8377063600140d783cf07ae16d42a74237800a0f6c25141f3800a0f6c44541bd8696289a002c00518ea027c6c541b783ea098a002c005004a32bc04f837906fa0974a068414800b06dc1bc837d000a13e401295ec800b00140db8cc9000a06f4706837906ee0a620dec237006a00140de81b706f20df41bb885f03e6062c1b6825d0d7a50341648d292a36344a164c37706f2062c1b686bd190a226c3c088331bb6453470841f38e1e0de438c87070e2a0df41bb897d1a4a057c5f1825d281a375a002d43b036e08dc64283790e320df464c8939000a349444d877d0f0a453c3b281f31c1232ccb8b8d5283e70de41bb82530dbe354c1b6815f0929001611b81bd190a07cc38a8377000a4fa468182c90d2a485411893d519050b26642837b06fa0ddc68382c91a2a2b7c57a828113e134561bd837d06ee16e43404005846e32140f9837b06ee11fc23c80050d2604b4a058d831a2a2bfa49cc9391b1706dc6574d7d8b8e33426bcc5972391116e239845a97772eeca3489729aeb24a421d4d71896a5a626b5c04f0b1e087ca2d4d63879a1dda49fc93f2cde11ec8884d4996e22c7413e8a3e9a8f0a1c7584d2796e632a424291169a2f531424687f11903201c25d42c58c4e3342015cc811dda00ac71e42c3858a0b0c17593468ddf1bbcac04cf98e161014b2094ec8aef15bc2bb4345836e0d12666c57d22f125e638a89788037006c6664c9999f23262450c1b7114134463a0915e98ff041c63f4cfd80b23bba669c1df03e6321439a8dc8841708442b481e70aba33f410548bf83a622fa62ec1b518b932e60928cb8986b007c61a433b842a0cea5e7c2ff211522560c688948aef15dc5e74ccd801a3752652c215277d3006aa68ea297df2fbc6004c99a47e47725a9d7271a8e0fc42d6890696773acc8d58ec4960b15e41fa8d1681af027c06b4af9945209f45a9496995f612d457c8b3b1aaa2c12416c82d0cf923664d9963e8ce34bc401286710e8635ac08f81db06ee16b403d80752aee457c8c4862f11b2244c4a5825c91b3077c4d1889c8ce335acabb85ad0e8649dcb9480250c5e26cca27896903b619c41e783d72c7e23641ac8dc726f64afa46cc7430c5e077c46c93c3128a539cad5897b01aa296a4a2c047228d19c601287430c5e077c2d68d6b10be) (q (ReplayFast.packedGroup 6 0x36c075818d0ef61b742c483c90c724fdc69b84e50729059601180db01d60c943bd94411076042423a8775280a05863bd8697055a204a075c77b0dba0f2437c81a3033e1bcc2968529068645048ee818b232a5ab46348ac92b92311206dc1090ef614ac29680db0f3603ac0b083250dbe45043d5878d19ee1ef43f784570c6250da0b0c0eb10d204243cf852b0a5205943eb850e81d7036c3cd886902121dec23c878d0c72507c434810908f21e3423f877500460f243bd863927fa1ddc3cf832502ca1eac084879f0a5e14b42c093f5266e1ef40048d2c81b704241d292ac80471e7c08480350a5614a41e2879b004621a4242899f075d008e3bd80db0f1a1e7c08483c50f3615f431c80350b0a008c24187750d2634dc35e86cf0dae1b842b8818d064a15e40b08bb719461ffc2ed879280471dec2c280db0f1a1e7c08483c50f3615f431c852f0a561f543c98d99284e008c07591b507e2237448385790882165425543c58ef6036c3c6863902121e7c2968529078a100ca1487930cf21a4c6dc87750fb6120c4cd43c58f3e042401a852b0a5221a424281630a1e206ca3940db8f3e042423e80db0fe61d443ec88190f8620a43cd852b0a5236e43c984032e0621a21cac8d70e2d042622e879f10e60f241ca810910d2058c3bd858d0a5e14ac2968529076611ec55988c9159a2b241f783c5268511ee434877b0b1a14bc29696f5279a34dc3c6847b155e225c55d4109879214bc294851102122acc07d8c2082130ff43bd858d02120efc21c971503be18e446e410987fa031c2a383b30ef61634295852d0a52317c4d48a790c72237408445118ef614ac29685130a22225c62195e90f1a11dc26487748a2314bc2958ab101f6307a1cac15f07921f3c3ba839510d20f644378511102e1d2c0bc8d628a231dec29585290a22143c35e847b0c650e563bd83fd0a32148c1e683950a3e14bc295852d0a5230ccb8a8c5e8f9f0f243bd87cf10d232ac3c6852307291f3e3e783db10dd1f3e25784f900ca238a22ec79f08ba0f3c43940d98a5a14a44a280d90f1a1fc42398c8088bb1ddc22e887281b3011c295852d128a52b4080878d10760364b7e445d808e14ac1eb83db0eea21bc0bc87cf0f9a1d4440d87d91b721e4c1fe8869178a057c4a294ad0f1a20ec239845c978b1dec29585290a1e144423986bd0c670e543c6445f8c66037c22f4b3b8fb21efa1f6c091011e0fb24e0c52f0a5a14a425d880510121d2c3e189c08fd3102c43947d790361f0c3f443ed9a9a0fb46d3474f8a5e14b43eb87c90e9e1ef44e0d4b50771267e3e181632e151f566dc87d52a251fa667b87aa8623101c3c9418386222c5c13e8b6a82f314bc29687e880ab060c0bc805519bd1fae3528bc48f2f01ec03a88d313811d662c286930b7915962b286d90f2d1d5e8f78b3b079e0f5c3ab8f811f0a38cc7be8eb31f12189c027802914d6294403584b70eb21fac22847578eae39dc7398e6f1c32267c313954514d51d5e3ab909520f20de484795df21351d5e016857f0eae0784004804f0f0a41d41cd8ec696772cec68a8c7d235659848384c7d9ef63e242be8c7d2c95343e0278d0e9a2b39a48d58e329a0f1c5c68386509a134a5c24f45f9801a005c2fc4bff83aa077c919893a96fb077c3a6823f16f907c6574814d03e12eb6a09825c80f3077c07f8119093101ce0ef807900e612625bec8bd038924aea2b92bf12552de65ff8bf517ee2f0c6f28b9496ef07241fc41bd837a277a5b2ca0b068e256484f4b598016098a544c10d03aa12645d691ac94172a24505944f18f52a262da8a0b95122d943388a0a95f30f4c1eb829107ba0222544c37f1b9a16e4505ca8916ca2de41468a0a95132a245bc4ae7812a2422544ca0b05162b9c57c92f1061e330c5bb8b7d23ee0d64544942f16b12be61c891d525ba0c141ac8ae706ce2be2277c40109dd24fe0138463137517ee30283db0bf608b434a8587079e4e6c12e826306ce577c32986e10db223cc20b913f127e09142ef8adf23c917ee2fd8d090dc2098a689d3a318a92afe4f18aaf088a2afa64fc8bf231d17ee2fd8c9e9a131a5420b913d1a0e185489f4d07a27a1cd46274d039d7a058c7e54cfb9f1632162df82b70145166e64a8c850b36547c467829d17b924fe8b6913e8c0324fc2df4005800a18024e7c005139d0666002819880a700140294249800a0922489c00512250256002809499bf00149424c63800a318a220c005088117b600285ec998300146604959800a256237ec0050df9332600293988d97001436546f1800a1bc265cc005246d0cae002832a996700146c24caf800a3422344c0050d1132b60029312993f00149f64c85800a485a641c0051a3131e60028c9e98a300147ee4c4f800a36a25f1c0051b6116660028598979f00148cc4ba3800a45aa2ecc0050bb103a600280e882f700140bd45d3800a174a599c00521c92bd6002917295bf001465c4adb800a35ea568c00517452ab60028ada9497001463c49d5800a27524abc00512ad286e0028aac926b001449a4943800a250a49ec005127924de00289369257001449548f3800a23ca4f8c00526c1233600288cc8feb00143fa48c7800a231a454c00511512266002889880ab001402a4851800a214239fc0050e7d1c6e002871a8e2f001438b4705800a) (ReplayFast.packedGroup 6 0x2a5c1b681e5057a3e3a0f4d1d90e6a1d0c01285b90c2a48348ad928f2592165c700813d03aa07a490692c92b8507a61288cbb1ba239fc7c790b7215a15fc6478d0f21420f3c85340dd940228f41798a2280f301e421240819e2e020478983db06f50206248862701023aac2468eff03d2009406e8e2704a202dc7738f112356085410b8631056603a477b8f07037a14c431d942b09c912362468491804a3c7a246cee7077b00ec6be40818102389c06ec3a50c663b9a040c035013e0e9466c80251e3e15f40688b211dfe545c6688d81089e4cec3de87c70f82155c2ac85c10b86107400480810e961d9c41983d5176a02942f38f151e32073439183bd0922068c249848d01b91a260438bba8c67323c789463184a221aa2f6c22501aa51722ebc4b7139516262c484211cf1162671994f51c450ee61dc8e23042e38922c0c04301c221621cdc0cf0afe54548c6878500120e6a2aac3d70111154e309881c88e3076c1898dce877706a496142e98776107c1ff907c8307060c4d389fc821f11ac2388c510032043cb2b82e884c30094130452f83b6042ca61452da7360402295c4f322b2356435a451f808e18eca5685231b85139693d85850e6a17b493a44bb807e1c0c38092bd259a015c3a9839381ca235214dc3590a5103a625d81db234e1ce4085813928ca13941c9829b01d2147a272c1db234e1ce49eb8343289e19c41c891f706b212ec0858393027212bc48f96a90c42140427286a5129243e449289d68a53175c48f86211aaa140225dd3d723ee0d6425d451f8ce20e441b4851e8a2316fc05182b119f50e4e0ed91a70e024af4a2786710a56144414dc1db234e1c04966870305360e4c03d93628a2319c4a2781db234e1c0495e92cd0a56042c09c8391238a147c07483d90a5103a60ed91a70e024b3406480e90a2114ae95d855d247114a6523834705fa32c225dc1db234e1ce4a2786510e3a0e4433884bb0a52359c344452983b6469c381944f072219c46b38528897729cc2df8c7101f62cc487c84ba8a5333ec1ea82fd135a10fc523451f83b6469c39c944f0ca23c6a25dc4bb160514460ed91a70e061c0415482a30ad24af495d80570a1f01ec46a44e582162a940ed8139095e29d43288c71097616fc07d8b02897749fc9ef44b9916a059a240c26304ba0d7c0c5971688f7077c4a04479ab9e0db222fc2950145117636090a288b300b471540498162012222bd27d0a49110645490a888430af42df4403a2ce25848b743ed83ba25aa1f3c57f137d0f962108a84879329ecac643c5a4ba0a1c35d43b9844a087c77141bd86860d2c16e967705160a240de434b8e320c6a16ec2dd14ee0d2c58042dd86a24e4216bc2d705ba08ca1cbc6df072e0c94a4543af87e237da1cbc63b06c20a942c681eb0aea194a1caca4705f601421b1c5bb26590c961b0863b05520944152801928ee07ac192858d080231dc0cf836327ca0c24117837b87ae04ea1b1c58d04f2595c6908652864b1b8420881eb0c760a9437097330552007c99686d90da22344476898c8623077c462427984ca09e446742ad8d9a1b542f68cac847723ac6e04003800620b206ec00301b9069e00181a68347000c417419f8db21b4435f418d8e2e313a0bec4971d1d01ce0ea819129e206d4039921c82f305fc3654161895a353a084c269143503ae4ab821081bf32a45b98d2712fa3d3206cc61519fe59c4044408d823604941a2408b85aa365a02dc2e504ea35e2011c58511e615e2001c0230eea0f4c00140238f56016c011848301d5008e439805b004614b4294840b10d2120425d8805081a10043e4879b0f7e1e4a02dc3c900b6008c045817d011a007c7a48022811b008c0d480030086048c0ee812503be023406c802701ce21cc200810881b3008c0258873081a21bc3cd87ab035e204a045c05b000612bc01181df011603640b9893511a5036602d808d10e60364434408d8fd2008a045c0230ef6022c048808d12d61fd4899942302c2102c1f68dad01be35920b0c52b0a5a14a4278854918bd042627897048007000c3bb405b82120f2401180e700b605840be8f4880b7008c0ef80e70086000c045802700b61dda0b0c02302c206cc1a241618ef618e43fa920482131eac01d81090f1903ae296852901d50426296852908ea12ec295852d100a20243f787c30aaa115a075d46d19ed000e001810901d6008c43987750f3615f40b08793080a21a423f89c08007042407580230a5e14ac296840f080e21cc3ba88690f2611fc00185530aa20f9480a8396800714bc295852d00061d3c1dc800907cd0586297852d0afa1efc00187c907721ef4ab5410987ba03ac439886f005e05e43e6874b0fb21ef4011852f0a560eac2a9857d07ca0c443cd40eb87b6008c4378179081a10043e6879b16761e4a06fd14b08bd036ea3b863b295a0dec1b180630ca1008e08480df0f3615f406d802307921e7c01a877b239e5c1c3de87930fde058441d845f01d505863cf810901be1e6c2be97070f2605843bd80230792036c0f591330c7619ac34685d30d1a488c8c885710c9505863bd81611076059631d932c82c3036c3bd91dd064a0acc3d540eb84761e3206fc77b01b65014296818d0f1a14ac0b2877b0046036ca20883b01be11643f8880701d60c94294867902c212e43ba418d8046)))) (q (q (ReplayFast.packedGroup 6 0x2224005c1f50b76002c0fa80ff007e010c006828f0466165c10981dd25ba0094264854b21ad0a3e021812d0236002c0ee80ff03ea00fc009800f001a152c012825d18ea077496e865121ae11e4441836d09a20cc40e280cb24ee225c4a985490a2624aa005c28f03ea011c02185b9045a002c5ac85f5070e4dac11e830f01fe2ec41b645cf98a60a345fc455998060a346324481917e120489084b7188e0a345fa4481890212c49cf4481980e0a346354387851e010c02381f50b7217d44b18047051e07d42dc800b008612041c382eb001e4d644ce886715b214f445f85d718f50e1e0fa8315051f0e1c006803f03ea08cc2cb821304ca08540218011004a156412e823d0546173c9cb837f1abe19441478795138e183a2e7c1f5007e16cc00682330b2e084c021802504ba09a41008011047a0a8c12088b50ab231d41c3804700261d148a98931175218f425784b7096226f42e7940b26b918f620d85b3042a1b84568863d0eee2ec41e9904e8eef22c48d58e868e8b07d401f800d0466165c1098043004a097411e8559070e0044151803f008619442e7c8c12716183a294c0470086491a1c3c5bb03eb352c0068043008e00fc3bb81f5004a1dec131835904ba08d41a18d5f1b560e448fb80f50dda513c2948aa50ca24dac1b48a9d070e29cc2e781452bde0bc4579438795f61d1453941f5808e07d43bb804304c60d6412e800f070e4d64199966b0ace157c39f838b0b790e1e00691a326d6010c12e824104ca1ddc131838722a600fc023800f0ce204b4abb878d0e12470c8bb879317b20b3c2c88ff916c91e4e1b490e68f1b1ddc096800d23464dac021825d0482454c01f8047001e470c44691772c411dde0238043001a0094131825d0eee03fc18d823d06da468c12e936b17611dde01f8047001a1ddc3bdd1a301111dde2da83168eeb0c6c119859704251d562d18dae8ea74d1486e4751918242223a7c74f007600cc768474fa5723e623a5c1df1ae91bce49480270de64542383c58d0c760c42174c2e9213117062dc80890e0e38640128e770e9609447338e331cf21d3caa892b7001a00641ef82bf0b8202023a7c0890e0e38640128e770e9609446b98e671cf2165c0ef8615048208f40118735152d1d2e7298e690afa188c8ba870f906a1f149fa8e328e0f1c1c2ff93408e0f027c63a8089013e094cbb187070e864624893470784a60a9c2dc809b0bb61c1c8ff8e131ade161473c47078c2a08f4216836c8df34f64379c099038907ceac881f32bc11b7e03685308dbb185430995ba8dab061c8df46d18e065a32366c5690ac2083c69a46cb881207d2363c71f29ca1b1235dc4391aea039482540db8a3e036a239c4731a2d1a5e2238c64856307948c182bd05623dc2321c63b072e19520f5c1eb0c7644cc9ca85750ca9018603085328c671634aef45f78c5648e22e1cd5f0ca11706080939b28c90c0e1cb83028aa301d403d8974895b22fc1ce8aa687cb19442df42e991823f2a035ce0124c9015e0358e7300ae0f6c836405780ae009484a405780d639cc0ef90830c4e0ba42568531045e165c02b8707002a0f5470293a1289e5ab44f0805106d20a1c53295a70aea2f42174c3a5132901ae032925f210639cc1e79077009e3e140168cbb01aa343c03585510afe1d5484a874b05d10cfe37085a6854f382c2d982a70bd606cc0d5822f021632bc08385b900ba06ec0f3855904024e9c6bb8cb30f2204ec04083d30e1e4e841a380fb13c10a9e2f58e0b045e0a9c0858107054606ec0d581b325da32ba153ce0b045e17ac0858107054e190c1519193036606ac6578215047a52cc19f8559122e46143c8813b073e14941eb83e48ab316e410a85b30b7600943ab455784f209d20bfc17502fe0712287c3ef2e4d13965bf87e329ad12ee01d93aa806f00e401b952e89230afc2df448d84ea34fa06ed1f30d8e03720f4c8ef2211042656195e081834e8406040f3856e16fa036c6151202143c2dc8671002a16d40ef85ad0b4601b43718425135d01b601285b92d66185421691890022005409785a3003e07a433889010252356c2da81df199603cc077806d06da04241c9c0b704b903ce00880f318fe25d41b641e98b7219c400a812f0c2a24041ed80250b6a077c0f488d50b5a168c8c4842d04b6098c120809f0af210943288392884b0a7c18b439392a62ecc1348c3483d300f41314015a3b21d0c38085b90c2a0054212859703d24e3c24692cc83d316e48ec8743002a16d457f401583d2476439a87430e821c042dc85b50c2a124400a920d23c2456c9648cc1227607549ba836d11d100568ec87350e8616d430a81df120212b413b91d30e2a06ec69e823d121200541c9865112a60db470a4491a3b21c0430a938f259a4af42cb848d891a0e4c69e928f047e090403d8615271e077c3058dae872700fc1c9448d8c2a4e3c0ef870723b21c0496687350e860094906813b259203942fb8fe083d3476439a86ff0e0216e42da861503be07a48c38491091a4b34a5f9096892309dc90683db132912362cb8e011ba644ec2568241047a04ec09e83df0af24dec0ea8651128a191a0f4d1d90e861c042dc81e9084b16d47ae41e98c2a07a448091d90e02077c25692cd0e0e10944458d3c884b18540f4890103be12b438391d90b721cd43a192c90976) (q (ReplayFast.packedGroup 6 0x92635191f910a61e946aa885523362e648cf8c0283d307645fc86bd030e02840ea81912bba01cc0a0814f18122fbc3f58b1709ba2f1c42a845318064654609865105fa42620cac5191811061e0ec8bf902f20d0c05081d5273630540f481912bba052c0a78c0917de1fac5e38187032a0c3460991f910b61ebc42a95e31806114c662894f079a18020c3cc1505d619441868187173107a60bc96e103d1061e604846f030d07a60ec939b182a05e40f483150612304c5cc8d5506be2f1a0f4c51903b24e6c60a82eb181207a45cc831700c62f1c14a8de50146300c322919483d305e41a181d9273630545fc8c090d4613e41868c1323f2216c3d7835f178e2154af18c0308a6130c88941959732591422f4187a32a37946014179a73607645fc80a115d205440cb84f903aa4ebc9358be103ca05e48f283db281211bca3a90471bbd05e60ec8bf917c230245e380a1095e05e426284c7180611ac92d845528ea42d20bccbf9182a1a9c60986511aaa47e45cc885b0f5e2154af18c0308a633141e6922881af4e6c60a40b98172035c87b417583d244120b9c4b5276248f46b8413d83be17e209bc3650c2103fe05081d5026e2ffc0588fbe8143028401280fd84b6061c12e40a181fa03fc0ea80a116fa05cc0ba8c74814304f40bc818704a60284a06841682f302dc0ea813d04c609542e891fa827b009407e94071a8502860a780a106be075405b81950d96098a050c13d23ee028209ec35f029e03f407f81d50e9a327442b896b0d66361a050c02506be096c0a780a101fa03fc0ea81df0486234c44c824912ae155418d40ad973e0bb417d8bbe814301fc05096bd0b7603f407f81d503be4e6c32880ad061e330c8d391af23c209240c5835b0e060a8c6579363049a026c268887112a504761f98414815b01fc05081d503be04740bc91e1027a02b412c818b014201fc0ea91e101fa03fc12480251371096607e80ff03aa09620bcc0fd01fe1d340bc808d18e904762dd939b00fe0284b5e85b901fa07643a3865102ce14f463d8ad910ce40d409a897103164aca050c5bb0b720764257811d09860f4c386939b0e8a098429e8c7b15b2219c72d850710ea108c32f867b00a20282130c3d3023a03f407f81d503be24a421f893d068a22943d082608e8b04b48fb470d83be1ac447c425996fa096216cc97905b11bf646090968af715842bd447b8c2611ea378c00d18e50a462dc82908cdb15fc8ba45778dfe1c322b6c66d0aed07d62b681f48db300b4a0d46d3872e52fa22cc03b08b118f60da863c8037006400d46c383be2c122f9c7111c3900162f9800485b30b645f1469f918241ca339c58518c50b8608582e088272604209466f844a343a31ec1a90de118b60f38569042215ee2b7863b1ad1159e0ed83cb0279159676688c11d79145628a8b4726a25b0428a8565168d14562bd8b4f0a2a2c2c35285671506051439181cd1e9e2cba28ac5150c5a0f14500462d8a2a2bbc50082850ce22d2a28ac56725d61454500457b8af618b455a94108c5b159c54181cd165e1424585857b1696280436191d08af719c42fe8a010e6a46241e245518aa247822b3c567282215ec48f4611816e31d22bdc56716964e6c5a792eb16161a941a68a01169e4ddc59745678d2228041e285ff0ace15ec9cd8b4f2d66327400a8b0b095e3cdc597457b8a7228045e5844516962c942b38691078a2be400a45678ce24e6c5a78b2f0a720bac47a8b1b2b8a51843128b4124ae16b45834565a5ca2a0c2b28b2e846f08dc2444565922a4f3477d8b41169e12bc25f8b392522115440787f91f5d1456a088615114e2d3c58d8a8306aa08f49468b252ba62d1c9e28445252a4b7c57f882110722cbc32888af01f616fc34f800b0a29157690692428a9300948af44798afe442a220c33327d10e1e7f9901d2b2e43ba199c05709060202041c2bd0572020a16fc93108920a3e3169560848b21444ce42098b762cca0fec9f316020a3458441f58aba159c10491ca802708546d540119f1639e483d8a9f1331002e0fa800b061a07d4005830903fa07d4005803f008e010c0098011004a31d412e823d04820a3c07f810b024a04b486b82df04be0e1c12287010db61b6420c83a1238a13b4643424584ba256437e8333048a070caa0433384ba090419943878da6106a199c6bf192a19bc33a857b240615944c788b128be0b8e6008e8c85bf185439a88eb0b5a3252147c1f5060a002a0fec1f500160c240fa81fd00160c1418d41fd83ea010c008800f001a009463a825d03fa0ccc14789b304ba1afc2ea86110b724d641079214851f003c008804303ea00940fe800b05be0c2414742df8b72332a147c00d256d07f6854856f1c2507d601281f5007e011c021800f001a0974171896303fa0a3c43f8043001600444c3944f038642a2147c04304ba00340078047007e002c0fa82e312c607f411e82630836062c27c801121ae4c645d886e10da61b6c9b5861f01822ccc22086bf1906504432c82df07a65c6c09e825f051e071c7fd918f18390b8e021800b002215a433990a90b2e0b8a198c76d01ed0a3e0fa803f051e08a4307428f808e084e7fd825e83fb083c9ac838283eb002c01f80470086004c007823303fa16e42dd85b302ce07d4012825d12c6098c12e833326b232544ce874683eb) (ReplayFast.packedGroup 6 0x11c459680fb0a122c6419a8b0906360d84089449f968a043459689ff03be12dc28a8d4108e223f43998669063e2c8c1b48b190d7e0ed405e87310c0e53ea161cb450e462cb4284810d13fe07241ab82c30a2a0c7c1da8d4116460da405e94fb25be1bdc4108839115d11be7ba87f71f5d0b0e59680fb06ae14244ff81c9181e2184b2484b705e2208c41086a1186e2bf43cc876d0cea0b0c663816e803b13f400e40ab814202aa233d1d513fe07241b38359169a2c24a2785150e3e1d245964465a7362a0222fc1cb09fe3382212cc5505fe2caa211cb1f05fe3092207ca5314660bfc4fc43ed81ea04ea1e4c6650c8d0cd692a91b124b100360068017040e23c2150c4bf2a661c04939429d866a0f24a814193a2562d741408a2c82a7002c0f440f9a7423fa2058d33f187a4cf204bccd7267901f6aa8829080ab0094ae9808b0b7219c418b8055025a519404b805502620f4c2dc8671062e042c4d9807d242901562dc8671062e042cb5985ad0b46096c131806101f203fc05880a1032601d41ea805505425d1a07cc0f9053a054a07cc5b90ce20c5c4d9825b04c601840ef940d080203e421b9214853b16e4338831713665acc12d92a504c6018404581df081610dc05a921501f2093c8e28de1003227320a9c15307b610420a9c08b053a16b42d185b90d92098c1ef80450ca24a940ef96b30ce24afc8f2831713060e7c0a9809708c9054e0a98a9721750a761318061053a10041e797471e9256ec046429d801626cc03085b9086e52b43389214849f15bc14e824e80c3035c30a8d5b07da0f640ef802504b609043aa82630b5a168c65080ef0c2a16d404585b900c210042058045062e4e3c5638b3d084a0e7c95a406187da077c012825b04821d54952826301ae168c077861507be0184005856d23724edc092858080c34afc8ad80610ac50fb60ef802504b609043aa826323124bbc07786151ab6022c1eb83d3129a18441f68269126e04c4211947909da02d4207442384b609a413180b504b64624208852509ce103e4f88953158e18f21f6c25b04c65acc1f6915b018a077ca3c8405016a26ec233924887db098c05a841121aa4922077cc6f0117077c2fe87350b462b1412d808b0c2a0904011408b87da17f49cd81df0476098c205809f04b613e447588fb0e6a0bac2dc92b70ec25544298808b00324c8435f83df0da2224ca038517095e130c0c188bf1b9a05042c583f30a2a0f1453089eb01de104a1f9c685247a21821f6c5fd04c62b142d685a311f61cd42dc83ed085a26cc9ca86d124290fb60ef890b0c2a008a0f8c0a103e10f66050849e879b296c48c869718550d167278ad509622b2a176c07b00ea077c45e89090271063e050818e85c325a428a42618df21052079c0f31f9909666e6801504bd03ce130909b0252096407990010dc6028a130c3db2286437212ccfcd026604a41ed90dd0ea634ec67b424d84e23aa41394249876615b43b74237949e278c27f8a4c83eb15ec67541e981ca02840804195858e44ea0c8c4a32009061e3a88fbc82db028461d4169860a0e420acd1e1241a0fb20a7c3cf248d053605088e680fb077c131825b254a03e4060807d11c218540a6407d8ade242c1548ba3003201f20a6c8e10eaa4e3c14f93ac81f30a74260875481db01cc2568aa7013e053c27c81591812051c07684af09862fe460180ef88aa03ec0b440ed829e103c0ef80ed021a48bcb1087010e22008c38887090bba09044d98ad881db01cc553809f01de053c2078159181228e460180ed182603e460a8dfb029903e66018073154e0564604814709f212b435e8bf908aa492c879910f21a217140b480f922e105a611b816881db01cc5538c09095a077c29286490dc22fe42ba861d178e2794076415989f201cc2568aa725a2145c5e38a99182a17bcad88721182616d4608414f81de009420840ef80e62a9c51c840b01de05646048bf90a06053c1ec84c31806115487e80d51d39053e0228073154e03bc0ac8c0917f2140c2058401013e05b40a7817918061154886924b0b6a304a0bcc3cf2ea5053e5f68073154e140c0a384ad14723044028814f21fa03d422a816918061dacba987e1179905b60398aa70a0610f4b938c0308aa44349258c130b6a2b620acc58d081610040ef89b525ae05642668d7e81df16342058073080218e40778c0902b2133469b84c30f4d05662c68045081610040ef816d035206d40ac8cb3027905b60ef88871ab2260a077cbf90c72114c2058073080210342568aa71472027c0ef84cf028e140c32295e908de0434261876f2e4e03bc5f68df5178e578c40888150fca1dcc0b6834315321aac9858dc12b4a2f34608414f80e62a9c0a78c090a06440487e84771e85053e0ef89a509e206a409e414d982a56c45bb4073816e01ca06bc3dd00d901ce05081d902f20d0c06b88150f5a01cc0318bc7029a346c604414da3364df4149925b173101ce06b88150f5a07640c38179068602840ea81950322577403981b5029e053490e8c09178e466c9be82931732491417081f5040e01ec50d419583b2304c06b880b10a605e41a184f90a4630548fc86a30329035e0ec80d703b22fe40f484f90492018c5e3819510aa578c6018453232909260f4851903b2304c0bc81e909f2061c5fc8343181209245e3835f02f1))) (q (ReplayFast.packedGroup 6 0x2b442c185ad0b0e165c0b491a90292097a0b4c3d50836094405a82751fc206b443692be8293274c1d080e701bd031ead5852111460e8c69940118b6606141ee83d3018e15840b494870292161c0c38e7901aa00420c2c10502d216b40a483670b0e4e6c109800b228d05a60a480810b5a04141b380c70b0e14448e2965304bd056e4688dd2829304141b380c70b5e16cc2c385610b5a05248e2948704be108462041498b5a2bfc966870124ee50440c382fb05fa2c644fa8449162d04162d98583018e157c131825b282a09a42b08d8d0c5602342b140c78b062f940f3855f0ac213443c58021063502f609380e08177165c2dc8e0080c7471490a401d800a513c00e400598b200740318ac10176316c00292eb05a22f4c93f8d5518a605a45d34005800a05b4528827d141502ee978801d84be00160028bfb003a4bc462d401d800a2fec168806315824b746618c5306b249fc5e94005800a16ec12b400586fe29440028c470b76316432f81490f6a1edc3ce8827003a02f405d81a51415007652880631582072462984b51ae213e400e40bd8b7631640a487b5108e1e743db8005188e197c1b78a5100c62b040e48889174e04149b481a7052605040a28bd306ba377462d40058b7629440318ac10392316439581490f6e209c3f3815b0352077462984c3030a31340638399076e316c27c86ad09ea001405e418598a6209c52880631582072422f84ff028e09241a3415b98b205243db877100c62b040c280f502b6314c0c68c5b073236240638c4c831b3164395882718a6130c3f38a5100c62b040e4818d189a031c1db84f90c0a001405e8410831b209c52880631582072427f8147049206320adc4bf02b6152c62d415b80c62b0425f818501ea31640a487b50f3229440e48c612b3646fc1498c4d00fe225c44491ad174e35545e9815b0d720d04382823d15d9061608684c319cd052639580632c462b02031c4b105a629440ec8c5303a2018c27c81490e460edc41587b9014207541bf818518b213346a8932505de4fba0c2ca5103b2314c0e8806309f205243918ab9076d05260ec8c53030a0d1c1688bfb2736316c0ea80a100c602dc28c926b03e231345e984cd0291061603180b70a3231345288539068e148c0c2818b18b60d94b898bfb17a6137c1f0843d2791018e03182d3826e2fea031c1d918a602840ea939b00c60b4c1d88c4c80c74e6c62d81d918a61cc452881d103aa0d1c1fb8063189a05249c08bd2829313f462c8a5103a20d240a482490f6e095c42043f781420ec605b95dc85a7316c1bf8a5103a24f1c27e882110724e045ea8fa685a3513c62c8a5106724bc409b8c53068e33a462d8ac103a20d5c28582d107f217bc6268bd3018e0fbc1ac851a85a30344528406398b613340ea80a100c602ac9928bd306262e9c3528bfb016e0b44a788d41188d092641387af24b235c42578c47077e5c9ca9183e108a6136a063c50f068d02f6528850f184602f41f0842b076a031c03d83de818f0434255870907ee077c49f807507bd001692b810d03be0ecc1d88b070d6a2b049b3893f0a1609241e38c5b07ea001200ecc5303be223c1a38025003a31341f780c70a8e104420b804507622cf200eca51003a3d6c2518c5a84af0bec62c41a594a2069405e825718462e9c5d482d2831b1ca429c83471c1e128a002c51724ae221c0d986ad09561c043888005031a1b92258d39b18b5128e9cd8ac084af02ec05e8a0b04ae308a24fc0a124150f3625983cc88e302844a2446f892a4412233c9d713fa142c50143e58d7a0f92232c361109d0e36b56834686bb0d84779435b80fe04341ec43558142238a03cc07500f601e21a8c0a119210cd601280af082d0cc6a27831a8653028439e42c3a2163b6c7de899721e105b659682c3150207645a2816d167e27fc1948b1906622d3435183350a2a0d4c492433586622d341948b1902da2cfc1618a8103b22d1405582eb28c10cc6161846486530b0c09b8a8082db0b0c5408151065214640b64329965a0b0c54081d9168a02840ea939b169a141c4ff81d106860ca458c831b2a022c24352856b115e14549b9885d095e1ee4992895115f90ca61a18b2d05862a040ec8b4513fe0d6c58486a5124a145418980aa85872cb44ff81c9066a14541948b0905862d14284886106622082161c46716320cd428a82fb066a14542338b1902be0ca4abf82c3166e197c59684b313fe072466d432985862cdc19a85150cbe2cb425989ff03920ca42338b1906a20bec66d4329866a145459680fb05862cdc25989ff03922d14552850910c256640b9882310422c6417887f910722bf4244832908a611545a68b3f06ba134a19ac335165a0b0c59b96ad168a12c44ff8355169a1c8c1ab857308de2cfc406845306bb4b4437b83e107de4e145914355866a2cb41618b372d5a2d14258850913fe07242a18b1924b20d44410876d0636476c0a094b2866b2cb41618b372d5a2d142588509161203ec19a944f16310b0e16196ad0a2a27fc0e482c308ce2c641ae8b4d165a14341aa837d167d0d561aa87250d461a3c5eb8c6686bb2b5c161c9ff03922cb45a2850905862d3424f84710a2a2a9443095991046208458c88470eda1ce40ed95fb16120d74194838d15fa0bac054447193fe07245968b450a120b0c5a6849f232a) (q (ReplayFast.packedGroup 6 0x5062c2869500e2290c012802302820524328815504e209dc52082510bf5055634a8585004605a432986350ca20c3c2d5939500e205520b4c69500e244f20aac167206a067c6ef41498d2a16140ef80250046106c2088091029206a40d5812f07be1654328865326461aa431c8dbd09e60fec21880b51d750526012841b082202440a081df004604f40a48231016a24ea0a4c07103be1a540118585038633d40f1819100f633b44e741418d2a01c401181ad0376339c89e40ed868a22b206cc023081617ea043c7290cfa48f41db40718d2a01c4181805480e31a54328807101421cd433885b90d2a0c5c08581df189e4c8c99691bf010d01c62c286710b721a5418b810b03be23ac39a80710dc20d0cae985a305d6008c6279323265a184c30a8d350b3218e49cd86cd045610dc09e91e50bf653740e384011aee03640768dcd0ed205240a08a3d0a2a111476e4141a4961da41f940d981b259fc3da884718961a1432f84130c49036606c8977078a296a06ccd13030630bc0c640878c2a1b32038c69500a900be01782c4804716140ef802307a601c404386350c764e842d483dd0d260364328939b025a46fc966960281b3008c1e9807127421a4c06c8d6702ce10fa098c2df272d0366a3284c9004616e41e9807127421a4c175830f273631ec56c829d161a219a043c3af09a101c62578693004616e404384c928ca4e6c053858519d618ec03883dd19e60f5c01280d90262180c89491dd083610440aa8f48826316e4096822d249a2c9c43340d98d26008c2dc808728ca4e6c2c28cf307ae009425784c9014e33ac31d81df0332130c06c82eb05e20bec0fa854f152a2e5c5cc865f0a12327a06cd6750d0a212c41387e701b212b42a28c1117da28e445c83e101da105206cc685109a1ee44258827111e588c56940a7872a291c02889e10d0a59d4b1c408780e20094a32836704b501c63498651010e01c401185b90d26161436b8cc8810f01c427c802307ba0f5c2dc802503be1a4c2c28087082a027c05380d9016e090411982eb025a2ef4328851d0ce609b497889370282162c523805113c259d498e40d999aa0cfa053c023004a0f5c043841500e216e4349822d2a3e169c045c6d7189d021e03886930e7651e2038c3dd19e60f5c01183d3004a077c2c28087083610442b786370c76023c128902d07f613cc05a81b3036a57ac6764037806e3baa011c927004a168c1eb83dd03be1a4c053856f0c7601c406c89c9004501c6349813107a601c414880a70c760f5c0458411083613241288061205901c6053856f0c760f4c1eb808b07ba05a4208841b099201c41f780c10c2631746bb407184a201c481641698d2604c6b708054814f161418886fb0c5d022ea3284c903be1a4c156808b0b2626cc3ac408ba736077c34982ad07ba12bc0b489272d661cd442887550a92462431c863b014e0bac045838b068633546ca841b013e19c4098921503060b6445f8141031a06147788cdd034b29dc13e89de831b46843dd85090f6a351c423868513d506160c28b0d078a28f20c2c9df088a2a820b4c6930b0a05a40c295f31236343418d418583be1a4c1568735231219c46e6416983be1a4c15683dd0b0a249c2d196b30e6a214468385490af218ec053808b19aa0c720a4cbe917822fb45f8919717d5043e3d48445084903be2118be6814f15a404480d900b726cc02d40878b522e12038c08923a60944077403583be3222018ce6f004a39dc01883cf07a639a403880571c3200d4b4e87c70ece47bc04386272562029422785391ca6057c20e85c1176a0d1c23a8e70810f38642be8e6f23de189c6c04031804a39dc7378e6b021e39a41eb8057006239d429d80871cce1b0473786270bce20d43f68451089647bc20f84011cd9021e0878e6907ae015c73780311cea14ec73585850c86397c043808108e211cc7384087821e39a41eb83ec8063043c7348e6b004a39dc73783fd081639b470c8087083e092c6ae8e470fbe0a9c3b380a71cce0524040803123de458a0a4c5850c86477464c818b0b761a3461c870b237e292a053c40b1c32029c040851f1cbe0acc719410f804a39dc73783a500e20f7c70c86932d3a1f0441986510c4e4522038c0711cde39a473680251cee189c3878ccc80e3101c73b8e6f021e189c05b85c103be05b471985851b760cec2cb82a70d261a3434383df086e174c2d880710a99043e10a8d14820b258c12e40c78c0a041495b8019009647fcaa880c70a624e6c087873500420b343bc846b237e217c6e685891e363124620410fa3fe079c0088575247104160f3859700221aa4082892d0e6a0c6a082c605256e005c8ff899d04ba1754645842d23c5031e0f3859700221aa4012822d256e1d8400b80c7020a48e43998abd0e7e0d84490892d04b9041600b8735125a0912063c22d23fe0b543b09551004a079c2cb80110d52031c39a8cd30c8e0b34b1f810e818f08b400892390d3610da008c10506ce004406385ad045a0c6a063c011045a04141b385830b5a18ac17583430b0e4f34063861f04d609bca6985f5011a13e4a7388a31a660da40288627068e12548d09718818f0044116810506ce079c2b0855f12660c5c16d85830c56161c35e8ad102920f74096841b04a2031a0a4c105002208b41b381e70ac2157c499831705b6) (ReplayFast.packedGroup 6 0x6c6045805d80ba42ca0b4d0b11f7601742c686bd0caa18ec159905280cf065410e805900ce05a41e790e280cf102403381692215019e033816907b63a6a0b4c51f011644a2033c04f08160ff40338689019a59847d6406787ce3ada02ec9ab22110026033800912e501660ca821d048a01641eb805d0116441202ec05907ae015c7db858700ba190c6f3405d87ae441202cc059095e11c41e7952280b30284023810101c6007c23894ad00b219e425781e70b0e017438288c7119a081450e81c70c4a296c2dc818723ba1944986852b0af624441b0816880bb161c02c8679095e0f6c906822d14863bec213405980b202848df805d062a0c348d1405d845a145202cc3db004a016402380a1295a079c0c384af008e163432191dd0ca2194c0d884712b1e18d427592cd014248348f080ed040a32fc4889085244a135202cc05d00b109269468d3e80bb163432181e70b2e16ec3438bcf1af209e445a86d50c59016625780470d3a240c2dd82490032017402c817f0201092659991a30e020284a5692cc848b08740ba8194833f011c0f44175848a05d41eb819f0b5616e40ef80a108e2161c02385bb07b652b41e7920d23c216a4ba99245040a32fc1248ba912220a3c9cb9101051a1da2124cfdb00ae4204842902908b641d20cfc0a108e20f5c02385bb07b652b408083cf23ba4834ba9924501c208140cf908882eb09141eb83db241a028423880470492093c12985ab04ae05d4102825884af077c05084710b0e011c1e79753040a18942da85a50d0e0c6c1bb80a706d9094e1eb83db23c248340ef80a108e2161c02383fd295a23341e7975303ba18942d284f728e2061a127c3d7049e3fc2124c40d04a60922127c3d71f6e3a544fd91028493009412e424587ae09141248ff105d60f5c190808b004a3edc23c86d90f0a1d6c3be8789009a00b41ed8067079e387c86f82511ad64062124c08b048a16e4023802505d611c41eb8587079e16ec0509523061e0c249dd8add15be09440da90d72e3603b452d8377073a53740b4424587b6022c01282450b6a0f3c0b68e9b1fda3ef47fa90e308f200b42c789b1133109162c382450116009423883d7008e0f3c25282492d66093c0a98646849f011c2c383d7048a11c41e784a504920094188862f02a6332a124c1df048a022caf981c304920d641b383652386521c12786212d521404882927f121d093e38a930705c24412124c317242a0c6c0728fe0848b00942c9868b136616f2110c2251d3508760ca821d07b608942f8808b1d3508761ed82138be2022c7de41af849e41941544195835e0f4c10e819504ae00520cac1af042616540ca91bb219d065633c8f99042606bc1ea8e83044a05b40ca825720d106560d7821307aa3a0c1128025219a15fc01681e10f061e8c3c2875b049208841468fe7032a0c02115c00b092d084e0d783d51d0609141099068843b06bc10e82eb045609b4122c2451f3109b61ea9551070508ae7cc821d057a0ae415790cf1e664274a1f903e843b41a410e82311d06084e7cc8025011604fc1168212843b41a47cc8025011604fc0d783d51d065544109cc291fcd06be109822b035e0c6c19892f124e2433a0d7c257035e0f748348213035e14c47f3821d004a26cc11592bd0ce2432c9ba8efb030616d422188aa848b0ae4157909d219e40fc2c2839711b508ae03f8215004a43347cc857f1d0600b40f087850eb6507485f42139f3208ac136803d04ae02bc122906900ea125c109426d84ae06be8348025219a42fc7cc8e83009e06ba12bc08b219d08ae7cc93a11da21d3c11580250836105412e947909d2095c11282171d063f9c67e89ce84af009486693a104ca42fcb4d877d0f0a1e243ad93b91fce33f485f89cf284a3a0a115cf9920d2088c76890bf04ae3a0c02780cd0456463212bc2571f3241a4111826d0a2a4e84012841b082a097469c8bb507ba5d4c21390ca84db3e64834874f1da242fc1118265045607843be87850f121d6c9dc8fe7045e3a0c02780cd0c7d095e9d0944f004a106c20a825d176251e428c90d6845715fc1154249844a5172122d14520d108ae01290cc84270abc81f41f591724e0c8e84171952e0ddc0b841f186761d5a0d9c4951f45064e0c98b5718da064c5e441ab80ae020423b9090834f08f45bd419f83ba2bfc9cb89110b720b7c882419988de433a0c6cd33092a25ea0c2c8fd0e7d0526323827882831c1c38b410f8c2e454207ccba105e62fc2077c5b90116008c04480151af10366207810f01dd029e32482790e35022e07c889101b21a540388585011657cc44882310e22290c01180a7123a58849cd91bf02ce4dac44640a78d2a01c42c2808b2be6059c44880230d2a01c42c2808b2be608c407c86e1257e290c68f863b0c72077c30c935d26d64e6c187870324ee029c2c5408b8d2a194407c8695011503e62c2869503be008c0a0891d26464d7407c814882d303b424085590b9e12cc88e8bdf25d22ee20aac00b0201052605091bf02520f7c446802508361044219808c81f3008c34a81410ca2563c48e81df0b0a4c8c9ae86530c6e01c489e830f014246fc521802505d60f3c02385fb080226ec07c80a702920c847f8910313f63eda0a4ca5b0292120490f8558814f0d1c52383cd014d052652d80ed090215642e784b32449))))) (q (q (q (ReplayFast.packedGroup 6 0x25f40118f408107029401580f5057e4a64041808b20bd029627c802b0bfe188c7dd898502565a0c0528eec8257084c06dc12907ba1b7c4c840a5890a1f4201cc5ff04c600ae01580ef1f7a00ac077817501b617fc1688479043a54543c287650072099c0b18219014900e601580ef00724422015c12b00560ba4015812b04a200e4311823905860b146478e58858b00ec31185c71efe21e423f8e9b00463a52161ce97058a406a11cc3dd005604ac128806d0a6200ec3118cd12356171c10b8fce825700ac12880390bfe188c7dd8fb91ece15f42e39175106a1f1411c82d91dda04ac7db847f1b3908e62ff8fbb0afa050641f8e3c8057065402c83db058600ac7de808b027500ae2ff819507b601640158587043a5acc128840105a63d1474c82b720a608e423c81410da508e62ff82d3203a43bc2e485b903c21df48a783870b2e08e44df42d38c4615fc4d082d2858b171c43c42c387ae0652133c0590b7d00e616282510586099c01c85ff0c460b7c74c8e2d1cb20ef402c42df858a0b0c112840b23560652162c2c3007217fc31180db01de0b440198479032a087402c81e11e8a1e04419917907fa3cf2161c2c500723bb402c85ff1f76099c1288f670b8e188c4b68e3c84cf00e42ff862302ea0f6c128819505863eec7768f67025610140368fad0a62099c3ee42c382ea0f6c0ca82510072101416182e907b6065401d82de858717fc1ed81950c464074781901702560dc403685311f9d00e6161817507b609440ca82d905d200e480f808b057a402a174c5ff2216022c8a1908680730f6c01c42df8c4635f216cc3db1ece17fc7dd80398b8e065401c862319a10b0e07a85ff0c460b0c128802b081610140ca82d91f763d9466842d985b23a6c04582bd00610b666478194858703bc2ff862305b2065410e83fd05850b6607782d11f790b4e8bc866d202d0b460ba80ef191e3a6a0bac3db032a17fc077813f0e9e0eac3e38787058a05d4298889b1fe90b160778fbc82eb18542ff887f0b6a16e40ba83a507ae0f6c1e7821d2636098c00a89b31ab60d0c17584ab0c4a387c93441758bfe05d439a918882eb18542ff887f2d6626cc12e841b10ee08fc13182c507a600546ad8175019205ec22b4175820a05d2162c5ff020a097411f887f274205d60ab90d681df16140ef85ff04ba098c16280ef0c761b4c2ec85a081df022c2f885b9004600542ff89b301de35e40ba8602858b17fc13183db0b6a54e206dcedb01b6022c76440db9d6e450c76d80db1d5e3adc04582bd1d91036e76880591d9e3b6c06d8ec105663ada15dc6a512b90ad605095dc856334f454442a996562c7c22289f884232adc56a41a985620aec04082bf056a3dba0cfd44906d903060208123024a011c0ea81db035a06a40a496f503be067c2c694ad24b611c48df852b01821adc1a0823d0ee903060238101003e46fca5683a503be16942dd83cf179e468c0128e310182100421d83690551030620b825d018253b20cfc041024e04940ea81a902925bd40ef89030b0e169401289c5008e11c4279839f295a0ba2020c04105a204a40238315004a067c92d8149074a077c04585870b4a271416282d304210b1602083cf062a0c4c16242d381425bd44f0838d06d22924466850d19263ffa168c3db099a00940a481df076626e449d424386ea0d52020c2d1099a090c09d8041027a05240ef8d3d066a2b6a168c4cd048604ec020813d03be34f456d840107fe26da162d3a10635090e121804701562332121c4cd07b648320cfc19f099a090a156c6e5065e1baa121d325048618ec1ed92f48487090c9928149062a0c4c8c9860104bd090e1ed813a8423016499541d7a37e47920c2c0a1024a31e20b0c5cb04ba090ca1e4149855a1a6c34c85870d160f6c18a830d0626077c2da85a50292058439f871b0d6a061400b82110636007c007890c830b49cc0ef83b303ae14920b0c3b3055a1a6c1ed81490b6a0c54186831303be06140ea893b02c21c5418d418587fa0ab434d83db02924afc1e7831f0b6a1a64939808b062a0c4c012843b030a11b4205825f063622d416294e6830b0ab41ed869b02920f3c95f843b0b6a1a64939808b062a0c4c012840b030a097c45a8253058a3b6c23c945f1d350b161b489e101f60ee20c2c5b50626227a0a4c5a5079e0ab434d869924e6161c045868b03be011c050812508e252b408091bf07fa233435d8a792b7614940c286a902910ab60ef84cd0b6a161c1e785a507b602acb56831f0276478420583fd058a1a7448182ad24b6322c2368f30858b508c63a84f728e10ab61e784cd07b6483409d858707fa10ec8f085b50b761694b5680ab074a077c2388bcf237e13dc1088525036238c41b442a980b244a2153d71f12bd068e33081a284a7186c7e4424f848a06cc112824f1d190916122813304a5095e1f483d10319094e12b849504a63ff212bcfeb04a71b8c0c64245842e0912127c4951d4509167c581b30266087c72241b383663f22113c7172375079e5a1859a838b1d3447f81c481b7011c06d41b1832a016410e8169008e14b4072967a82d3009485883db1cfa3e34016857f03c21e143ad83cf283a4292033c067032a0164012816903621b0402e858d0d7a195431d892e836300940b483db1cfa06c44c489850afe089c02783cf2149) (q (ReplayFast.packedGroup 6 0x25492682e6818716b402e833b03220cbc1e992be8133154c2dc805d0b6a184c03d85ad07ba1b7c1ea92432e8e0b4c6b383f10676025618b829f05b101f61ed83d700ba4afc1e7924280bb01742ff85b50a921d0439a874300fa025405086ff0c26006c23d80e301ce03943288953067a2a5c0938651081613bc1cf90ba80bb17fc2da85490e821cd404a80a10dfe184c00d847b01ce0394923865112a60c4402e833a812b0284294407d801603842a487430e6a1bfc309801b0652030cb8786130036152437f87350e8616e40708329003e37bc1699551018601f404c8095155a083c04443298142125c01380e32c9d03862ff85490e6a028403e874104a2016c107924680fb15242da86130036046c09285b900160ca407080e5019201f4665420f87b60f3c2ae40e181c20ca2093c5ad06760cbc1f8921081ef1a6c02a405b87ae0f7409680890142049c00585970b7246fc08088cd03d2083c06486dd19fa016a054ca6f015219c4536872701ee213451283830cc219f2160c1db061e01fc8d640a9858229a45378387147e29bc39580f7109a28941c180a8858328fc51281d906da0d0c53781d913da072c49187b70ee21ed43cc81dd0706198452a865101f64e4c66d85bf0582298c2598293034e2974005889718f103de512838314de0d0c3dc80f7147e59fc3dd81cb14d207644f640f78ee64d44534836506b227b451780f714a90e1e25b8a5487070bc45374355850e30520bdd0d702f60d521c0c5cf149d073e0e789e6806f12ec22c803686f7064c29e88671aaa1a021bac3651a110dc65138bc929ae2f020efc1df159d029e0ef80a6835f077c0d741c583be07121b7c1df197d0d760ef85508693077c915434583be15ea058c1df016107ce0ef81f2867f077c35d433b83be1d52197c1df075d0ca60ef86f2864b077c29b410983be0422190c1df15cd079e0ef81e6829b077c0a6431d83be15da189c1df093106460ef81908623077c4e6430383be2d4a180c1df09a10be60ef897485e7077c98342ef83be2872174c1df13850b9e0ef8eba85bf077c21a42d983be2eca169c1df15350b460ef935c859b077c5ee42c583be13da161c1df0b310afe0ef8cec857b077c80242b183be129a136c1df15e9099e0ef8ac28477077c45d423983be260a110c1df1679086e0ef86b68427077c4ea41eb83be24ca0dcc1df127506ae0ef864a82bb077c35a40c783be2392013c1df004d029610d8ea680e3039c194403d9c6a00f4733808b1d0100f601e91431cf500f6740808b1cce00f4031c2bd03c900f671a8587055e39840f58e80804300f47fb8020807b018c01e8735014a1b3c2b881ab0b0a1b842ff81b904b601d46674063814a06ac0388023081616e48d980888043029428e80210b724e6c05287350d7a17fc202840b0a2e02d4057915f263218bc0dc80c72cd608840ae85ff136616e40ef85ad0b6a1d545d9838b00c652b414f8027009637342ff885f188233c4109415d83be268c4e7812f02ba00642d6889c844317fc4d9802b0b72022447883d50b6a0f74b1f8aff00ae09646178182842717fc31191ab08b226fc72a8e8b218e178a106c2f905f614520d5c02300e20052052c7350bfe46242dc85ff0e6a077c47586e9230201c4192802b0b4616b42da80230a9226cc31781b92e36582c18881ab014a015a0d5c6390046077c9ae8a5b0ce224640c141758cbe12cc66d4163a5024bca0a0c07f01f303e40a085b5014905060ea80a1027f042c6b040f983aa0284ae981df00ea01ec07c88ff00560f7469e879700ae02dc2da896b00f2250c00f91dd0a46146423d8a5b08d624640d5835f18ad04ae5f98a3f088a305207cc4c3014201d415840ef81f20bdc17f8b9281b7300c51a844517d102963388afe81071cd4166405d8bfe469201cc41f1b4900ae0158083014900ae01580db007100ae0418039005617fc2dc96b3136617c42c8805d0b2e083416a932a810700e404585f10116008c00a80390a62264202ec87700c100e601c808300ba0296015929881070f6c02e808b06f500e60ca91ab0bfe3eec0ca805d0072188c7de80ef00463ee47768fb7080a120c7e9812a80bb00ac2ff826302c6020c2ff80a5004604fc1ee819500ba20d441b87c50f0e355c0a0405d805617fc3118ccd0bce017420290f082c717fc04181630329029604181950bfe02940b1d1ab1f75029604181950afa0294202802b0bfe188c09585c5199a20d441b87c50f0e355c0ba92a502c505d60a0819482c73edc0ca862307aa04a4ba380151b3a268c23a8fb51e96231a095d1ab1f590296041819500725d6a041c0390bfe0f6c20583cf1f72441c74b90e10afe339201cc02b0bfe16e40ef84f90072020c0ca821d07ae08ec6e5812a810713e401585ff0c46020c0528163011601744be93e92d061f447dd416382ea00ac041803909f217fc2dc80232d66372c6e0812b816e1bb2052c083074a00e427c802b0bfe16e40ef8043014a35cc09580230b0a5acc12d92a50822372c00a8dc10bb6060c136940d016e259c6c79423261e37f49e9838105cd04ae0ba80a589f217fc015808b0dd616e405080830dda07749734083814a020c0b1812b02520882095c12b010505d6015972082c7022c095c0db0be1020e04180a5007600ac2ff862303ca3d1436087d108fe) (ReplayFast.packedGroup 6 0x46c09186910b6e01040ad827b0236048c348800d04fa28f432f939b1a920d7c51382fd0d4a0d0c0ec817d016e1b1c27c82b5060d056e091939b02361a440208343001a4b940c18165050e0f146a482fd02b5059608d81230d220d7c9728183273600345048a17140e28542b58a0a8247046c0208343001a048c143827d02ca19c41b08a87078a2d5c0a281912af6282a0b2c041024609f4143811b001a05943388b6e82cb046c338816482f3212c42d86ef23f105961a180410236048c1438d4905fa09f4ae9818302b7303c5054115822a104c0be82fd02f104562ff815b095e045471883d513664dd20adc2fd2bfa015c25f81828247046c020800d0246059450a817b02b60d640068a1505fa285c50481cb0e3e588c3db8827001a285450b95d314221d7c6e6415b942e056c1b6417b8082003450a82fd02360d0c33883611412281c3959623028a1ed4423818f1b9a55ec0bd8a112db6104a0c7ca1505fa19c4504872b2c461ec43d28361140e00842ff8343140a0a540cc4165808209ec0b2818f06b20d8451f4199a5820c8a0c7c00d0236010413d818f02460d0c338836d144e05146e6957b03234f340c14165808209ec08d800d02ca063e3388a3c82f357f40bc417d896a05e20bdd4c702f3574c0c141658082048c08d867105fa574c0c195fd096e4b1a091c11b0082276413d86710349046e020831b06ca0d9c1ac86210236048c4ec827f13d1048e006891f0636056c13f8a2d1aaa28841828a2d0722326c532812314b1056e5038d55140a0c141c88c9b14222834091c4b51291046e006891f0e3e0a2c13e8ca503922d743a4801c8083046c091831b02da0d9402041238236003428a867102924e6c1af81d9024e048c0c1815b13ea15ac6e6415b8ce2046c0a4939b024e0d7c09186a5001a14540ec8183068624946e6414994e229dc14089d68237046c338811b0bfe057c6e680fb029234449e6800d024e0f940ee800b18f105266e680fb001a145408d834303061ca425b85092476566441089f50eda05bc068802a824f2c7457882811405048e5808ae1050227ca08dc00d06360d9c1ac829b0c420c14006850102da0c6c1c88c9b2d5250bc2658948801b16d40068330808329c414289d6801b00342da818e801b0034045944f0b6a046c2668041001a097c075c02505d6093c3a980eb0331046e0059147001a0494006808b0d321334186811b232a049c89d812322c2242c385893503d60f242ca863d0a99049e2668041001a04a41ef4123a276165448593b704da4cc2020c00d061a16d402081dd03aa00341e7831f029203042c3808b0d320e9401293a10246087488494e7055a2e9447b4123a89e16d40458699004a0bac1b48051071a1694071930505120a1ca4082e914d903ae313816c81c303840b640c98a325ad2055d3a106d1029e15182a500324a2a006d44f0b6a029c5e8873301561334006890b0b5e0c92055c5b5014e2f44006890b0b4a06aa053c0a7001a1af405585850046032469e800b004a0ddc86b836d0a4e096a064c0ab0d7a029c0068271004a169c86b40ab8d7a029c0068d21099a1a74139823d06da338a053c5b501550036a278025019216c412e80eb016e16d42c285970d0e029c2d88023001a0db410d822704f20eec8f440eb819216c494685b50b0a165c34380a70d1a0034012800b01fa0db48df821b05f2468c104861903cd0326012815b04ba03ac00580fd015e46fc2cb80c9234608ac09340eb804a056c12e8123015e03aa091c15b0e66133409140eb8b2e0094006815b0726144412e836d065a03ac0d68275099a1a72075c51101d602d4465415b848207ac006825104d609042da8597004a158410980ab21ad00362da8025289e0d2c952825b0b623634435912d19c61994005800d092d049e33582e48247240c34e815b04e503b6b7289fc81c7038c51a828914b1038e143828b180903864eb828d14ed034e9cd89d8819309c413a820b0e2205f2061c02b0635026611e8bae812b025404c85bb011605943014099812a022c301863b0b0a008c01580e91a7a0c6c2ab89e52472347a04ac3db032a00ac78d83dd046211bc94c94e704be513c297835903860a92042c5b9004a2b642d98099012a16e456c8099045a1c5494682730b66230c13881b5004a097412d80b50e9a33e40458add196a02dc1a1823105d609942dd8215095e0f5c1e98037279602140288a4713c2471c1ce8cda810b06548d58fbb1ece02147d640998b722b6401285bb042a4cf404c83d707ba008c42f8931211234544e89072813302642dc8ad9004a16cc2dd807f02764834005820104e209d40ff87110e1612e4061864701ce02bc01340c38016150204cc5b915b24cf401285a90b6616ec03f813b241a4784050913304020b3431a86392c42096c8ee893106da456402b803114b603b42e780d30ab24474259861d17bd0256045822d04ba09c40d681bb016a2b74673407d811608b4a69827280bb16b42dc85ff0986005408a805d00fa0224238817880fb130c03a83d502465d4cb1f82df05da0c84123826680bb130c2ff813b07aa236200dc0990b72017400d8af90275006e18180990aa617fc2dc85b50c26006c18b810b00fa4adc1488fd92632032402a83d304a205ea03ec07d0132030c2b785ad0aa616e402e85b50c26))) (q (ReplayFast.packedGroup 6 0x14941ef85a30b5a12842308093011e02d4013406180864afc0bc83df2ba6005404585ff10be16d42d6801b005616e420880df0552024424581852aa24a3c1288060830b0b3c5ec8d05074e14ec39b409181222234930846d003237641fa82d8808705e41ef81b5002a16d42d1801b0b720e2c021808d1e9206148dc80e722cd06d600b801482f3005400b840107ae3bec02285a30b5a00842058179073e08840eb823882f3102c00a808b07ae16e42da8efb079e0e2c9bc911714b6005404581791d4900562dc8005036a008c00a41b58b72001400a805b0b7200144b78631251d021e043912c835f01cc54341a5982630fc51e41a38346291a0ccc149022d02ae0188199034a02ac0d5c5b907ba03c600a8004815701fc0129071032a02ac006800507aa189c12e81c3274200745d88bb507ba49ec7fd40ab832a02bc1ea800d000a02ac9d083dd00ea077c4c98a4700ae468c07881a2834b0664018807f2ba600349e681c324f641ca0d1c3cd068d067e2c69395225106661ed803083230994002418f83d201b20c4c08b07d1060e380962082fb277c553844508922a8400d8aa882f716ec00640ff81fe28da0b9cd510019059e3948172812717fc049401f803e33e2076c9f701d905961a782ba80b717fc02d415d89860b020adc6af08c900462c280108093157c0244157801a5042079c0f31d4d053e2ff89b2829717fcb59413d804a491a09ac025170104ce1a785ee82430284684410b86860a62075c01f091d024e0ae86c280db183c73c404b8cea07ca024c56f065d005e00b83150019005e04581d90142005c03f813307aa0f6c002809500da4e840758346802f0bac0ec802503aa02846488017062e3424002810b095e0f5c1e993a1009200ac02a8343016e0d7c20d841509f2251c0258093284e138c0df409389f24e6c04582eb2c024ecc1c482251881012e3d482a923425caa024c0050116009467a81c304be024c901960110be012462081c5044a012c4df4093804a007c0ab4017a736022c0ec802501420c2411685b90b6616a43a3801702420f5c1e980490126007c0a5813506f64dac0c441358f1e0d7c0b38894812707643a380a10126059c1bd813506be158a049c1d50d62071200bc5b901424e6c01281d5027a0f648f282430126041c5d6837b002e2df20a4c0a10275050603f92650f22041c0aa41278046144208dc3730345045e1ce88bf039e12b208ac46d188103fe22a8a34818b1bf47e4405d858a1492020d2a50455003e006805d24e201740078005047a003402081c3290d0106002800f047a29fc02e816d0082094412a90bd0c4e4a62043c86b19c6002c378849680bb003c020825104aa001403080150046016c4354041800a01042ff887f21ad0106002800f047a00340b68041004a49c40e1948700ba025410c405d8156053c1b44041800a08f411a89fd13ae280c15389f2802f0ecc926400f802e17fc12e8005002e4a3c06281ad23a618542ff800f1ba614cc12d80b51196067a00bc005251a00341b4802504ba005c0068651000a4a343c94017881619443769108801f009400280170e2a007c00788d5015e22d2002c0ff00820c6c8ea800d123e017402982eb010e00140b696a9050a275c58689f8800b003402980ff00820c6c8ea891f00ba0bac043827f04fa29944f48b0d0009009e1e3823b148a009a07fc0530082003402a405d80821842029c041010e017413e828502da35cc2ff80ff09824a9412d8117024e00342d185ad091e0c7408a886b225a06bc115833715fe47fc02983e32d2a022208ac023297e0d7419e40ff8082021c02e827d050a05b42ff825b254a59ac043805d0502010413e828502da35cc00d8b0f018636d4222818280bb01049eb831b0bfe0454006805d07aa574c29883dd136622ac95e80dd00ad017608a831b022e049c006851513ea010402e80232a41017608d809f022a0c6c08b8127001a03fc0a4920f2ba604ec0c1846701ea05bc3b6805d1042132c7ba40ff808203fa08dc31b0bfe010413141178bfe010408d4115810e010413d8115109217fc08b811b147d045e08a88490082045c0a0814c822f021c13d800d022a28f4424811702fa01742db41178d7a021c13d8115001a28f408b81831b7e12b40ad84c30b6e0aac6e6415b810e09ec08a800d147a0bf402b4117822a574c424411580824f5a043c041001a045c0438115142a05946b98a0905fe35cc50485ff04c6008450b83531bd63de429882171fad04560438041001a056c00683c5022e05ec14380870bfe010402a82631c6200840a08d49022a2a1a0bdc087022e0104006853102b60f140b2817905fa00c60188e7882f303540154165801a010402a808682b701546b9411b8042098a043c11700820c6c8ea8087277a2842043c00d123e0c6c02093d7026e4bc41758025060a188408d8a1313b228140e683570a16198404392710c4e42f208dc31b00824bc431093d7060a0bac006891f022e0a2c0e88b552a86007208bc041001a14544f7811b15d6045c338816d08924f5c09b92f105d629c431092df06ae142c4138178822f046c57589ef0636045c061412389860b0a08dc04123aa574c18d4117888a006c5724041801a010408d81230d224e6c1af815b04f609f46a48a27147a355450c81650986045a0b2c04102b6) (q (ReplayFast.packedGroup 6 0xa720ebc0150efd073e00a930480a3005402841cb802a078a0e2c0150a79070e00a9034838300549dd41bf802a49c20ddc01513c106e600a81c2836b00541a341ab802a097a0d2c01506d1055e00a81568337005467a418f802a1a020c5c01518f5062600a81c0830b005456c417d802a59d20bcc01510cd05de00a895a82eb0054523414f802a48e20a5c015145904d600a8b6c825f00545ba412d802a2962095c01514c9047e00a8a3a820b00544f440fd802a2aa207cc015173503de00a8c1681e3005460840eb802a302a070c0151719037e00a8a6a81b700545ae40d9802a2e1a06bc015151d030600a8b54817b005460240bb802a3062053c015171d024e00a8b8281231d2c02493a10a8e03aa047c0150bed0226ae780688107022c1b3836b04a20054006825f000a016c18b8f4902a646fc073812d011a09342ce826f15a2478c1d0406985aa029a017c5c7005d01860ee81b880b7005412f85bf01f600e601c80150ced00e600a80e08057005414e894b18f5004e3a580e7067d001e1e980132742001a009c02b000f005400985b30b7600941eb8007082a002c082826304ba0c040969127013618343bf81f08057004c2dd8025000e002c0968233097209743208cfd0179004e00383d3000a4e8400a802507ae106c131818b001607a4096825d1762105469c800d000a008c8df90d7130e004c1b4908904323712003c3d307ae008c003802b00b63ef43138fa300c238e401c8e3a80c300bc2e28fb280b700941eb802310be0f4c02d80830016323c096818e805700941eb802310be0f4c015805b012246ac8a18225025a00c2015c3d70046217c1e980891f75001e003825107ae0094011885f07a601a401580931f9900ae011840507ae217c1e9802b011e018464791350079018622e8060811f189c1e983d70046179c41a87c527ea020a015c62710be023c41a87c500563e8a047cfcb13163e4a034c0231f7a016e1eb8195235604b42f84007800e002c011812d03d2061a003c00b07ae0094011885f07a6016c202812d03d201a4003869f191e450c01840078c4e3d942f288310f92001c7ca8f63285a3e5a003c627005e334471c8e3b083e001a034c85f011e3e847218fa91ed63e247d880d5009e08a420f8068811f02448a1909a80b70f5c012802310be0f4c02d808f0127024464780f281233a2c33790c2811f0f5c012802310be0f4c044cfa11c8632347d4405b804a0f5c07e80890992016a044c62707ae008c42f8089007646ac6be85cc81130f4c1eb802301073a3433790c480c33a2433790c0803b005400e405b802a189c011885f00b638dc7cf80d513d22994284801c80b7189c01587c1106645d47b6402b907e3912013c2b30145008600a80c08037167c4368858802b005400d833b029e214433880890bfe220a00dc021003600542ff856f004e0f6c03a811f00f604bc20a82bf0df2035c0304027804e15bc010808b011e020c02d85ad01260f3c16f80892ba619c408b82eb0b6a00ac00d801518ea0d0c05d8e1f012228e452b94cd14cd02ee013856f0042022c047808300b616b404983cf05be19c4ae985b50056006c05d924b034902ee01085b9012616b4047808b0106016c1e795d30b6a15bc16f809d8c4a0a1c52d40278ade0084045808f0106016c2d68093079e0b7c04495d30ce20bac2da802b003616e401340938042022c047808300b615bc33882eb2ba616d42d680890056006c00a85b90bfe105420d83df026a13a4168888d126a04940c480278f522afc689802709c2562c52d89190f6a3114423865f1bb9016e04495d3004219c408b808b05d616d4015801b002a16e42ff84af00b603dc1eb84c3004e0d0c20d81352c022eac04880cf1472295c0ba8a66811f006c00a85ff011e51e412e408faba6022400a85b90bfe105c29293190009008601085b907ae03c2010c02100b60f744b780230ce217fc00a84152ba616d42d185ad011200ac00d85b9011e47649478735176a48844a9809301b25804114800e812717fc00a801b0042016c1ee896f011e4a3c5da91d90e6a008c25786712ba6022401585b91962009a047c5b9000902262dc8089011e03e41eb814881130224047c671002d02262dc80f9011202ec24f40838bfe020a030c9a3139d01762108fcc80ab25fc4bd40438cce00f200cc333015500562da801903560052010c5b901e1006600a85b91226008402a8671002e077c128814b1be20e2a00ac6710b6a006c015801501160bac010809f0b7205e40da95d3022e0064257805b01ee0f4c2618343004e024402e84f9080a0184021808f05d6024408b809302fa06945f695b10cbe33bc90085bf109611f43b88803264e126a049c2eb02ea210410887b70ee2066a030cb35162e05d428a405d85d600ac2dc80270122045c0458061166a2c5c02e8b4880c30bac01380610123045c04885d70a0e46840d24091825658ec04e406185d6009c0218061011f0d545344061822e022cb2a805d85d605d49b282108087036c021828714ad010e8d0850702ed009e15487a9050e309a00cd5d3036a00540bc85a30b5a006c01580210b720f7c02191e50032062465e82a9004e0dbc1cf8d04804f101402e401982f20f7c00a85b50b5a006c2dc8027111a49842368019240615bc16c4027836a0084ae9817900c2) (ReplayFast.packedGroup 6 0x3747d5804f0b7e028c15b8ebd1ebe092c10f8fb323be0ff468140dd8c4e037c012825d04c604444b0812d003a094c259857f0cde43a203ac0752e4102fe0538353026902f61108e3701770abc731406d90be01b42b28243237a061a05cc287051a05b203dc0a1228d01e63288e2080eb016478d4015841a000e006800301ba055c00a8a3300ea141c2848a3f2736277a03ac075017228c43048a33096e220444280790e5a03ac0818823103e20943fc88470fc2202c41e82270c52286403d84cf017a02ec51a40bd8fc21824261937922ce0ed4229842f085202fc2e283eb0f921f6441880bd1a02178432d865d0ab502f68a6848680f700145198079146e02ec51a84c326f2459c1da83d508a6191403d95e316fe08240ad8a3e81770bf467740b9946612dc075824d0172030c1da8a35254228dc07f84fb0341005600a807481730efc12640118022053a03dc12113bd01d600180f702fa03c408f80eb003a03bc07e80bd01f202ec28380a103aa0d44261810d00ca01ec03a813906260bac05c8343181d03e6077939b01f902f607780fd273603dc05e865f01de03f400e800301e2047c0e880bb289a02840ea82eb02ee04fcb5b40ef803a000c07b817d01e203ac03c8509023e12dc7018823108e1fe40e882fd01f64484244867f017a114c32c962081d7000c03c805101d6047c07880f703a205f407780fd05fa007425b85e90a12208c0b38847017a19fc1df86592c7d03be07580f7000603c400e811f03a212dc9cd80bb2b52208c423805100f20bf41d4823501f2065c05e40eb81d6112451e80ef146612dc58689df0d0a02dc4228839273628fc2eb81c701425c4c51386a5069a22ba077c0eb089228f417e807881d7000c06ec1cf00f103264bf95aa80074f34001811f01760df407586a3003a076493b80fd0e3a03ba001c07902a2000c44b94d901ba076493b96ad0e060a2c06440ef83920962064c721146a28dc51e89df0cbe12cc064884281bb28cc00ac28b00f1000e26493cd00f2000c00681570516005451984b3269e144c0dc927b01fe11a48884003a9ee0544390800306fa5ab46068a3d15561a8c0e481471e9e2ff2001c07900060df41458a36800753dc0a88003154203740778b7f08a6060c93b40ef9726198433c807901de05443908965101d0376001815129ee2a84282814722ce114c943880b10a6133c5f3830b02ca47b45e083430225000e0a886a3099e53dc39093cd00f21824002828b0006202c3d78853023628648b38a330c8a042c8f64003a9ee277c0a886a30cf21c845bf845322ce286406e83730cc2000a0a8d3cd03ed032622a84b30ffa202c7f78863076a0f8421c407980f22c5c0ec8a7700f22c5c9e68b1d13ea05b40a88b151622057c0648b0f034e2c4c25e82a124ee04341da870104be12a20d3c16d02a22c5403c8b171622057c0648b0f0c124f3458e82550e4e197c25995f50992378a064c079162e030c9e68b1d0d46032412a824d112e10f41da8b1307c2115425984d882bf095403c8b17279a2c745888151162a05b439389f5088e2c3c44b8b130cbe4a44259820a82a301e41be8b16819313e403c934f162d01e603c84f901922c7428584fd14ee0fdc58a40c980f258949cd8a7680f3057c53b939b02be29dc05089f502da01e41f081f5161e2c740af8a7723a2207c40588231002069c1a1844904aa03241268b15077e08ec5884079963a057c53b816d13ea474440f880b104620040d3834304aa054458a8261016e4dfc03c8b1106a208ee11d8b1284c3057c0508a7682a3057c53b81a70686009405b815082bf069c0af82dd034e0d0c012826104b5069e0d3802513ea095412d82611602099c9cd8b1d0d4a24945884267834e009412d8261160205b44fa8a77028a589494d809f18e909864fa816d047a0a1457141a782da27d4224853904c20d7c1b08a77163a4f6c58a8005001e069a130cb0102da27d4130939b163a1a949bb8b1084c32c0412a8a77028a55ec588425f88a6139212cc1471e9d09560068514849b4e84061414b81be55f40a5424781f60f92121c69f1f45017602e909a84833104248922880930fbc1df80492e2a1184180423b8cbe12cc18c423985e2135a11ac65f096654f2114c3591985089e33082f70d05065e261969082a314640a8819709e211c420c4221803200c208ec0af0239082eaff880e8033082c1ee822100ca02ac22082151a7a006467b87c70f0e089c1148585045700348fa80048453226c7ef42278032088403280ab07ba082c2208215012a0ce41ea83a5086e4e840da4221841600947c4801904360252105c3dd004a082c03280ab00323e24038908f19ee1ef43f780a100ae222c81794c507aa41e210dc6270039082e1ee8019043601fc10582588437006401f81e9003a189c0c3401980ca02ac1d283dd00ae006410d80712589086e03283dd003200fc055805708ea0e940f4807114fa3e0c03f902b0566418400691dc84270ce40da4211815e0982003c3dd000d083e00b81488417357ca27807f037d038e0028715047e082a00ac01501c5082600a837083ff00545214193802a064a0b8c01502e104c600a813082db00540b641a3802a068a0fec015072907ce00a81fc83e300543ba41eb802a0a3a0f3c015070106f600a81bc83c700540f841df802a)))) (q (q (ReplayFast.packedGroup 6 0x124a7b80fb150d01262648033805200cc0248343009605ec5b7806b06d60d84543805700e5012ea278054809300cc02586bd0091012e0198029000a017c504813516e205ec0258a0b096e5b3c411884704722d44184804f068a4cb202fc005064e0156019805f00e900ce0148b6b006608a40024029805201b4397837f00aa4f3403b82fb051a07140ef96230f6620e4326837d141d01de0bd837f02f101d65c4804b00d5015603a806d02f60a3402a407586fe0612014c17b03b200a49cd806b171500a60ec817b06fe00a40c2406d941601b405393cd01b201d406b961702f6038203ac06d2736029a036c00500ea030435e806d00d6222406c406d8d7a5ab40364075800a16ec07082f50d7a01ac06c81d901ae562c3da88470cc23772036c0d9009301ac2dd80048067513c024803300d701ac0364033800a01cc967871d25ba04dc0248b8b14222a340e4803280e7064c0398b5f00ea01ac5ad92dd000901d606d807316be281c9e68b5b00be0a345ab4073a89e064a036c0291721012e02a80e10092012a035c05f00aa00a45b8828d014d017e0148049026e2a4c002822916c20c3c9eb834300af55f450540558052285450b8a0b00922824b0b80d2809300141b38cc2805300a450a80571412012474287b7104e015202bc0490e46001409b89d9045200cc5034049839a074c4ec8137141100a6024813700520384025c28d16dd00a602481370052012435e8539000a04d402b80bf05f6012c97f4057800a035406880b700fe01e2014c04903a20014224802900ae0754050807f1a5630b40c74057826e012202ac75f1415012e257835b031101260248a9103a2012c50580050a0e463c32f815d1515012e53d80d68093142c0e88723000a01240258cc306b2036c93f80d10265012e024850b23a250bc410883906ae142c39186c50dea0014025822916bd012e4328a0a80930d5c28581d10a7205e40248135089247440b188230dea211c0e18d00809305e42858539000a0a3417d959928c20e640c48093009211240254051842a0012027d18b000e21aa025c445025d011e2b19193048100ce3a48a0a805312dc5054021804a052409d801307be165401085b3005200cc2b381a5000a002c718801124c244ec86b80af009500ce00983df0b2a00842b085b30b0a00a4906814902760efc1e1803306ce0d648ce94872346031471882e0806700149b5861f00220f02014d1c300d649940ac83cb00be4dac0f8402180260f7c2ca8025241a072c10a802124ca16ac96c92730796041c8ee870322a2101419c90f52a960b8c458839b131d008600983df039600a41e1802106020854012920d029204ec08e803323ba011c20a813d08621b6c454806c808f02d412882330c160922019c4110592106c218860b04a212341194029842a004c1ef8595004a04ec07a81490686159c0fe805102ea06ec0cc8057006259fc3db8771005213e429d841b04a20212010c013039608541ef8595027603d49068149068615bc10080210ace07f402881750376066402b80312cfe1edc3b880290a760612014c16b02de050c067802912a900861f8810e802700cc00983d707b600848fb920d03f6076c65c4021806616ec010801307ae0f3c1ed83a5029248340fd804700b211c4ba9804f00aa015c0d181e9274210fc2f9823280ab0f6c1eb8013006607ec0278021074a0164023920d0b7600941e7858703fa04c415e80770876182c04d8534809f052445982ee808b025c0584033801a004c1eb858707b6053c906822a8043004c1ed803300421fea019c02504c6004c1eb83cf0b0e01142e18032808b011489681e910d500ce01292a5008a18cc1588651004a00cc12d8045279a100404881a303fa015a019c3a5033e01d2009c0250b0e0e940458013043a013c02a81ff0066098c0229299036205a4050817080670e9400980590066013c04583d7004a0f6c039807d29ce447c0b0407d816e00aa039c0330b0e01540ff804f0026022c1eb8025079e0f6c1d280a300e6011405b825106ee102c03e836c80e7016488294e70432044451e8a35096a01cc51c93cd21ad028e2c3805503fe00cc48583a5002601641a1804f01160bac1eb8025079e0f6c95f820f05be0c24138827729ce094411e86070e06435c93b94d309f20ff494a82cb0432299c5158a5f143e05f429f95be8067161c02a804f0026022c1eb83db074a030c00180a3257e00ca051c21d02da019c0d8828d1405015602786790b76055a027c17b061e0f5c8e183a50026087404583db0372013c02c837506ce003ca73404f8026022c94c911b265500ce0ff91f48027161c1e783d7011605ec0ff80330026011401283db08161004057804f022204241288562809f013c02a80c901aa16ac52d404f8c020ce40da92bf0875004e02284710142102c200833500260ac40f4808d237e032c2d58add034609449594033809e0f6c1e783d70116161c0bd81ff08e22ca4012803322325d4c52d93cd238653dc86b81c0806711c431380df003a028c5ec8edf00660e6c7e440a389665d4c09640339c423a8c7288e9f1d22391410b8663006615fc3e9404f87b60f3c1eb808b0b0e05ec0ff8b29004a013cad580f30222189c06f812d1d4612cc00e404f804a0974131804f11462584052911921da44541bc8fcc809f) (q (ReplayFast.packedGroup 6 0x24e0029536812309940e2408fa5a600a2044c0051f89021e56e8028810b0014620408384ca3472040c90b005101f69b5802880f709940c5407984ca062203bc265030901d6100802880e74e3c0144071a24a00a2036c277005101ae138802880d300147af4067800a3dea031c269005101860028f7880b300147c04057800a3e72028c0051f1101360028e3e808f00147b4403f800a385a01ec0051d7100ee0028fc6807308f401440318cae00a2016c2750051009e1038028801f00147da400d800a3e92004c005022a1442002c0250012009c028802d000e00fc0058005015e0d2400180b92356004c00780bd2cc200f2002c03f005a001c004802700a2028400580f502da003428a800504c609741a1823d047e0d24063803903e60774076814524a206aa016c027007e04ec0078126804f003c01f802d004e022c1128042804f00b4004800f007e00c4003808b03de07b4002800d044a085c7538e510bd60044009819b1d1a0eac3e08833007602bc05b8251251a009c4c38013001200fc43e4027844a07bc004800f007e000c1b6828916f60fec013403b80160974134817f040a435a018c02d0116003c01f82252b0500b6016800f011646ac0098180805b0024016808304a202dc00980310116001c42f806b235601a4a2e4031806255dc0188009001e00fc1b6946523ca4afc1a0870b04ea0012018c00f190900b600991ab007e022c7468ed721ba0e6c0ca4027a2ea45e472b4009842a009c0098009235600b41598da2805b003c81982b9204d00260138013042a011c012803b001209448d58013001e00fc01e802d017600c201ec00f20e20abc821402d802600b42bf81e10f0220cc02682af007a4022026c02d0afe07843c088330026003c801803d9a1617b40334009802600f415791ab007e32dc0078e6320863afcb4d80090f0900f62c2803f02f6078a004c7650eb6002475f403b804e085400991ab007a003c4829026804f0854007803f004a015c009808b045a009c0c0804310be3f9436c803b009a0a0a02bc025042a004c02b800701160184035805900c501ae01f8e8d27d250cc1714059804a004c045885f042a00b40f087850f8a20fc030805704a2022c0098025042a01ac20287cb00b101ae00390d910be00b40f087850fda436c03480590c4e5282034c0d500b1018e8d590dc80c3015c10a8013000e022c005803f00c23a349f4807b05c5018610a80250026022c42f91ab007e32dc0f087850eca1d6c76b8009819a002202bc013001e00fc0458d33191e56aa023c00f2356090a01ec2af056e0202013c027001f004c031808b00c6015c0078061008e00f4032c02504b608f49bd9487061a06e201ec03f0922089401e4047808e018c0078068808f0184031802500ae09940078065008d0186031802500ae09940078215045a011c012825b047a0c249bd404790be00fc01b84911862078401e81e50efa1e143c487c51fca543402681f90c9e0b1c023806080d302840728f49036d018e02b800f007e013c01292a504b608f404394770275015e0028057001e018c0a9808b0612011a031c21500ae009401f808b10be08b49f480631d19018601193e91861015e02b800f0c21015e02b800480bf013c09d4057801e00fc02780250466165c02f863b192e0b5c76c804100ad017e007886b01ca0552027c4af0046013a02ac17b0371003e0a9800f0116015402bc03f02750156007839728c9003e02b806905d6003c8d58215049e01c416a9645234600744ab83850512000a007c06900da015402b803f249a017c05780b701060184007405f80be009442f822d00c501a602b803f0b121084b8e82250881015e02b806b042a01c416a806906b24dc2036c22500bd01ae02a8251004a217c01f803703c246ac3c0805f10660f4c0ca806b0cde01cc8614051807e0142035c03f1caa19bc809405580ae01ac8d58215044a01540364071844a01b601f82171ca101ae02b802510be017c6148feb045a0196006808e80c730a47f5405f807e3a3202bd71d007e46ac112858880a308941118030807f017c01f8057011601441ed806280a301b402b80710116001c01f805f00a2019411082b9055e01aa036c03f00be01b404581a880af00fc02f8d2f0ac500fe01f805f00ae01d4032808b044101d601f806d80be014424883db18620f74a0493e880bf004c02f812900a246ac036806504420abc0128051208601d41289003032a189c14b816d045e3f4203ac06d00ca0884460802502f654e202fc06d07ba01d4045805100bd01d603680650442450c03a406d807e01dc036839702e61942036c23107aa00149d0806c80ef01941108421072e22da01fc03f03d101d60328939015501ce313866c80db0f7404a83d504ae084a035d0390e2640da031c06501560ae4157903280bf06349f48d3280af0ae40314055804a0222028c21504460194110812900260f540458095048a012e00293a1042501269758028806702a44f589db1aaa2772014c03326a2282c0148a090066012c25794f7150e072402493cd16e24d3cb56851316de566c5b4404b806600a402493cd16e204d450480510096225c25e8b63088e3d0403383a521a5012e01480330a7206bc0148b67005200cc9e68b71000a4d3c444851316a22da4948844d0339012650580330052) (ReplayFast.packedGroup 5 0x1c0108059002a16cc906814901ea0d0c009809b272e07ac4988075051a15bc54a800d013e0944ab9802d015a1c44381870b06c24dec007940b23ba048c5d489110111003e37288df0c8d0036000817b0006001c0108059007e4e5a004c00102f6000c003802100b200540a481408007000400180230275000e0098001004a0174001800583f6130c004821b1e35000e000817b002a02d2000c0030002513c000808b00260014003800b03d200348ea8c75256602340508f49035a039c1c7830f012e1c0400e91eb0176296a006c0050016001c000808b00260d641b2836702020c1418780e7012e0074514828b0a2a2bdc5988d5516050016002808b0ac6000418781b903220124abc400580020c3c000836706ca0d640458013004a06e400682512af20012006c03f060a00ca002d5ab114634cca73802f0a41000600080038116004c1ee8129000a025411883d5009500060bd8025000200340458013000608b410a815310be010c0c08c1b00d1000e0c88001024a0c5c0058025001a4a940018c7504b6001c04580652566003c6ff82f30e0249dc04e400f804e018c450400d800202840bd80010016001c009808b001a01ec08080e7012d0036000800d0b6608b40058013004a022c03e80a7010e0db41288bb0801b06440068001062e002c0038013014a01f40a982f31bfe1c44039888c801b06440008011062e0b6c092800b000e004c01280b1015e006c1ef4001802e022c009805b045a0004006856325321324015807d011e02140da400d80b600040458563002608b4012800518ea16cc2dd82eb06124afc8f29193005602ac014807d00ea01b416882a30dce007c03780928003004c045805b042a08b42dd803707a612bc1a185b305d60c2426184c90056045c03e800105261274042801d03ce06d4396854525fe0034007882317fa2e545fa84932ae9000601288a32b560004a7380990c4e035405c40378026022c02d8215045a009400285b30b760bac18492bf23ca00048c9807b00fa0204036806b04260b44381832b04a200e40ee80b105460ab428b80b68003004c01b885f2b5634cc1d687c70eba348c000405b8116016a019c0331452091c05440bb8516189205bc1e7016e2a8c5fb8bfd17ea3f045e14093945200741468b78807f024c06a80d1007d02e6082814b025502de1a181e7003a4bfc94a828d09f208dc52d84630bbd00a638c802880cb01940144045808a00a2015c2650055006e00d802881330264014405384ca014a002c005036502d60028f8a8163435c01440aba90a00a2053c3770051029638a8028814709940ef409b84ca075a04bc0051161))) (q (ReplayFast.packedGroup 3 0x402a800303b621ec4b78d870a21000e0008003003205ec03f80148007000c000814d02f60094027805f18ea4a94005803503ba003410a8233001e0024101860b00820d8c8964009800205ec0048131226644a2007c01304420144033857d13a20162006c015037a0182004c001225a013c0bd80132326025c5d440038006001c07a8343000205ec00980250292008402c80150b6600240068045014601dc007809f04a255cc0488361194e01e4026803b00ae0e8c023400f800205ec0128003000e008402c80150b6600340228009042a004c12e840300f2013401d8057007a15f45ed400d801200040bd80250006) (q (ReplayFast.packedGroup 2 0x469c08c83590e0212ac10894870ec60bb40628625012e02ca002c005000205ec2e18002800b00240008233000a000c004800b000e0004967808300620d22004c005000e000c02a8009233a2e72004c0050016001c00080530006076c4c3920d23c20d248d3807101c50016000800900260094002805c8013) (ReplayFast.packedGroup 1 0x600141ee91c3000200641ea817b002600940ed8d5f00fe01540df80e927ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38152 : (runProg 6 (evenMask 217) (s38152,get4 s38152 0) p38152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h58 h72 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R Z7397 u58 58),(R u1 Z3 1)⟩,⟨Z950,(R Z4782 u72 72),Z950,Z950⟩,⟨(R u102 Z1957 102),Z5738,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2796 102),Z6676,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4005 u72 72),(R Z7667 u104 104),(R u1 Z195 1)⟩,⟨(R u24 Z1190 24),Z5070,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2149,Z5954,Z2149,Z2149⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6838 u58 58),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4326,(R Z7823 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1419 u12 12),Z5247,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2354,(R Z6174 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3249 127),Z7071,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z4634,Z710,Z710⟩,⟨(R u24 Z1617 24),Z5499,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2551 49),(R Z6468 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R (R Z7231 u82 82) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7482 u58 58),(R u65 Z30 65)⟩,⟨Z978,(R Z4835 u72 72),Z978,Z978⟩,⟨Z1980,(R Z5819 u106 106),Z1980,Z1980⟩,⟨Z2855,(R Z6730 u58 58),Z2855,Z2855⟩⟩,⟨⟨(R Z269 u38 38),(R Z4042 u72 72),Z7692,(R Z269 u38 38)⟩,⟨Z1280,Z5140,Z1280,Z1280⟩,⟨Z2229,Z6011,Z2229,Z2229⟩,⟨(R u63 Z3126 63),Z6876,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4440,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1467,Z5288,Z1467,Z1467⟩,⟨Z2390,(R Z6214 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R Z7117 u58 58),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4670 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5630,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2678 116),(R Z6532 u58 58),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3579,(R Z7255 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7592,(R u65 Z65 65)⟩,⟨(R u86 Z1053 86),(R (R Z4876 u72 72) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2029,Z5836,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z6760 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4166,Z7737,(R u79 Z340 79)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5175 u106 106),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u100 Z2276 100),Z6080,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3197,(R Z6964 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z618,(R Z4488 u106 106),Z618,Z618⟩,⟨Z1499,Z5305,Z1499,Z1499⟩,⟨Z2477,Z6275,Z2477,Z2477⟩,⟨(R u127 Z3298 127),(R Z7153 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4706,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1797 100),Z5655,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2701 49),Z6580,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3635,(R Z7279 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7637,(R u65 Z130 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4896 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2121,Z5855,Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6807,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4212,(R Z7778 u104 104),(R u65 Z434 65)⟩,⟨Z1388,Z5210,Z1388,Z1388⟩,⟨Z2321,Z6126,Z2321,Z2321⟩,⟨Z3222,(R Z7033 u58 58),Z3222,Z3222⟩⟩,⟨⟨Z688,Z4532,Z688,Z688⟩,⟨(R u86 Z1535 86),Z5453,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2527 113),Z6408,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,(R Z7190 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4760 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨Z2764,(R Z6632 u104 104),Z2764,Z2764⟩,⟨Z3680,(R Z7346 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3729,Z7424,(R u1 Z8 1)⟩,⟨Z961,(R Z4802 u72 72),Z961,Z961⟩,⟨(R u102 Z1967 102),Z5743,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2814 63),Z6694,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4018 u72 72),(R (R Z7672 u58 58) u104 104),(R u1 Z213 1)⟩,⟨(R u24 Z1200 24),(R Z5095 u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2159 u58 58),Z5978,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3100,Z6844,Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4348,(R (R Z7829 u58 58) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1428 76),Z5255,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2361,(R Z6188 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,Z4644,Z715,Z715⟩,⟨(R Z1653 u88 88),Z5504,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2572 113),Z6476,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3498,(R Z7236 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z7571 u104 104),(R u1 Z36 1)⟩,⟨(R u24 Z987 24),(R (R Z4842 u72 72) u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1998,Z5823,Z1998,Z1998⟩,⟨(R Z2880 u52 52),Z6737,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4122,Z7707,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1286 u90 90),Z5145,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2238,(R Z6026 u58 58),Z2238,Z2238⟩,⟨(R u127 Z3151 127),(R Z6884 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4452,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1471,(R Z5293 u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6226 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7121 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4678,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5636 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6540,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3593,(R Z7263 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3861,(R Z7604 u58 58),(R Z87 u82 82)⟩,⟨Z1063,(R Z4882 u72 72),Z1063,Z1063⟩,⟨Z2050,(R Z5842 u106 106),Z2050,Z2050⟩,⟨Z2992,Z6769,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z4174,(R Z7747 u58 58),(R u79 Z346 79)⟩,⟨Z1343,Z5179,Z1343,Z1343⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6098 u58 58),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R Z3202 u58 58),(R Z6975 u104 104),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z634 15),Z4496,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z5309,Z1504,Z1504⟩,⟨(R Z2502 u104 104),(R Z6292 u58 58),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),Z4716,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,Z5660,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z6597 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R (R Z7286 u58 58) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3886,(R Z7645 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨Z1167,(R Z4900 u72 72),Z1167,Z1167⟩,⟨(R Z2130 u106 106),Z5859,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6819,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R Z7790 u58 58),(R u65 Z446 65)⟩,⟨Z1393,Z5216,Z1393,Z1393⟩,⟨Z2330,(R Z6143 u104 104),Z2330,Z2330⟩,⟨Z3227,(R Z7042 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z693,Z4540,Z693,Z693⟩,⟨Z1542,Z5459,Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R Z6423 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7197 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4765 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),Z5726,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6636 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3690,Z7356,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7443 u58 58),(R u65 Z21 65)⟩,⟨Z967,(R Z4809 u72 72),Z967,Z967⟩,⟨(R (R u102 Z1971 102) u104 104),Z5747,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6710 u58 58),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4026 u72 72),(R Z7677 u58 58),(R u65 Z227 65)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z5100,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2203,Z5988,Z2203,Z2203⟩,⟨Z3110,(R Z6855 u58 58),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),Z4362,(R Z7836 u58 58),(R u79 Z551 79)⟩,⟨Z1438,(R Z5261 u106 106),Z1438,Z1438⟩,⟨(R Z2372 u38 38),(R Z6198 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3257 127),Z7107,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z719,(R Z4652 u106 106),Z719,Z719⟩,⟨(R Z1657 u88 88),Z5508,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6494,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3519,(R Z7244 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7577 u58 58),(R u1 Z40 1)⟩,⟨(R u116 Z1016 116),(R Z4851 u72 72),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2015,Z5827,Z2015,Z2015⟩,⟨Z2912,(R Z6748 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z290 86),Z4140,(R Z7716 u104 104),(R u86 Z290 86)⟩,⟨(R u26 Z1291 26),Z5167,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2243,(R Z6034 u82 82),Z2243,Z2243⟩,⟨(R u127 Z3162 127),(R Z6900 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4464,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1481,(R Z5297 u106 106),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6242,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7127 u58 58),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4688,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5640,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u116 Z2688 116),Z6552,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3614,(R Z7270 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R Z7614 u104 104),(R u1 Z104 1)⟩,⟨(R u86 Z1110 86),(R (R Z4886 u72 72) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5846 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6778 u58 58),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z369 24),Z4184,Z7754,(R u24 Z369 24)⟩,⟨Z1364,Z5186,Z1364,Z1364⟩,⟨Z2300,Z6106,Z2300,Z2300⟩,⟨Z3210,(R Z6994 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z648 79),Z4504,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1512 26),Z5432,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2509 49),Z6330,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7169 u58 58),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),Z4726,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1848 100),(R Z5689 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2733 113),Z6608,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3649,Z7322,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z3982 u72 72),Z7650,(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1176 u88 88),Z5058,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,Z5865,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6823,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4240,(R (R Z7802 u58 58) u104 104),(R u65 Z452 65)⟩,⟨(R u26 Z1398 26),Z5221,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2343,Z6152,Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R Z7048 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,Z4550,Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5463,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z6434,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R Z7216 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z887 u22 22),(R Z4771 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1900 102),Z5730,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u86 Z2783 86),(R (R Z6651 u58 58) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3699,(R Z7378 u104 104),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R Z7469 u104 104),(R u65 Z25 65)⟩,⟨Z972,(R Z4827 u72 72),Z972,Z972⟩,⟨(R u102 Z1975 102),Z5751,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2847 127),Z6719,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4034 u72 72),(R Z7684 u58 58),(R u65 Z238 65)⟩,⟨(R u26 Z1242 26),Z5134,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2211,Z6006,Z2211,Z2211⟩,⟨(R u116 Z3115 116),(R Z6867 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u76 Z593 76),Z4422,(R Z7848 u58 58),(R u76 Z593 76)⟩,⟨Z1447,Z5265,Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R (R Z6207 u82 82) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),Z7112,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z723,(R Z4660 u106 106),Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5604,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6514,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,(R (R Z7250 u82 82) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7583,(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),(R Z4855 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2024 u104 104),Z5832,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6755 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4148,(R Z7726 u58 58),Z300⟩,⟨(R u26 Z1299 26),Z5171,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2263 u36 36),Z6058,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3166 127),(R Z6912 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4472,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1494,Z5301,Z1494,Z1494⟩,⟨Z2454,Z6252,Z2454,Z2454⟩,⟨(R u127 Z3294 127),(R Z7136 u58 58),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4696,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),Z5648,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6567 u58 58),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3619,(R (R Z7274 u82 82) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R Z7629 u58 58),(R u65 Z126 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4891 u72 72),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2105,(R Z5850 u106 106),Z2105,Z2105⟩,⟨Z3018,(R Z6786 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z406,Z4202,(R Z7762 u58 58),Z406⟩,⟨Z1375,Z5190,Z1375,Z1375⟩,⟨Z2316,Z6121,Z2316,Z2316⟩,⟨Z3216,(R Z7017 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z659 79),Z4522,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1528 86),(R Z5447 u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2520 49),Z6402,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3353,(R (R Z7181 u82 82) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z788 79),(R Z4753 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1859 100),Z5694,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2744 113),Z6616,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,Z7333,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3998 u72 72),Z7658,(R u76 Z181 76)⟩,⟨Z1181,(R Z5066 u106 106),Z1181,Z1181⟩,⟨Z2141,Z5871,Z2141,Z2141⟩,⟨Z3071,(R Z6828 u58 58),Z3071,Z3071⟩⟩,⟨⟨Z477,Z4252,(R Z7811 u58 58),Z477⟩,⟨(R u26 Z1405 26),Z5241,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2348,(R Z6166 u58 58),Z2348,Z2348⟩,⟨(R u63 Z3239 63),Z7057,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,Z4626,Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5491 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z6452,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R Z7227 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z938,(R (R Z4777 u72 72) u106 106),Z938,Z938⟩,⟨Z1911,(R Z5734 u106 106),Z1911,Z1911⟩,⟨(R u86 Z2792 86),Z6660,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3710,(R Z7387 u58 58),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7413,(R u1 Z4 1)⟩,⟨Z951,(R Z4783 u72 72),Z951,Z951⟩,⟨(R u102 Z1958 102),Z5739,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6682,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4006 u72 72),(R Z7668 u104 104),(R u1 Z199 1)⟩,⟨(R u24 Z1191 24),Z5071,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2151,(R Z5962 u82 82),Z2151,Z2151⟩,⟨(R Z3096 u52 52),(R Z6841 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z512,Z4328,(R Z7825 u104 104),Z512⟩,⟨Z1425,(R Z5251 u106 106),Z1425,Z1425⟩,⟨Z2355,(R Z6182 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z7075 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,Z4636,Z712,Z712⟩,⟨Z1629,Z5500,Z1629,Z1629⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6470,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3493,(R Z7232 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7485 u58 58),(R u65 Z31 65)⟩,⟨(R u24 Z981 24),(R Z4836 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1983,(R Z5820 u106 106),Z1983,Z1983⟩,⟨Z2859,(R Z6731 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4044 u72 72),(R Z7696 u58 58),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),(R Z5141 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z6877 u58 58),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4442 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1468,Z5289,Z1468,Z1468⟩,⟨(R u102 Z2394 102),(R Z6216 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3267 63),Z7118,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4672 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5633 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6534,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3585,(R (R Z7256 u58 58) u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7595,(R u65 Z66 65)⟩,⟨(R u86 Z1057 86),(R Z4877 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2038,(R Z5838 u106 106),Z2038,Z2038⟩,⟨(R u113 Z2956 113),(R Z6762 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4168,Z7739,(R u79 Z341 79)⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z5176 u106 106),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6082,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R Z3198 u58 58),(R Z6970 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z620 15),Z4490,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1500,Z5306,Z1500,Z1500⟩,⟨Z2478,Z6280,Z2478,Z2478⟩,⟨(R u127 Z3299 127),(R Z7154 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4708,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1798 100),(R Z5656 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2705 49),Z6582,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3637,(R (R Z7282 u58 58) u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z7639,Z139⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4897 u72 72),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6808,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4222,(R (R Z7781 u58 58) u104 104),(R u65 Z437 65)⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨Z2326,Z6127,Z2326,Z2326⟩,⟨Z3223,(R Z7037 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z689,Z4534,Z689,Z689⟩,⟨Z1536,Z5456,Z1536,Z1536⟩,⟨(R u113 Z2528 113),Z6410,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R Z7192 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4761 u72 72) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,Z5706,Z1886,Z1886⟩,⟨(R Z2775 u22 22),(R Z6633 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3682,Z7349,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R Z7427 u104 104),(R u1 Z18 1)⟩,⟨Z964,(R (R Z4806 u72 72) u106 106),Z964,Z964⟩,⟨(R u102 Z1968 102),Z5744,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),Z6696,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4020 u72 72),Z7673,(R u65 Z221 65)⟩,⟨(R u24 Z1201 24),Z5096,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u116 Z3106 116),Z6846,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4356,(R (R Z7832 u58 58) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1429,Z5256,Z1429,Z1429⟩,⟨Z2364,(R Z6190 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z7100 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z716,Z4646,Z716,Z716⟩,⟨(R Z1654 u88 88),Z5505,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2573 113),Z6480,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3500,(R (R Z7237 u58 58) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,Z7572,(R u1 Z37 1)⟩,⟨Z1004,(R Z4845 u72 72),Z1004,Z1004⟩,⟨Z1999,Z5824,Z1999,Z1999⟩,⟨(R u116 Z2886 116),Z6738,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u86 Z281 86),Z4124,(R Z7711 u58 58),(R u86 Z281 86)⟩,⟨Z1287,Z5146,Z1287,Z1287⟩,⟨Z2240,(R Z6027 u58 58),Z2240,Z2240⟩,⟨(R u127 Z3152 127),Z6889,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4456,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1478,(R Z5294 u106 106),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6230 u58 58) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7122,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4680,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5637 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2684 116),(R Z6543 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3595,(R (R Z7264 u58 58) u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z7608,Z88⟩,⟨Z1064,(R (R Z4883 u72 72) u106 106),Z1064,Z1064⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5843 u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3002,(R Z6772 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R Z349 u72 72),Z4176,(R Z7749 u104 104),(R Z349 u72 72)⟩,⟨Z1355,Z5181,Z1355,Z1355⟩,⟨(R u76 Z2287 76),(R Z6100 u58 58),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3203 u58 58),Z6978,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4498,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1506 26),Z5310,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2503,Z6310,Z2503,Z2503⟩,⟨Z3318,(R Z7162 u58 58),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),Z4720,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6599 u58 58),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3644,(R (R Z7289 u58 58) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3930,Z7646,(R Z164 u36 36)⟩,⟨Z1168,(R Z4901 u72 72),Z1168,Z1168⟩,⟨(R Z2131 u106 106),Z5860,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6820,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4234,(R Z7793 u58 58),(R u65 Z447 65)⟩,⟨Z1394,Z5218,Z1394,Z1394⟩,⟨Z2338,Z6146,Z2338,Z2338⟩,⟨Z3228,(R Z7043 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z694,Z4542,Z694,Z694⟩,⟨(R u86 Z1546 86),Z5460,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2532 113),Z6428,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,(R Z7200 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4766 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),Z5727,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6639 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3691,(R Z7361 u58 58),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7444,(R u65 Z22 65)⟩,⟨Z969,(R Z4810 u72 72),Z969,Z969⟩,⟨(R (R u102 Z1972 102) u104 104),Z5748,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6712 u58 58),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4028 u72 72),Z7678,(R u65 Z232 65)⟩,⟨Z1235,Z5101,Z1235,Z1235⟩,⟨Z2204,Z5990,Z2204,Z2204⟩,⟨(R u116 Z3111 116),Z6858,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4364,(R Z7839 u58 58),(R u79 Z555 79)⟩,⟨(R u76 Z1439 76),Z5262,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u102 Z2376 102),(R Z6202 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3258 127),Z7108,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z720,(R Z4654 u106 106),Z720,Z720⟩,⟨Z1659,Z5600,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6500,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3524,(R (R Z7247 u58 58) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,Z7578,(R u1 Z41 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4852 u72 72) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2016,Z5828,Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6752 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),Z4142,(R (R Z7717 u58 58) u104 104),(R u102 Z291 102)⟩,⟨(R u26 Z1293 26),Z5168,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2245,Z6038,Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R Z6905 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4466,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1482,Z5298,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6246,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7130 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4690,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5641,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6556,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3615,(R (R Z7271 u58 58) u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R Z7616 u104 104),(R u65 Z115 65)⟩,⟨(R u86 Z1111 86),(R (R Z4887 u72 72) u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2083,(R Z5847 u106 106),Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u106 106),Z6781,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z370 24),Z4186,Z7755,(R u24 Z370 24)⟩,⟨Z1366,Z5187,Z1366,Z1366⟩,⟨Z2303,Z6110,Z2303,Z2303⟩,⟨Z3213,Z6996,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z656 79),Z4508,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1513 26),(R Z5436 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2510 49),Z6334,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R Z7172 u58 58),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),Z4728,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5690 u106 106),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u113 Z2738 113),Z6610,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R Z7325 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z3984 u72 72),(R Z7651 u58 58),(R u76 Z175 76)⟩,⟨(R Z1177 u88 88),Z5060,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2137,Z5867,Z2137,Z2137⟩,⟨(R u127 Z3062 127),Z6824,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4242,Z7803,Z455⟩,⟨Z1399,Z5235,Z1399,Z1399⟩,⟨Z2344,Z6154,Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z7049 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,Z4552,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5484,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z6436,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R (R Z7220 u82 82) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z917,(R Z4772 u72 72),Z917,Z917⟩,⟨(R u102 Z1901 102),Z5731,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2787 102),(R (R Z6652 u58 58) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3701,(R Z7381 u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3746,(R Z7470 u104 104),(R u65 Z26 65)⟩,⟨Z973,(R (R Z4831 u72 72) u106 106),Z973,Z973⟩,⟨(R (R u102 Z1976 102) u104 104),Z5752,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2849 127),Z6720,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4036 u72 72),(R Z7687 u58 58),(R u65 Z239 65)⟩,⟨Z1273,Z5135,Z1273,Z1273⟩,⟨Z2212,Z6008,Z2212,Z2212⟩,⟨(R u116 Z3117 116),(R (R Z6868 u58 58) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z594 76),Z4424,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1452,Z5266,Z1452,Z1452⟩,⟨Z2384,(R (R Z6208 u82 82) u104 104),Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z7113,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4662 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5605,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6516,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,(R Z7251 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,Z7584,(R u1 Z45 1)⟩,⟨(R Z1048 u22 22),(R Z4856 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6756 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R Z7729 u58 58),(R u15 Z308 15)⟩,⟨(R u26 Z1300 26),(R Z5172 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6059,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3175,(R Z6913 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z615 76),Z4482,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1495,Z5302,Z1495,Z1495⟩,⟨Z2465,Z6254,Z2465,Z2465⟩,⟨(R u127 Z3295 127),(R Z7144 u58 58),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4698,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z5649,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z6568 u58 58),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3620,(R (R Z7276 u82 82) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R Z7632 u58 58),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4892 u72 72),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2107,(R Z5851 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3019 63),Z6788,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4206,(R Z7765 u58 58),(R u1 Z415 1)⟩,⟨Z1376,Z5191,Z1376,Z1376⟩,⟨Z2317,Z6122,Z2317,Z2317⟩,⟨Z3219,(R (R Z7021 u58 58) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z660 79),Z4524,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1529,Z5450,Z1529,Z1529⟩,⟨(R u49 Z2524 49),Z6404,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z7183 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4755 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5698,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2745 113),(R Z6626 u58 58),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,(R Z7336 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4000 u72 72),(R Z7659 u58 58),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u24 Z1187 24),Z5067,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2143,Z5872,Z2143,Z2143⟩,⟨(R (R Z3092 u52 52) u58 58),Z6829,(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨(R u26 Z478 26),Z4318,(R Z7814 u58 58),(R u26 Z478 26)⟩,⟨(R u26 Z1407 26),Z5243,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2349,(R Z6168 u58 58),Z2349,Z2349⟩,⟨(R u63 Z3242 63),Z7063,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z707,Z4628,Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5492 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z6454,Z2541,Z2541⟩,⟨Z3467,(R Z7228 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z940,(R Z4778 u72 72),Z940,Z940⟩,⟨Z1923,(R Z5735 u106 106),Z1923,Z1923⟩,⟨(R u102 Z2793 102),(R Z6670 u58 58),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3715,Z7390,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R Z7416 u104 104),(R u1 Z6 1)⟩,⟨Z952,(R Z4800 u72 72),Z952,Z952⟩,⟨(R u102 Z1959 102),Z5740,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6686 u58 58),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4007 u72 72),(R Z7669 u104 104),(R u1 Z200 1)⟩,⟨(R u24 Z1192 24),Z5072,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2154,Z5966,Z2154,Z2154⟩,⟨(R (R Z3097 u52 52) u58 58),Z6842,(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4340,(R (R Z7826 u58 58) u104 104),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),Z5252,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2358,(R Z6184 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z7081 u58 58),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z713,Z4638,Z713,Z713⟩,⟨Z1644,Z5502,Z1644,Z1644⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6472,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3495,(R Z7233 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7567,(R u65 Z32 65)⟩,⟨(R u24 Z982 24),(R Z4837 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1984,(R Z5821 u106 106),Z1984,Z1984⟩,⟨(R u24 Z2874 24),Z6732,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4046 u72 72),(R Z7698 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1283 u90 90),Z5143,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2236,Z6014,Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R Z6880 u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4444 u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1469,Z5290,Z1469,Z1469⟩,⟨(R Z2397 u106 106),(R Z6218 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3268 63),Z7119,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4674,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5634 u106 106),Z1712,Z1712⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6538,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3589,(R (R Z7258 u82 82) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R Z7596 u58 58),(R u65 Z68 65)⟩,⟨(R u86 Z1058 86),(R Z4878 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2039,(R Z5839 u106 106),Z2039,Z2039⟩,⟨(R u113 Z2958 113),(R (R Z6763 u58 58) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4170,(R Z7740 u58 58),(R u79 Z343 79)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5177 u106 106),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u76 Z2278 76),Z6086,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3200 u58 58),Z6972,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1501 26),Z5307,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2479,Z6286,Z2479,Z2479⟩,⟨(R u127 Z3300 127),(R Z7156 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4710,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),Z5658,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2706 49),Z6584,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R Z7283 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7641,Z141⟩,⟨Z1129,(R Z4898 u72 72),Z1129,Z1129⟩,⟨Z2125,Z5857,Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z6817 u58 58),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4228 u106 106),(R Z7786 u58 58),(R u65 Z440 65)⟩,⟨Z1390,Z5214,Z1390,Z1390⟩,⟨Z2327,Z6128,Z2327,Z2327⟩,⟨Z3224,(R Z7040 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z691,Z4536,Z691,Z691⟩,⟨(R u86 Z1540 86),(R Z5457 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2529 113),Z6411,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7194 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4763 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),Z5707,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6634 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3684,(R Z7352 u58 58),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R Z7437 u104 104),(R u65 Z19 65)⟩,⟨Z965,(R Z4807 u72 72),Z965,Z965⟩,⟨(R u102 Z1969 102),Z5745,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2826 63),(R Z6698 u58 58),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4022 u72 72) u106 106),Z7674,(R u65 Z225 65)⟩,⟨(R u24 Z1202 24),Z5098,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2191,Z5982,Z2191,Z2191⟩,⟨(R u116 Z3108 116),(R Z6847 u58 58),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4358,Z7833,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1430 76),Z5257,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2367,(R Z6192 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z7102,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z717,Z4648,Z717,Z717⟩,⟨Z1655,Z5506,Z1655,Z1655⟩,⟨(R u113 Z2575 113),(R Z6490 u58 58),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,(R (R Z7241 u82 82) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,Z7573,(R u1 Z38 1)⟩,⟨(R u116 Z1005 116),(R Z4846 u72 72),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2001,Z5825,Z2001,Z2001⟩,⟨(R u116 Z2896 116),(R Z6741 u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u102 Z282 102),Z4130,(R Z7713 u104 104),(R u102 Z282 102)⟩,⟨(R u26 Z1289 26),Z5147,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2241,(R Z6028 u58 58),Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6890,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4458,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1479,(R Z5295 u106 106),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6231 u58 58) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z7123,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4682,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),Z5638,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6547,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3596,(R (R Z7265 u82 82) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R Z7611 u58 58),(R u1 Z91 1)⟩,⟨Z1065,(R (R Z4884 u72 72) u106 106),Z1065,Z1065⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5844 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3012 u106 106),Z6774,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u24 Z365 24),Z4178,(R Z7752 u104 104),(R u24 Z365 24)⟩,⟨Z1356,Z5183,Z1356,Z1356⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6102 u82 82),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3208,(R Z6981 u58 58),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),Z4500,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1507 26),Z5311,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2504 u104 104),Z6311,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,Z7163,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z762 15),Z4722,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1846 100),Z5662,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2731 113),(R Z6600 u58 58),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3645,(R (R Z7292 u58 58) u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z3978 u72 72),Z7647,(R (R Z165 u12 12) u36 36)⟩,⟨Z1171,(R Z4902 u72 72),Z1171,Z1171⟩,⟨(R Z2133 u106 106),Z5863,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6821,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4236,(R Z7796 u58 58),(R u65 Z449 65)⟩,⟨(R u26 Z1395 26),Z5219,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2339,Z6148,Z2339,Z2339⟩,⟨Z3229,(R (R Z7046 u82 82) u104 104),Z3229,Z3229⟩⟩,⟨⟨Z695,Z4544,Z695,Z695⟩,⟨(R Z1549 u90 90),Z5461,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2533 113),Z6430,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3452,(R (R Z7201 u58 58) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z878 26),(R Z4767 u72 72),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1897,Z5728,Z1897,Z1897⟩,⟨Z2781,(R Z6640 u104 104),Z2781,Z2781⟩,⟨Z3694,(R Z7363 u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,Z7445,(R u65 Z23 65)⟩,⟨Z970,(R Z4811 u72 72),Z970,Z970⟩,⟨(R (R u102 Z1973 102) u104 104),Z5749,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6713,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4030 u72 72),Z7680,(R u65 Z233 65)⟩,⟨(R u26 Z1236 26),Z5116,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2209,Z5992,Z2209,Z2209⟩,⟨(R u116 Z3112 116),(R Z6864 u104 104),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z556 79),Z4366,(R Z7842 u58 58),(R u79 Z556 79)⟩,⟨(R u76 Z1440 76),Z5263,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2377,(R Z6204 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3259 127),Z7109,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z721,(R Z4656 u106 106),Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6507 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3550,(R Z7248 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R Z7581 u104 104),(R u1 Z42 1)⟩,⟨Z1023,(R Z4853 u72 72),Z1023,Z1023⟩,⟨Z2019,Z5830,Z2019,Z2019⟩,⟨(R u113 Z2940 113),(R Z6753 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4144,(R Z7722 u58 58),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1294 26),Z5169,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2248,Z6050,Z2248,Z2248⟩,⟨(R u127 Z3164 127),(R Z6906 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4468,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1483,Z5299,Z1483,Z1483⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6248,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7131,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5643,Z1765,Z1765⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6562,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3616,(R (R Z7272 u82 82) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R (R Z7617 u58 58) u104 104),(R u65 Z116 65)⟩,⟨(R u86 Z1112 86),(R (R Z4888 u72 72) u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2084,(R Z5848 u106 106),Z2084,Z2084⟩,⟨(R (R Z3016 u90 90) u106 106),Z6783,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z372 24),Z4188,(R Z7758 u58 58),(R u24 Z372 24)⟩,⟨Z1369,Z5188,Z1369,Z1369⟩,⟨Z2304,Z6118,Z2304,Z2304⟩,⟨Z3214,Z6997,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z657 79),Z4510,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,Z5440,Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6336,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R Z7176 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4732,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5692 u106 106),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2739 113),Z6612,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R Z7331 u58 58),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z3990 u72 72),(R Z7653 u104 104),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1179 u88 88),Z5061,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2138,Z5869,Z2138,Z2138⟩,⟨(R u127 Z3063 127),Z6825,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z4246,(R Z7807 u58 58),Z459⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨Z2345,Z6156,Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R (R Z7052 u58 58) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,(R Z4622 u106 106),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5485,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6446 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z7222 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z922,(R Z4773 u72 72),Z922,Z922⟩,⟨(R u102 Z1905 102),(R Z5732 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6654,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3703,(R (R Z7382 u58 58) u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7472 u104 104),(R u65 Z27 65)⟩,⟨(R u24 Z975 24),(R Z4832 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1977,(R Z5817 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6721,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,(R Z4038 u72 72),(R Z7690 u104 104),Z244⟩,⟨Z1274,Z5136,Z1274,Z1274⟩,⟨Z2214,Z6009,Z2214,Z2214⟩,⟨Z3120,Z6870,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z595 76),Z4426,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1464,Z5267,Z1464,Z1464⟩,⟨(R u102 Z2388 102),(R Z6210 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3264,Z7114,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R Z4664 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6528,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7252 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7587 u58 58),(R u65 Z62 65)⟩,⟨(R u86 Z1051 86),(R Z4857 u72 72),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2027 u104 104),Z5834,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4162 u106 106),(R Z7732 u58 58),(R u15 Z309 15)⟩,⟨(R u26 Z1302 26),(R Z5173 u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u100 Z2273 100),Z6062,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3177,(R (R Z6916 u58 58) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z616 76),Z4484,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1496,Z5303,Z1496,Z1496⟩,⟨Z2475,Z6258,Z2475,Z2475⟩,⟨(R u127 Z3296 127),(R Z7145 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4700,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),Z5650,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2695 116),(R Z6575 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3632,(R (R (R Z7277 u58 58) u82 82) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7633,(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4893 u72 72),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2108,(R Z5852 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3023 63),(R Z6792 u58 58),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4208,(R Z7768 u58 58),(R u1 Z424 1)⟩,⟨Z1382,Z5192,Z1382,Z1382⟩,⟨Z2318,Z6124,Z2318,Z2318⟩,⟨Z3220,(R Z7026 u58 58),Z3220,Z3220⟩⟩,⟨⟨Z669,(R Z4526 u106 106),Z669,Z669⟩,⟨Z1530,Z5451,Z1530,Z1530⟩,⟨(R u113 Z2525 113),Z6406,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R Z7184 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4756 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5700,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2750,(R Z6628 u58 58),Z2750,Z2750⟩,⟨Z3668,Z7338,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4002 u72 72),Z7662,(R u100 Z183 100)⟩,⟨(R u24 Z1188 24),Z5068,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2145,Z5883,Z2145,Z2145⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z6832 u104 104),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨(R u76 Z486 76),Z4320,(R Z7819 u104 104),(R u76 Z486 76)⟩,⟨(R u26 Z1409 26),Z5244,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2351,(R Z6170 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7067 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,Z4630,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5493 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6460,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z7229 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z948,(R Z4780 u72 72),Z948,Z948⟩,⟨(R u102 Z1955 102),(R Z5736 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u86 Z2794 86),(R Z6672 u58 58),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3716,(R Z7391 u58 58),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R Z7422 u58 58),(R u1 Z7 1)⟩,⟨Z960,(R Z4801 u72 72),Z960,Z960⟩,⟨(R u102 Z1960 102),Z5741,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,(R Z6688 u58 58),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),(R Z4008 u72 72),(R Z7671 u104 104),(R u1 Z201 1)⟩,⟨(R u24 Z1199 24),Z5091,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2157 u58 58),Z5968,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u116 Z3099 116),Z6843,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4344 u106 106),(R Z7828 u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1427,Z5254,Z1427,Z1427⟩,⟨Z2360,(R Z6186 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3252 127),Z7095,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z714,Z4640,Z714,Z714⟩,⟨Z1645,Z5503,Z1645,Z1645⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6474,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3496,(R Z7234 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7568,(R u65 Z34 65)⟩,⟨Z984,(R Z4838 u72 72),Z984,Z984⟩,⟨Z1989,(R Z5822 u106 106),Z1989,Z1989⟩,⟨(R u24 Z2875 24),Z6736,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4048 u72 72),Z7700,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1285 u90 90),Z5144,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2237,Z6016,Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R Z6883 u58 58),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4448,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1470,(R Z5292 u106 106),Z1470,Z1470⟩,⟨Z2401,(R Z6220 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3269 63),Z7120,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4676,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5635 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2682 116),Z6539,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3591,(R Z7260 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7601,(R u65 Z70 65)⟩,⟨(R u86 Z1059 86),(R Z4881 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2040,(R Z5840 u106 106),Z2040,Z2040⟩,⟨Z2961,Z6767,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4172,Z7746,(R u79 Z344 79)⟩,⟨Z1341,Z5178,Z1341,Z1341⟩,⟨(R u100 Z2285 100),Z6088,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3201,Z6973,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),Z4494,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,Z5308,Z1503,Z1503⟩,⟨(R Z2501 u104 104),(R Z6290 u58 58),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3316,(R (R Z7157 u58 58) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z758,Z4712,Z758,Z758⟩,⟨(R u100 Z1800 100),Z5659,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),Z6588,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7285 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3885,(R Z7642 u58 58),(R Z162 u12 12)⟩,⟨(R u24 Z1130 24),(R Z4899 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2128,Z5858,Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6818,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4230,Z7789,(R u65 Z441 65)⟩,⟨Z1392,(R Z5215 u106 106),Z1392,Z1392⟩,⟨Z2328,Z6130,Z2328,Z2328⟩,⟨Z3225,(R Z7041 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z692,Z4538,Z692,Z692⟩,⟨(R u86 Z1541 86),Z5458,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z7195 u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4764 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u38 38),(R Z5725 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6635 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3686,(R Z7355 u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z7440,(R u65 Z20 65)⟩,⟨Z966,(R Z4808 u72 72),Z966,Z966⟩,⟨(R u102 Z1970 102),Z5746,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2834 127),(R Z6700 u58 58),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4024 u72 72) u106 106),Z7676,(R u65 Z226 65)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5099,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2197,Z5987,Z2197,Z2197⟩,⟨Z3109,Z6851,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z550 79),Z4360,Z7835,(R u79 Z550 79)⟩,⟨(R u76 Z1437 76),Z5260,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2370 u38 38),(R Z6194 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3256 127),(R Z7106 u58 58),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z718,(R Z4650 u106 106),Z718,Z718⟩,⟨(R Z1656 u88 88),Z5507,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6492 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z7243 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,Z7576,(R u1 Z39 1)⟩,⟨(R u116 Z1006 116),(R Z4848 u72 72),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2002,Z5826,Z2002,Z2002⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6747 u58 58),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4138,(R Z7714 u104 104),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1290 26),(R Z5165 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R Z6894 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4460,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1480,(R Z5296 u106 106),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6232 u58 58) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z7126,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4684,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1737 u38 38),Z5639,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6548,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3613,(R Z7267 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R Z7613 u104 104),(R u1 Z92 1)⟩,⟨Z1075,(R (R Z4885 u72 72) u106 106),Z1075,Z1075⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5845 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z3013 u90 90),Z6775,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z366,Z4180,(R (R Z7753 u58 58) u104 104),Z366⟩,⟨Z1362,Z5184,Z1362,Z1362⟩,⟨Z2295,(R Z6104 u82 82),Z2295,Z2295⟩,⟨Z3209,(R Z6985 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),Z4502,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z5312,Z1510,Z1510⟩,⟨(R Z2505 u104 104),(R Z6323 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3320,(R Z7166 u58 58),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),Z4724,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5688 u106 106),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2732 113),(R Z6603 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3647,(R Z7300 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z3980 u72 72),Z7648,(R (R Z166 u12 12) u36 36)⟩,⟨Z1174,(R Z4903 u72 72),Z1174,Z1174⟩,⟨(R Z2134 u106 106),Z5864,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6822 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4238,(R Z7801 u104 104),(R u65 Z450 65)⟩,⟨(R u26 Z1396 26),Z5220,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2342,Z6150,Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R Z7047 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5462,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z6432,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3454,(R Z7215 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u26 Z879 26),(R Z4769 u72 72),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u102 Z1899 102),Z5729,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2782 102),(R Z6647 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3697,Z7365,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,(R Z7461 u104 104),(R u65 Z24 65)⟩,⟨(R u24 Z971 24),(R Z4812 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5750,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6714 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4032 u72 72),(R Z7681 u58 58),(R u65 Z237 65)⟩,⟨(R u26 Z1241 26),Z5127,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2210,(R Z6003 u104 104),Z2210,Z2210⟩,⟨Z3113,(R Z6865 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z557 79),Z4368,(R Z7845 u58 58),(R u79 Z557 79)⟩,⟨(R Z1442 u90 90),Z5264,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u102 Z2382 102),(R (R Z6206 u82 82) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),(R Z7111 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z722,(R Z4658 u106 106),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6512,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3551,(R Z7249 u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,Z7582,(R u1 Z43 1)⟩,⟨(R Z1045 u22 22),(R Z4854 u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2022,Z5831,Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R Z6754 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4146,Z7725,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1296 26),Z5170,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2254,Z6054,Z2254,Z2254⟩,⟨(R u127 Z3165 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4470,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1490,Z5300,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6250,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),Z7133,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4694,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),Z5646,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2691 116),(R Z6566 u58 58),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3618,(R (R Z7273 u82 82) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R Z7626 u58 58),(R u65 Z117 65)⟩,⟨(R u86 Z1122 86),(R Z4890 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2104,(R Z5849 u106 106),Z2104,Z2104⟩,⟨(R (R Z3017 u90 90) u106 106),Z6785,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z375,Z4194,Z7761,Z375⟩,⟨Z1371,Z5189,Z1371,Z1371⟩,⟨Z2312,Z6120,Z2312,Z2312⟩,⟨Z3215,(R Z7000 u58 58),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z658 79),Z4512,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1519 26),Z5443,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2514 49),(R Z6346 u58 58),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7178 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z787 79),(R Z4751 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5693,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u113 Z2743 113),Z6614,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,Z7332,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z3992 u72 72),Z7655,(R u100 Z177 100)⟩,⟨(R Z1180 u88 88),Z5062,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2140,Z5870,Z2140,Z2140⟩,⟨Z3068,Z6827,Z3068,Z3068⟩⟩,⟨⟨Z466,Z4250,Z7810,Z466⟩,⟨Z1403,(R Z5240 u106 106),Z1403,Z1403⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z7056,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,(R Z4624 u106 106),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5490 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6448 u58 58),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,(R (R Z7226 u58 58) u82 82),Z3463,Z3463⟩⟩,⟨⟨Z936,(R Z4776 u72 72),Z936,Z936⟩,⟨(R u102 Z1906 102),(R Z5733 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2790,Z6656,Z2790,Z2790⟩,⟨Z3708,Z7384,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R (R Z7473 u58 58) u104 104),(R u65 Z28 65)⟩,⟨(R u24 Z976 24),(R Z4834 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1978,(R Z5818 u106 106),Z1978,Z1978⟩,⟨(R u127 Z2852 127),Z6726,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,(R Z4040 u72 72),Z7691,Z247⟩,⟨Z1277,Z5137,Z1277,Z1277⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨Z3124,(R Z6873 u58 58),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z599 76),Z4438,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1465,(R Z5285 u106 106),Z1465,Z1465⟩,⟨(R u102 Z2389 102),(R Z6212 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3265 63),Z7116,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4668 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5607,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6530 u58 58),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7253 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7590 u104 104),(R u65 Z63 65)⟩,⟨(R u86 Z1052 86),(R Z4858 u72 72),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2028 u104 104),Z5835,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6759 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4164 u106 106),(R Z7734 u104 104),(R u15 Z315 15)⟩,⟨(R u26 Z1305 26),(R Z5174 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u76 Z2275 76),(R Z6075 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3186,Z6961,Z3186,Z3186⟩⟩,⟨⟨(R u76 Z617 76),(R Z4486 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1497,Z5304,Z1497,Z1497⟩,⟨Z2476,(R Z6266 u104 104),Z2476,Z2476⟩,⟨(R u127 Z3297 127),(R Z7151 u58 58),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4704,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),Z5652,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2700,(R Z6576 u104 104),Z2700,Z2700⟩,⟨Z3633,(R Z7278 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R Z7636 u104 104),(R u65 Z129 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4894 u72 72),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2109,Z5853,Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6806,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4210,(R Z7777 u104 104),(R u1 Z426 1)⟩,⟨Z1387,Z5209,Z1387,Z1387⟩,⟨Z2319,Z6125,Z2319,Z2319⟩,⟨Z3221,(R Z7030 u58 58),Z3221,Z3221⟩⟩,⟨⟨Z671,(R Z4528 u106 106),Z671,Z671⟩,⟨(R u86 Z1534 86),Z5452,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2526 113),Z6407,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R (R Z7187 u58 58) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z794 79),(R Z4757 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5703,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2753,(R Z6631 u104 104),Z2753,Z2753⟩,⟨Z3670,(R Z7342 u58 58),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4004 u72 72),(R Z7666 u58 58),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u24 Z1189 24),Z5069,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2147,Z5911,Z2147,Z2147⟩,⟨(R Z3094 u58 58),Z6834,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u76 Z496 76),Z4322,(R (R Z7822 u58 58) u104 104),(R u76 Z496 76)⟩,⟨Z1412,Z5245,Z1412,Z1412⟩,⟨Z2352,(R Z6172 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z7070,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z709,Z4632,Z709,Z709⟩,⟨Z1606,Z5496,Z1606,Z1606⟩,⟨(R u49 Z2548 49),(R Z6467 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,(R Z7230 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z949,(R Z4781 u72 72),Z949,Z949⟩,⟨(R u102 Z1956 102),(R Z5737 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6674,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3718,(R Z7394 u58 58),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38152 ok38152)
