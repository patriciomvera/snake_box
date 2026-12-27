import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s38457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 1098953083654111240) (lf 57349)) (node (lf 6509830161) (lf 136349106503696) (lf 6936804531906789441586) (lf 6509830161)) (node (lf 114912858300559) (lf 138546787123252) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 860280997248581652) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 7305793435686459179020) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 1080963973643681816) (lf 8117450201319434911804) (lf 62125695688721)) (node (lf 64327672045651) (lf 14362001472) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389300) (lf 1004406082405629994) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403094675) (lf 138551552344088) (lf 9002902902068126203924) (lf 10403094675)) (node (lf 1531963) (lf 102265050841116) (lf 9003002015344788996178) (lf 1531963)) (node (lf 50033349713947) (lf 9298113889528636407886) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 891817741928415288) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 927820693310210064) (lf 8560199070791429079082) (lf 1286173)) (node (lf 14228693186) (lf 9297996778346138517550) (lf 14228693186) (lf 14228693186)) (node (lf 6510321745) (lf 1004406080123928584) (lf 6510321745) (lf 6510321745)) (node (lf 3195139) (lf 1004423676470984774) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106662426919046) (lf 3260741) (lf 9002893888271801679880) (lf 106662426919046)) (node (lf 11745419399) (lf 9298122862643030704144) (lf 9002893911361545863218) (lf 11745419399)) (node (lf 5436465169) (lf 1008926169741606964) (lf 5436465169) (lf 5436465169)) (node (lf 16175194287) (lf 909808494965243924) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3424633) (lf 8117504218126684389388) (lf 5301739535)) (node (lf 133053122240658) (lf 13825064984) (lf 945859283089244220) (lf 133053122240658)) (node (lf 121510330785989) (lf 1117009263874179136) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986896951) (lf 122607492284464) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801187861) (lf 1008913531129298998) (lf 1098959680724369428) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 119857237147676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 9298140914424935563348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 101162318291000) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572230797) (lf 8264843985735028801552) (lf 936849882931986480) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 8043708253324154880046) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 106994141370981130044981282) (lf 74774039224328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 1099000918181838922) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 666609717912698892) (lf 11208302727)) (node (lf 127555698213000) (lf 963856087935844376) (lf 7674692312553558081592) (lf 127555698213000)) (node (lf 1080987069898670224) (lf 136351656640566) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991998988336) (lf 105014500917286) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175854093) (lf 3539327) (lf 990873288056373268) (lf 26939175854093)) (node (lf 1499191) (lf 1135023662652096536) (lf 8117504248913009967172) (lf 1499191)) (node (lf 5839151175) (lf 116562057658446) (lf 5839151175) (lf 5839151175)) (node (lf 8121032761) (lf 122610311200816) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838921751) (lf 15033172003) (lf 7305739406784581795878) (lf 5838921751)) (node (lf 12685107357) (lf 8855401011470265925660) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057693) (lf 9298167939321234718810) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 1004423675799896124) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 79169132593168) (lf 909834881834975280) (lf 270363)) (node (lf 1053962173196812426) (lf 9298140893534214635566) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7047274535) (lf 801717705861644300) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 120953527591004) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3375457) (lf 9002812825677532119052) (lf 9731907719)) (node (lf 1548429) (lf 100059182432280) (lf 8117477220718175928376) (lf 1548429)) (node (lf 133604958691475) (lf 123157785346106) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 990883183862710310) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 3489947672) (lf 9002839851673342902292) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 7895990175650529263644) (lf 8560226109981379395658) (lf 9076653869361651925142)) (node (lf 5839167513) (lf 136353804124246) (lf 5839167513) (lf 5839167513)) (node (lf 8389615675) (lf 1004411580500721714) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1117010363385823267) (lf 891806189405732906) (lf 1269787)) (node (lf 70922862567473) (lf 981880382318608430) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135030266232520916) (lf 1004384089891045384) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067521) (lf 1004418178778546244) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826971) (lf 9297996761853464100880) (lf 1098989367538040880) (lf 1826971)) (node (lf 7315529741) (lf 1135007169977434164) (lf 7315529741) (lf 7315529741)) (node (lf 1621357445551800420) (lf 945832893937762316) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359023) (lf 630578721870413832) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548869) (lf 3178813) (lf 7231952413996934955016) (lf 548869)) (node (lf 15100813457) (lf 8043708236831480463376) (lf 8117396152626348228658) (lf 15100813457)) (node (lf 131405532717255) (lf 14630469684) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389501035) (lf 122605479002132) (lf 8389501035) (lf 8389501035))) (node (node (lf 1946296333) (lf 3195245) (lf 8117450174931155845132) (lf 1946296333)) (node (lf 1369155862660497424) (lf 954865381221548056) (lf 7453376421863937851452) (lf 1369155862660497424)) (node (lf 64327135158293) (lf 16643981376) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 891817740988891178) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 1080949679992365084) (lf 909808495837659156) (lf 14161207443)) (node (lf 94902964506261946789871642) (lf 9150422815860589019164) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357895706) (lf 9298122896727891165262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 1004413779926663224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 1008885487810838544) (lf 828760191729549360) (lf 51129237020685)) (node (lf 1630279) (lf 1008901980485582894) (lf 1630279) (lf 1630279)) (node (lf 141302345474257) (lf 891787499385962504) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326211) (lf 1098987168514957382) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8117504215927661133832) (lf 1409392645)) (node (lf 15503515783) (lf 8855446040869469945872) (lf 9002920932959310135346) (lf 15503515783)) (node (lf 7584096337) (lf 1135030259721961524) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 945837291984273428) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3219847) (lf 990868891083964428) (lf 9731956875)) (node (lf 31339638579221) (lf 15033171992) (lf 1044938474891575356) (lf 31339638579221)) (node (lf 117112149942421) (lf 1080981565829988416) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 122608163455024) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371454885892) (lf 1008913531397734458) (lf 846767993437683750) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 138548935098396) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057755) (lf 9150666041026793046100) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 882810542942093372) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682637) (lf 783705503489703952) (lf 101162317971504) (lf 121506840682637)) (node (lf 6107553867) (lf 9298086850338686091310) (lf 6107553867) (lf 6107553867)) (node (lf 1990891) (lf 860268902083624972) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 1044949469739343952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 801717702841729036) (lf 11208417415)) (node (lf 12550791339) (lf 1134992876326060056) (lf 846777892263657528) (lf 12550791339)) (node (lf 63227757764691) (lf 8855401025763917086774) (lf 63227757764691) (lf 63227757764691)) (node (lf 140753663541480) (lf 860288695038050342) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44533509398541) (lf 79169132453904) (lf 6936777493816350752788) (lf 44533509398541)) (node (lf 93694038668630720082395158) (lf 1117010363385823256) (lf 8117513256112264724548) (lf 93694038668630720082395158)) (node (lf 65426781003847) (lf 131955220676686) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 7248535600) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 16644595832) (lf 8117414160427787976742) (lf 14429642887)) (node (lf 138551150198940) (lf 8855446047466539712540) (lf 138551150198940) (lf 138551150198940)) (node (lf 8389369885) (lf 9298240000213807661152) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 122608163848252) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 1008885487811067920) (lf 1044942872669356080) (lf 221199)) (node (lf 5436432397) (lf 9150666020136072118318) (lf 5436432397) (lf 5436432397)) (node (lf 16577798375) (lf 846753702135431180) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 1099000919389798492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033271307) (lf 3490145) (lf 7453313345080875483148) (lf 5033271307)) (node (lf 61026049810471) (lf 113254932578328) (lf 8560226100085774745656) (lf 61026049810471)) (node (lf 133605361344659) (lf 8043708259921224646714) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 1044957720237375526) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674566190327676371080) (lf 107214866432024) (lf 7674692292762348781588) (lf 7674566190327676371080)) (node (lf 35737953558581) (lf 9297942725255005323292) (lf 8560280153176907939914) (lf 35737953558581)) (node (lf 8120967253) (lf 136354072559706) (lf 8120967253) (lf 8120967253)) (node (lf 16980599019) (lf 1004423675128807474) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 1008926176385433690) (lf 7231925411090868355114) (lf 6107144219)) (node (lf 96718788228421268288176160) (lf 6863008546213539004462) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135028616763703452) (lf 860280996443275272) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969249) (lf 1044942878508122180) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 963849490866372624) (lf 114356457701424) (lf 1564815)) (node (lf 7315628045) (lf 954865381221548084) (lf 7315628045) (lf 7315628045)) (node (lf 136905372803303) (lf 1044940126306500620) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 9002677715489687502856) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 8117414143935113560072) (lf 286739)) (node (lf 417827) (lf 8043735258429244735504) (lf 9002857882564526833714) (lf 417827)) (node (lf 8781650092566125297862) (lf 16912449588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 828743701672427540) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940491) (lf 3457393) (lf 7453376395475658784780) (lf 9731940491)) (node (lf 63225878437907) (lf 113254932676632) (lf 7748542341442337062972) (lf 63225878437907)) (node (lf 7852433477) (lf 981897974504865856) (lf 7852433477) (lf 7852433477)) (node (lf 1135043461982863572) (lf 1004423674591936554) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 9002947938064399990804) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 981870486714056732) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 9150593980134220103758) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245757) (lf 945860937456959544) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127537679366701088780) (lf 6420169578360718196752) (lf 945853783786012720) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 113261375242286) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153045214564941984) (lf 936823495659749384) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 990902975072010314) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 1044909887589253128) (lf 1006706695)) (node (lf 1368201) (lf 9298239956233342550032) (lf 9002947954557074407474) (lf 1368201)) (node (lf 132506252353743) (lf 12214337590) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 1044940126843371540) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222795) (lf 3441021) (lf 6936741465019331723284) (lf 11745222795)) (node (lf 64324987412501) (lf 954876376337989656) (lf 891820485607211076) (lf 64324987412501)) (node (lf 134705007206549) (lf 1117012562409111616) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 108864469516336) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 116553870213155) (lf 990883183661023270) (lf 116558702747794)) (node (lf 68723570860085) (lf 8855364982673246896156) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369947) (lf 8855446079352376918102) (lf 8389369947) (lf 8389369947)) (node (lf 1007727) (lf 1004411581171810364) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 95667175669776) (lf 909830483788398640) (lf 121508719730837)) (node (lf 99740291233317385788735498) (lf 9298113871936450363438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315726437) (lf 747674510333100044) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 1044950569250971730) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3277145) (lf 909804095509233676) (lf 1122313)) (node (lf 15772115115) (lf 11677319192) (lf 7674728341350577111096) (lf 15772115115)) (node (lf 102158438002440724053245970) (lf 927843783054721082) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663492304) (lf 882810541465698342) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 82209907429028706310520840) (lf 954870333050617872) (lf 7231952420594004721684) (lf 82209907429028706310520840)) (node (lf 93696104730988573316399126) (lf 1080987063388209176) (lf 8560280149878373056580) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 119860995244116) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315284712) (lf 860288695843356722) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910037) (lf 1008919579315667022) (lf 882796793678037030) (lf 1677910037)) (node (lf 516151) (lf 9298239962830412316700) (lf 516151) (lf 516151)) (node (lf 123709890977949) (lf 122606687084582) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 891820484734795844) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 100065222246416) (lf 945864778902454320) (lf 1319067)) (node (lf 7315628107) (lf 100059853537332) (lf 7315628107) (lf 7315628107)) (node (lf 16040911015) (lf 1004410478438940684) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 1099005865245966440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10403029131) (lf 3195235) (lf 828739304498331660) (lf 10403029131)) (node (lf 131403384938639) (lf 123151745187864) (lf 990893080339775544) (lf 131403384938639)) (node (lf 8929206032956583854226) (lf 8265123232001670463546) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 1098983323579875366) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155217544) (lf 286744) (lf 9002857866071852417044) (lf 936836693155217544)) (node (lf 66524816023607) (lf 927827290380206108) (lf 1098989367538319434) (lf 66524816023607)) (node (lf 1549304248956272724) (lf 138553498501216) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846315707) (lf 122607492759602) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 1135043458626453624) (lf 828755797172748330) (lf 12550643867)) (node (lf 614467) (lf 8855256906177794457646) (lf 614467) (lf 614467)) (node (lf 778331) (lf 122604673695752) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 107759388057668) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830105) (lf 1116971880478670864) (lf 115455969345584) (lf 2214830105)) (node (lf 61028331806791) (lf 524340) (lf 61028331806791) (lf 61028331806791)) (node (lf 136355549880550) (lf 76973062479884) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326259) (lf 801715503818473480) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 7674728314962298044424) (lf 1597575)) (node (lf 10847144912193109418018) (lf 8043744265628499492880) (lf 7748515314347014651954) (lf 10847144912193109418018)) (node (lf 8781650092016033906830) (lf 1080980466318344244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 882786897200971796) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3277173) (lf 8117477196528920117260) (lf 1171471)) (node (lf 133602945163411) (lf 123151745286168) (lf 8117504244514963456060) (lf 133602945163411)) (node (lf 51132995510293) (lf 963886874261880896) (lf 51132995510293) (lf 51132995510293)) (node (lf 138555110105300) (lf 1098983323848310826) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 29139004465171) (lf 123158389325876) (lf 990873289130475540) (lf 29139004465171)) (node (lf 102816351084699) (lf 1134992876326354972) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 8265105231896812109908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 1004423675531460664) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736230924) (lf 85771570872336) (lf 846777889042399280) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 123156980039726) (lf 118211393151111) (lf 118211393151111)) (node (lf 942181) (lf 990866691188293640) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 111063493083210) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 7231790286609372577804) (lf 4764917767)) (node (lf 1515657) (lf 837755296490422296) (lf 1098976173398786098) (lf 1515657)) (node (lf 131956429430990) (lf 1135007169977516086) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722499121) (lf 122605479493652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892968591) (lf 3359103) (lf 882786895388868628) (lf 13892968591)) (node (lf 64325524299797) (lf 963886874261880856) (lf 8560199085085080240196) (lf 64325524299797)) (node (lf 1098995421161226388) (lf 1135030259721961536) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121131113) (lf 114355585286192) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237015) (lf 14228676692) (lf 7231925408891845099558) (lf 1237015)) (node (lf 68723839311901) (lf 8855392004271011168284) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057749) (lf 9298239994716249522262) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 945860937725395004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 9150368766067990708240) (lf 1044938474622779440) (lf 8117414157133615939732)) (node (lf 129207314768011) (lf 9298122879135705120814) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315693637) (lf 1004396184787566604) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 1098993765584724050) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188959098322862084) (lf 3490139) (lf 76973062094860) (lf 1188959098322862084)) (node (lf 1053944579064422538) (lf 981880382318559256) (lf 882806689282687032) (lf 1053944579064422538)) (node (lf 133605092925651) (lf 1080966172667019322) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896979) (lf 1004413778718703654) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724190736521) (lf 85764256006168) (lf 7748461254658811691028) (lf 79724190736521)) (node (lf 100617327796375) (lf 783712100559470620) (lf 9003056050843736145988) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 138552693194836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 882810542271004722) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677893641) (lf 1008922877850550356) (lf 1044926380263669798) (lf 1677893641)) (node (lf 1564847) (lf 11677368366) (lf 1564847) (lf 1564847)) (node (lf 139103322218709) (lf 860264503768612872) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445859000902036996286) (lf 1004413780731969604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 837748699823554576) (lf 936859778536783920) (lf 1826977)) (node (lf 7315529797) (lf 981884780365135924) (lf 7315529797) (lf 7315529797)) (node (lf 9076870068535266164902) (lf 909832137485139980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 134155384815724) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624270987) (lf 3342691) (lf 7453331359479384997900) (lf 13624270987)) (node (lf 1071961176664227982) (lf 100059853537304) (lf 7305793462074738245692) (lf 1071961176664227982)) (node (lf 5704933445) (lf 9298239979323086733370) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867061) (lf 860285396771553322) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 117660831105048) (lf 8117450179329202356244) (lf 3422724115)) (node (lf 66524279119897) (lf 1080949679992504348) (lf 9003002014245277368400) (lf 66524279119897)) (node (lf 51133398278219) (lf 7896161339924160348238) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 1004406083345154104) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 819734300642705424) (lf 8560172049193664806954) (lf 12550627467)) (node (lf 1663171) (lf 7822257252446690033710) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 828737104602660872) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 1099000917779185732) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214797329) (lf 117657408552976) (lf 1098999263142838320) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 119852807749684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 1099000914021089292) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 891787497708060680) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 7231925392399170682888) (lf 90117)) (node (lf 6510092321) (lf 138548129792016) (lf 7231952437086679138354) (lf 6510092321)) (node (lf 131405666967751) (lf 13825065012) (lf 131405666967751) (lf 131405666967751)) (node (lf 15772246187) (lf 1004396185324437524) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3309929) (lf 7453367388276404027404) (lf 1155085)) (node (lf 62126769446929) (lf 1116992771199516696) (lf 8560172059089269456956) (lf 62126769446929)) (node (lf 51132995624981) (lf 14630469696) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434528969722038816768052) (lf 882810541734133802) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 13087506460) (lf 7748542319452104507412) (lf 12013707411)) (node (lf 33539064487979) (lf 7822257242551085383708) (lf 1099005860212736104) (lf 33539064487979)) (node (lf 104576584825608357357961290) (lf 8265105228598277226574) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419804) (lf 891813887665029176) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537051025429) (lf 954842291477086224) (lf 9002920928561263624234) (lf 33537051025429)) (node (lf 1614018) (lf 11677466670) (lf 1614018) (lf 1614018)) (node (lf 8657838173) (lf 882810539452432392) (lf 8657838173) (lf 8657838173)) (node (lf 3219847) (lf 108864469827654) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3293509) (lf 7674755336560062316552) (lf 872488965)) (node (lf 15503581351) (lf 8855419019271705673744) (lf 8117477217419641045042) (lf 15503581351)) (node (lf 62128917192783) (lf 1080983764853276724) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 1004413777510744084) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3449251) (lf 936825695555420172) (lf 5301723147)) (node (lf 133053390676114) (lf 14227767320) (lf 8560280145480326545468) (lf 133053390676114)) (node (lf 134705007206611) (lf 1135023662652096576) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 105015708942384) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 1116999922186387510) (lf 765703199339659302) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 123155772080156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 8855446078252865290324) (lf 1810525) (lf 1810525)) (node (lf 1153060609606779068) (lf 122607895412792) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719730843) (lf 8855139796094808195088) (lf 945857082320945200) (lf 121508719730843)) (node (lf 1035945575395639430) (lf 8265069182209072152622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 1098983321566609416) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 945870277333106768) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 9002677717688710758412) (lf 13355786375)) (node (lf 1400875) (lf 1008892084880637976) (lf 7748479288848530505784) (lf 1400875)) (node (lf 131956429430928) (lf 138550679928886) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991730552880) (lf 122606686961702) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175854089) (lf 79168327147536) (lf 81371108605972) (lf 26939175854089)) (node (lf 31339772796967) (lf 981902372551442456) (lf 8560226106682844512324) (lf 31339772796967)) (node (lf 5839151127) (lf 117661569302606) (lf 5839151127) (lf 5839151127)) (node (lf 113643749955258445950943288) (lf 127556167467056) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159251) (lf 15033172035) (lf 828753598149492774) (lf 12282159251)) (node (lf 16980091067) (lf 8265123215508996046876) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 9298239996915272777818) (lf 8389369941) (lf 8389369941)) (node (lf 2105535) (lf 1044940129527726140) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 9664102416) (lf 936856480001851440) (lf 270351)) (node (lf 8634058124478159274122) (lf 8855446057362144362542) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798631) (lf 1004400582834143244) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 122610311331932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9664798854) (lf 3408225) (lf 6936804511016068513804) (lf 9664798854)) (node (lf 12617859212) (lf 102258474123288) (lf 8560199078488010473528) (lf 12617859212)) (node (lf 133605361377491) (lf 131953878499386) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 1004423674323501094) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817677) (lf 4496719896) (lf 7231970434992514236436) (lf 114909770817677)) (node (lf 9076653869361651826838) (lf 8264925057125391384604) (lf 936859780415881290) (lf 9076653869361651826838)) (node (lf 8120967255) (lf 138552827412566) (lf 8120967255) (lf 8120967255)) (node (lf 8255332443) (lf 936846585403932722) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946378259) (lf 1117010368419266646) (lf 936842186350526506) (lf 1946378259)) (node (lf 96716463925156082222497824) (lf 1008901980485484590) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1008927827197329564) (lf 860278797419986952) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034801) (lf 990899676537126980) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 9664200720) (lf 945870276460675120) (lf 1237135)) (node (lf 7315628101) (lf 102258876825652) (lf 7315628101) (lf 7315628101)) (node (lf 1621361843598311524) (lf 1004418175020449804) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506479) (lf 666607514862911496) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 828737105475076104) (lf 90119)) (node (lf 123156108116112) (lf 9150512881256066826256) (lf 9002839868166017318962) (lf 123156108116112)) (node (lf 113813078204559) (lf 15033172020) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194661) (lf 801722103908155412) (lf 7584194661) (lf 7584194661))) (node (node (lf 1946263557) (lf 3244397) (lf 8560172032700990390284) (lf 1946263557)) (node (lf 1369155863667154960) (lf 963872580610506776) (lf 8117459208518689669180) (lf 1369155863667154960)) (node (lf 6241820741) (lf 16912449600) (lf 6241820741) (lf 6241820741)) (node (lf 136905641320661) (lf 909832139498405930) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013756563) (lf 1080949679992627228) (lf 9002920916466635718676) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 9297996768450533867548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 8855419053356566134862) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 936853738202202168) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569877) (lf 1080943082922508304) (lf 846774590507466800) (lf 51131384569877)) (node (lf 47834057990151) (lf 1080959575597252654) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709890896033) (lf 1004411577682149384) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 1099000917913403462) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 8560226073697495678984) (lf 4630618117)) (node (lf 100617059360903) (lf 9150593946049359642640) (lf 8117504239017405317170) (lf 100617059360903)) (node (lf 6510223377) (lf 1135039055815114804) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 1004418175557320724) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3375485) (lf 1098955282677858316) (lf 9731956871)) (node (lf 64325255864371) (lf 16107044888) (lf 1098981670956924988) (lf 64325255864371)) (node (lf 134704470319253) (lf 1117010363385823296) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130743) (lf 107764957872176) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371656237060) (lf 1116999922454822970) (lf 882796790993518630) (lf 83418980840616371656237060)) (node (lf 35738222026781) (lf 7822347314543632957468) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 9298239993616737894484) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 882808887433527356) (lf 1056887) (lf 1056887))) (node (node (lf 121508719763613) (lf 6715398548333900709904) (lf 1098979471933243440) (lf 121508719763613)) (node (lf 7181295691) (lf 8265096203806836424750) (lf 7181295691) (lf 7181295691)) (node (lf 1925315) (lf 666609717040283660) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 114356457824336) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 828739301008605196) (lf 13355901063)) (node (lf 11745452171) (lf 95661001654296) (lf 9002857885863061717048) (lf 11745452171)) (node (lf 63228026200147) (lf 9150666024534118629430) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507124957392) (lf 1004403883113906214) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 26940249612297) (lf 107212047908880) (lf 7231925398996240449556) (lf 26940249612297)) (node (lf 93696104730989123407855654) (lf 1135024762163740696) (lf 8560235113882099269700) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 136353267253326) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283625) (lf 14966161456) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 16912449571) (lf 846767996659007526) (lf 14429905047)) (node (lf 1564735) (lf 9150593952646429409308) (lf 1564735) (lf 1564735)) (node (lf 105181121531399715726983196) (lf 122604673818632) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056383) (lf 1098983325056270396) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 1080943082922737680) (lf 107759387836464) (lf 778267)) (node (lf 6241738821) (lf 9298239972726016966702) (lf 6241738821) (lf 6241738821)) (node (lf 15638257863) (lf 1004406080392364044) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 127556167499880) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885902347) (lf 3514795) (lf 7674674273965792755724) (lf 2885902347)) (node (lf 91277957943850287122169870) (lf 116553870114840) (lf 936849884811231288) (lf 91277957943850287122169870)) (node (lf 8929206034056162730178) (lf 8265096210403906191418) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 105014501408806) (lf 16577880243) (lf 16577880243))) (node (node (lf 936828446616682632) (lf 4295254040) (lf 8117414150532183326740) (lf 936828446616682632)) (node (lf 31339772813337) (lf 837755296490618908) (lf 990902975944425546) (lf 31339772813337)) (node (lf 6510256153) (lf 138553095848026) (lf 6510256153) (lf 6510256153)) (node (lf 16980599003) (lf 1044940128856637490) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1117012567442522202) (lf 9002812842170206535722) (lf 6107389979)) (node (lf 96718788228421268019740704) (lf 819750793988456494) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135030266232471708) (lf 765686709819359240) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8657969217) (lf 1044942872669577284) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826959) (lf 981863889644290064) (lf 1098992666072973360) (lf 1826959)) (node (lf 12249052440094292082700) (lf 1008908577555300404) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175145191) (lf 1044912086343999500) (lf 16175145191) (lf 16175145191)) (node (lf 3326257) (lf 6936723444023752441864) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 8560136001704948105224) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8265096187314162008080) (lf 7305793456577180106802) (lf 1368103)) (node (lf 8191291231262545068174) (lf 963883575726948404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 1004403881905946644) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3482023) (lf 891789699281633292) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 116553870213144) (lf 8117477222917199183932) (lf 92487031319405306755432466)) (node (lf 5704818709) (lf 1080977167783411776) (lf 5704818709) (lf 5704818709)) (node (lf 138555110105330) (lf 1044940128319766570) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1220629) (lf 1008913530592428078) (lf 8117513229723985657876) (lf 1220629)) (node (lf 103916399648923) (lf 1008892084880932892) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 9150666037728258162766) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067049149) (lf 1004418177973239864) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 702640710196887568) (lf 990889780730806320) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 116559910174766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9445746397716005126304) (lf 945830694914506760) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260681) (lf 1004423676739420234) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543577607) (lf 3342667) (lf 666609713886167052) (lf 1543577607)) (node (lf 1908903) (lf 9298275985030361579536) (lf 9003001997752602951730) (lf 1908903)) (node (lf 123709085573265) (lf 1008906378532094006) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926084186217) (lf 1044916484390510612) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706443) (lf 3473789) (lf 9002776801278559600660) (lf 13892706443)) (node (lf 33538930286613) (lf 963883575726948376) (lf 7674755369545411149892) (lf 33538930286613)) (node (lf 134704470204565) (lf 1135026961187029056) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 111063492804656) (lf 16577781943) (lf 16577781943))) (node (node (lf 14228299922) (lf 116553870237760) (lf 1044926379994775590) (lf 14228299922)) (node (lf 68723570860061) (lf 7896161312436369653788) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869853) (lf 9150593984532266614870) (lf 6241869853) (lf 6241869853)) (node (lf 1007711) (lf 909832140706365500) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730829) (lf 7822203192758487072784) (lf 936852081955274800) (lf 121508719730829)) (node (lf 129207314800843) (lf 8265105211006091182126) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852597349) (lf 1004393985764278284) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 115455969452114) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3342681) (lf 936825693676109836) (lf 13745036271621)) (node (lf 15771984011) (lf 927837185984806936) (lf 7748515317645549535288) (lf 15771984011)) (node (lf 102158438020455122562727954) (lf 954865381221597242) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 882796792805621798) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849072140) (lf 1008913528579162128) (lf 7305739396888977145876) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 1117015860944044056) (lf 990899677409542212) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 123159530176596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 1004403883919212594) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759301641) (lf 1117005970372755534) (lf 8560199068592405823526) (lf 31337759301641)) (node (lf 516143) (lf 819750793317351470) (lf 516143) (lf 516143)) (node (lf 139103053766869) (lf 12818571312) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 1004411581708681284) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 7822239221555506102288) (lf 990900775847247920) (lf 1319063)) (node (lf 6241738765) (lf 12214255668) (lf 6241738765) (lf 6241738765)) (node (lf 16577781959) (lf 891817738975625228) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 1099005860212703327) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11476770955) (lf 3228003) (lf 9002839847275296391180) (lf 11476770955)) (node (lf 855780147877691534) (lf 131948911951896) (lf 9003002001051137835064) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 9150566947541339553850) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1099000915765919782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 1597464) (lf 7453367392674450538516) (lf 1204243)) (node (lf 66524279136281) (lf 954848888547082268) (lf 8117513262709334491216) (lf 66524279136281)) (node (lf 1549291054145634328) (lf 136355548954736) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846250203) (lf 1098983324385181746) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 702640708586242064) (lf 7231970447087142141994) (lf 14698127515)) (node (lf 680003) (lf 9297978763947629002798) (lf 680003) (lf 680003)) (node (lf 778327) (lf 860285394489851912) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 122608700719172) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830097) (lf 1134986279256588304) (lf 1098993765584617520) (lf 2214830097)) (node (lf 61028197556295) (lf 113254932676660) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925227) (lf 122604942622732) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 828737101985349640) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 8117450172732132589576) (lf 1204363)) (node (lf 10847144907794593103878) (lf 8265105194513416765456) (lf 8117450195821876772914) (lf 10847144907794593103878)) (node (lf 1712209) (lf 1135023662652096564) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1004410478975811604) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3309941) (lf 8560199054298754662412) (lf 1140973579)) (node (lf 133603213598867) (lf 131948912050200) (lf 8560226102284798001212) (lf 133603213598867)) (node (lf 64327672045589) (lf 981901273039798336) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 1099000916034355242) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 138546787147828) (lf 9003001981259928535060) (lf 29139004497941)) (node (lf 138001260109979) (lf 113260167282716) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 8855401042256591503444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 1044940129259290680) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 7600761199080276983824) (lf 882806686598234160) (lf 86322065875085)) (node (lf 127008023044231) (lf 131953073193006) (lf 127008023044231) (lf 127008023044231)) (node (lf 876647) (lf 1004423672310235144) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 111057922941002) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 7453151215494289850380) (lf 4765048839)) (node (lf 1908921) (lf 85766202163224) (lf 7231970454783723536440) (lf 1908921)) (node (lf 123159329751184) (lf 116560447045686) (lf 123159329751184) (lf 123159329751184)) (node (lf 70926084153393) (lf 1098983322371915796) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 909808493555744788) (lf 7600842263877932630150)) (node (lf 11363716799950966136882) (lf 1008922871206674456) (lf 909834884116725828) (lf 11363716799950966136882)) (node (lf 9003002017000365523092) (lf 1117024657037197376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 115461539381296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 14362001443) (lf 9002812839971183280166) (lf 3691192343)) (node (lf 68723570810909) (lf 9150539909450900865052) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767837) (lf 9298276023513268551766) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 1004418178241675324) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 9297942718657935556624) (lf 103361341259824) (lf 8117414157133615939724)) (node (lf 1053962173398212802) (lf 8265123225404600696878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852564549) (lf 105012756086796) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 1099000918718709842) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188963496369373188) (lf 3178845) (lf 1098955282677366796) (lf 1188963496369373188)) (node (lf 1548459) (lf 1008901980485435416) (lf 9002893914660080746552) (lf 1548459)) (node (lf 118211795902611) (lf 1116994970222854202) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896947) (lf 1004417077253636134) (lf 7986896947) (lf 7986896947))) (node (node (lf 114908697059469) (lf 85766403489816) (lf 8117396136133673811988) (lf 114908697059469)) (node (lf 135801968418983) (lf 6862972507520915324956) (lf 1098986069003436100) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 119861129461846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 882803389875388466) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3825410069) (lf 1117009268907638868) (lf 828755793683021866) (lf 3825410069)) (node (lf 35738222010417) (lf 927837185984856110) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709890928797) (lf 630578720997998600) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067577) (lf 936856487451033668) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 102264245534736) (lf 990902974870536240) (lf 1269911)) (node (lf 5436383245) (lf 1008906378532012084) (lf 5436383245) (lf 5436383245)) (node (lf 1908841) (lf 909804096918732812) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 6789032397843495747592) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11476885643) (lf 3178857) (lf 7674692288364302270476) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 12214255640) (lf 7453367414664683094076) (lf 8781505959233624260750)) (node (lf 7852433491) (lf 9298276008120105762874) (lf 7852433491) (lf 7852433491)) (node (lf 66528305913909) (lf 860288695306485802) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570207763) (lf 119859854393368) (lf 8560172037099036901396) (lf 5570207763)) (node (lf 66524816023577) (lf 1134992876326256668) (lf 1044949470007853136) (lf 66524816023577)) (node (lf 67626206978123) (lf 8043735292514105196622) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 882810542673657912) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 837748699420622864) (lf 882798992701292586) (lf 14698111115)) (node (lf 1728707) (lf 8043618181331607306286) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 1004403881100640264) (lf 1827031) (lf 1827031)) (node (lf 1157563659344281824) (lf 909835982755938374) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 4362346521) (lf 119856431841296) (lf 127550597431344) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 123151745286196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 860278798225293332) (lf 16040943819) (lf 16040943819)) (node (lf 3408183) (lf 936823494652854280) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 9002812823478508863496) (lf 155653)) (node (lf 10805813393) (lf 7822347307946563190800) (lf 7305739413381651562546) (lf 10805813393)) (node (lf 114912858267791) (lf 14227767348) (lf 114912858267791) (lf 114912858267791)) (node (lf 1126030764498567338) (lf 105013292957716) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1140957195) (lf 3342697) (lf 7674728317161321299980) (lf 1140957195)) (node (lf 1369129474381430800) (lf 102258876825624) (lf 882808888305942588) (lf 1369129474381430800)) (node (lf 64327135158341) (lf 15033172032) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676543674628493180980) (lf 882798991828877354) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161191059) (lf 963877533110681628) (lf 8117477200926966628372) (lf 14161191059)) (node (lf 67624059232307) (lf 8264979100320919928860) (lf 67624059232307) (lf 67624059232307)) (node (lf 104575551798932480008470554) (lf 8855401038958056620110) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419772) (lf 1004411580903374904) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18143888187405) (lf 963849490866044944) (lf 8117504234619358806058) (lf 18143888187405)) (node (lf 14228693186) (lf 954858784151830574) (lf 14228693186) (lf 14228693186)) (node (lf 6510321697) (lf 882780300131205128) (lf 6510321697) (lf 6510321697)) (node (lf 3285391) (lf 108858899685446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 8560199052099731406856) (lf 1409359877)) (node (lf 12282290311) (lf 9150566924451595370512) (lf 8560199075189475590194) (lf 12282290311)) (node (lf 53331750412305) (lf 1135026961187029044) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 936830092729516052) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3539321) (lf 9002947933666353479692) (lf 5301723143)) (node (lf 1089973376620322962) (lf 14362001432) (lf 990895279363031100) (lf 1089973376620322962)) (node (lf 121510330785941) (lf 981902372551442496) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130803) (lf 122607894986800) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371656237074) (lf 13087752250) (lf 801731996492890150) (lf 83418980840616371656237074)) (node (lf 9224227823600260169882) (lf 131951865233436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 9150593983432754987092) (lf 53332555817045) (lf 53332555817045)) (node (lf 1139548161054572732) (lf 1098983324787834936) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88521223348365) (lf 9150287701274697891856) (lf 990893079265738800) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 8855364992568851546158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990887) (lf 1098953083654496264) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 990906280049344592) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 6789149493632830849036) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 1080949679992307736) (lf 8117414170323392626744) (lf 10994736874783047434250)) (node (lf 1728595) (lf 9150539923744552026166) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 860285396503117862) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26939175837705) (lf 107212047810576) (lf 1098959680723877908) (lf 26939175837705)) (node (lf 65424767508531) (lf 1008923970718318616) (lf 936856481880997956) (lf 65424767508531)) (node (lf 7986667591) (lf 119860592590926) (lf 7986667591) (lf 7986667591)) (node (lf 136905775554793) (lf 7248273456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 15033983072) (lf 7231970444888118886438) (lf 14429642899)) (node (lf 139100906021021) (lf 8855419025868775440412) (lf 139100906021021) (lf 139100906021021)) (node (lf 6241820701) (lf 9298276025712291807322) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 105015977803836) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 954842291477315600) (lf 945863679390810160) (lf 778273)) (node (lf 5436432453) (lf 9150593962542034059310) (lf 5436432453) (lf 5436432453)) (node (lf 6912794663) (lf 860288693293219852) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 1098999268176199772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138699) (lf 3440993) (lf 7231952416195958210572) (lf 1138699)) (node (lf 1433647) (lf 4295393304) (lf 909828287046959160) (lf 1433647)) (node (lf 120410953375891) (lf 136351925076026) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 1044940128051331110) (lf 16443662547) (lf 16443662547))) (node (node (lf 114909770817673) (lf 13086654488) (lf 7305757411287486660628) (lf 114909770817673)) (node (lf 9076653868811560468630) (lf 8855220867485170778140) (lf 8560235117180634153034) (lf 9076653868811560468630)) (node (lf 6510272537) (lf 123159932829786) (lf 6510272537) (lf 6510272537)) (node (lf 8255135803) (lf 1004418177570586674) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378251) (lf 1135024766928781398) (lf 990885382684278826) (lf 1946378251)) (node (lf 96718788228421268288241712) (lf 1080959575597154350) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9298167940976811344028) (lf 747672311309844488) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034785) (lf 1004423676336767044) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564823) (lf 927820693310537744) (lf 990906273405468720) (lf 1564823)) (node (lf 6241689613) (lf 12482723892) (lf 6241689613) (lf 6241689613)) (node (lf 1621361844068098150) (lf 990868890211549196) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178801) (lf 6789068426640514777096) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 7231970428395444469768) (lf 155655)) (node (lf 319523) (lf 9298086833846011674640) (lf 7674692309255023198258) (lf 319523)) (node (lf 131405532717199) (lf 16107044916) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389533805) (lf 1004400583371014164) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 882782500026875916) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1135009369000722456) (lf 891816087560699964) (lf 1466419)) (node (lf 7852499029) (lf 954876376337989696) (lf 7852499029) (lf 7852499029)) (node (lf 139104664576213) (lf 945860936517435434) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 8560226080294565445652) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 10469507100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 9150566958536455831630) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 936849883938816056) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 1116971880478343184) (lf 882803388063301680) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 1116988373153087534) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1153045214564942032) (lf 909801897895477256) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178761) (lf 936859779543466058) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 936823496532164616) (lf 4630683653)) (node (lf 1035927981531652230) (lf 9298167898639304491024) (lf 8560226096787239862322) (lf 1035927981531652230)) (node (lf 7583965201) (lf 837769590544482358) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 990873288258060308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3391869) (lf 6936723450620822208532) (lf 11745239183)) (node (lf 33538661834773) (lf 16643981336) (lf 7453376426261984362564) (lf 33538661834773)) (node (lf 134705007206597) (lf 1008926169741606976) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 107758515421232) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 524323) (lf 909818389160394790) (lf 117108525670547)) (node (lf 68723839311931) (lf 7896134290838605381660) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 8265123247394833252438) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 1004410481660166204) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 6862972500923845558288) (lf 882808885621522480) (lf 103914386137229)) (node (lf 5302214667) (lf 8855392014166615818286) (lf 5302214667) (lf 5302214667)) (node (lf 1990851) (lf 1004384090159480844) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1098992666073096272) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 846753699786522636) (lf 13356032135)) (node (lf 15772016811) (lf 837765192095219736) (lf 7305793459875714990136) (lf 15772016811)) (node (lf 102158438020456222141603906) (lf 9298276005921082507318) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541456) (lf 860290894061338662) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 44533509398537) (lf 13087408144) (lf 9002812830075578630164) (lf 44533509398537)) (node (lf 93696104730989123407855638) (lf 1008926169741606936) (lf 945863681135755332) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 138552290541646) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 134153237332016) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 16912449603) (lf 7674728331454972461094) (lf 963870385950048390)) (node (lf 532543) (lf 9298167905236374257692) (lf 532543) (lf 532543)) (node (lf 123709890978005) (lf 122604942254092) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 1099000917242314812) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 1134986279256490000) (lf 1098986069003108400) (lf 188431)) (node (lf 7315480645) (lf 9298276001523035996206) (lf 7315480645) (lf 7315480645)) (node (lf 15638257831) (lf 882810539720867852) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 127550597431391) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033517067) (lf 3539297) (lf 8117396131735627300876) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 117653515960344) (lf 9002947957855609290808) (lf 91277957943850287122137102)) (node (lf 8043744303020015894674) (lf 9150539925943575281722) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 91266713640998) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155233932) (lf 4496818200) (lf 8560136008302017871892) (lf 936836693155233932)) (node (lf 66524279136309) (lf 85766202359836) (lf 1044946171472969802) (lf 66524279136309)) (node (lf 8120868889) (lf 131956428636256) (lf 8120868889) (lf 8120868889)) (node (lf 16980598971) (lf 105015306715186) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 1117015865977405536) (lf 6936804527508742930474) (lf 10537361555)) (node (lf 565315) (lf 100067235512366) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 105012487651336) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 1044957722250641476) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 1008885487811166224) (lf 990907372917112880) (lf 8191210140627507527822)) (node (lf 12249124504285802479628) (lf 1080966172666970164) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16712016103) (lf 1044957718492545036) (lf 16712016103) (lf 16712016103)) (node (lf 3162419) (lf 765686706665242632) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 846751503984590856) (lf 1138823)) (node (lf 56628540203047) (lf 8855391997673941401616) (lf 7453367409167124955186) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 981901273039798324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 860290892853379092) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279629) (lf 3539313) (lf 7674755338759085572108) (lf 10537279629)) (node (lf 102816619585683) (lf 117653516058648) (lf 8560199080687033729084) (lf 102816619585683)) (node (lf 7852433429) (lf 1117005965339246656) (lf 7852433429) (lf 7852433429)) (node (lf 136355885498580) (lf 105014769844266) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 15944596496403) (lf 1116999921649516590) (lf 945837292856688660) (lf 15944596496403)) (node (lf 138001394393267) (lf 1080949679992602652) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855819) (lf 9298239990318203011150) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 990896933730746424) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 6862891436130552741904) (lf 97863783039024) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 117659421818926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564843680) (lf 1004418174752014344) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293449) (lf 1044946177043005514) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 6789068428839538032652) (lf 2617319431)) (node (lf 15637880999) (lf 783712100156669976) (lf 1044932977333436466) (lf 15637880999)) (node (lf 132505178595473) (lf 1080963973643763766) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 105013293449236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 3506557) (lf 828743699055116308) (lf 11745222791)) (node (lf 64325524332597) (lf 981897974504865816) (lf 7748542345840383574084) (lf 64325524332597)) (node (lf 1098999269653364932) (lf 1080987063388209216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 122609103093808) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 136352529055808) (lf 91266713255974) (lf 116558702747794)) (node (lf 35738221977629) (lf 8043735265026314502172) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605853) (lf 9298167937122211463254) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 1004413780195098684) (lf 974959) (lf 974959))) (node (node (lf 6936696433977169445004) (lf 7895990169053459496976) (lf 945859281344233520) (lf 6936696433977169445004)) (node (lf 120410416439435) (lf 8855401021365870575662) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047258181) (lf 860280996711710732) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 122609640243282) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 990868890009862156) (lf 9739988966106397196292)) (node (lf 102816082649227) (lf 954858784151683096) (lf 8117450199120411656248) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 981886979388473402) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 1004410480183771174) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072136) (lf 1116999919636250640) (lf 7453313349478921994260) (lf 82209907429036952849072136)) (node (lf 101717107957911) (lf 1135030259721961496) (lf 9003002007648207601732) (lf 101717107957911)) (node (lf 999917328870719638) (lf 131955623329876) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 860290894866645042) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910025) (lf 963886881576763476) (lf 8560226090190170095654) (lf 1677910025)) (node (lf 1564859) (lf 837765192095268910) (lf 1564859) (lf 1564859)) (node (lf 121510733455517) (lf 105015977697340) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 909834889686761540) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 8855256889685120040976) (lf 1044943972181000240) (lf 1319055)) (node (lf 7315480589) (lf 954863182198259764) (lf 7315480589) (lf 7315480589)) (node (lf 16577781927) (lf 891789698409218060) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 134153237332076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624254603) (lf 3260771) (lf 7231970430594467725324) (lf 13624254603)) (node (lf 1071961176664260774) (lf 136347495333912) (lf 1044936275868319800) (lf 1071961176664260774)) (node (lf 1744981) (lf 9298140900131284402234) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 105014769352746) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 113262784528408) (lf 7674728321559367811092) (lf 1543675923)) (node (lf 35737953542169) (lf 981870486713958428) (lf 8560235120479169036368) (lf 35737953542169)) (node (lf 1549304248285167640) (lf 138554572243056) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846250171) (lf 1099000916571226162) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 783705503086870544) (lf 8117414162626811232298) (lf 12550627475)) (node (lf 1614019) (lf 837765192497971246) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 1004400582565707784) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 1098986074036666436) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346525) (lf 113259361976336) (lf 1044956066809086000) (lf 4362346525)) (node (lf 43435743043599) (lf 116553870213172) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742795) (lf 1098983321835044876) (lf 7315742795) (lf 7315742795)) (node (lf 3391797) (lf 846751500763267080) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3195205) (lf 8560172030501967134728) (lf 1597579)) (node (lf 10847144912192639614982) (lf 8855401004873196158992) (lf 8560172053591711318066) (lf 10847144912192639614982)) (node (lf 6510223439) (lf 981902372551442484) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 891794096455729172) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 3342709) (lf 909804097791148044) (lf 1140973575)) (node (lf 102266796662930) (lf 136347495432216) (lf 936852083834486844) (lf 102266796662930)) (node (lf 64327135043605) (lf 1008922871206674496) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 105015306240048) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 107214598045750) (lf 1044916484659019796) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 116558702215196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 9150548947436481200212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 1044936275599810616) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 103914386186389) (lf 7822122127965194256400) (lf 891813885987192880) (lf 103914386186389)) (node (lf 1035945575865442498) (lf 136351119769646) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 942183) (lf 1044909887320743944) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 122609103372362) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 7674512144379207122956) (lf 9597689991)) (node (lf 1908873) (lf 10469212184) (lf 7305757431078695960632) (lf 1908873)) (node (lf 131955422773392) (lf 123157516910646) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129454063665) (lf 1099000914557960212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 3408255) (lf 936830091722620948) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 1080980466318344216) (lf 9002920942854914785348) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 1135039055815114816) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131065) (lf 122609640030256) (lf 8121131065) (lf 8121131065))) (node (node (lf 5838675991) (lf 14362894422) (lf 6936804525309719674918) (lf 5838675991)) (node (lf 11658900736126696767540) (lf 9298113862040845713436) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8389402717) (lf 8855446081551400173658) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 990896933999181884) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 819734300642934800) (lf 1098981670956531760) (lf 8117414155484147122316)) (node (lf 981897982089117834) (lf 8855419035764380090414) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 122604942131212) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1044956072647655516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496839159814) (lf 3293533) (lf 8560090967907697573900) (lf 1188963496839159814)) (node (lf 1400973) (lf 1116988373152940056) (lf 891813888537444408) (lf 1400973)) (node (lf 133605361361107) (lf 1135009369000771642) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 1004418176765280294) (lf 8255332403) (lf 8255332403))) (node (node (lf 114908697059465) (lf 107212852920344) (lf 8560117993903508357140) (lf 114908697059465)) (node (lf 7010591510958326464662) (lf 783712101364776988) (lf 909835983628353606) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 123159664394326) (lf 6510272597) (lf 6510272597)) (node (lf 2056315) (lf 1004410480989077554) (lf 2056315) (lf 2056315))) (node (node (lf 3825410057) (lf 981902379597906006) (lf 846770192460939306) (lf 3825410057)) (node (lf 70922862567481) (lf 954858784151732270) (lf 70922862567481) (lf 70922862567481)) (node (lf 139103322218653) (lf 1004379691844468744) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 936856481008582724) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 7822257235954015617040) (lf 1044946171204288560) (lf 1269903)) (node (lf 7315628113) (lf 1080963973643681844) (lf 7315628113) (lf 7315628113)) (node (lf 13282196226605860044900) (lf 1004413776973873164) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 7231754255613330292744) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13624369291) (lf 3211625) (lf 7748479264659274694668) (lf 13624369291)) (node (lf 35737416622097) (lf 954863182198259736) (lf 7674728343549600366652) (lf 35737416622097)) (node (lf 5704933397) (lf 13825065024) (lf 5704933397) (lf 5704933397)) (node (lf 68727329169461) (lf 1004403883382341674) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570453523) (lf 123158389325848) (lf 882786898073387028) (lf 5570453523)) (node (lf 16711622839) (lf 7822239228152575868956) (lf 9003056057440805912656) (lf 16711622839)) (node (lf 51133398212635) (lf 8265096221399022469198) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366077) (lf 882806688410271800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 79169132363792) (lf 7748542331546732412970) (lf 14698373275)) (node (lf 1613893) (lf 8264979110216524578862) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 860290892048072712) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1004418178912763974) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 123154966773776) (lf 1099005860212703280) (lf 6509830169)) (node (lf 114912858300615) (lf 131948912050228) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943787) (lf 747678908379611156) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 990866690986606600) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 6936804508817045258248) (lf 286725)) (node (lf 15100813469) (lf 7896134284241535614992) (lf 7674674294856513683506) (lf 15100813469)) (node (lf 131405666967695) (lf 14362001460) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930667) (lf 81370236190740) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946263563) (lf 3178861) (lf 7748515293456293724172) (lf 1946263563)) (node (lf 1369155863667154990) (lf 12482723864) (lf 9002893916859104002108) (lf 1369155863667154990)) (node (lf 46734814781461) (lf 16107044928) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187076642734132) (lf 1004410480452206634) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 8560199058696801173524) (lf 12013723795)) (node (lf 33539064422427) (lf 8855274910680699322396) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357961242) (lf 9150548944137946316878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 909832140437930040) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 981863889643962384) (lf 8560226092389193351210) (lf 33537050976269)) (node (lf 14228693186) (lf 963865983540789294) (lf 14228693186) (lf 14228693186)) (node (lf 106390194929471084095471648) (lf 1004410478170505224) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293443) (lf 122608834936902) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 909801898767892488) (lf 4630585349)) (node (lf 15503646887) (lf 9298140877041540218896) (lf 909824988512075826) (lf 15503646887)) (node (lf 62127843434513) (lf 1080987063388209204) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 945860935041040404) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3187075) (lf 945832894810177548) (lf 5301985295)) (node (lf 33538930286643) (lf 14630469656) (lf 9003002003250161090620) (lf 33538930286643)) (node (lf 134704470319301) (lf 1008923970718318656) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130791) (lf 105015977410608) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840614172431630340) (lf 963877535123947578) (lf 828753594659766310) (lf 83418980840614172431630340)) (node (lf 1548349) (lf 136349911810076) (lf 1548349) (lf 1548349)) (node (lf 6510321755) (lf 9298167936022699835476) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609204125884) (lf 1099000916973879352) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506840682645) (lf 9297861653864642740240) (lf 1044936275599491120) (lf 121506840682645)) (node (lf 1663051) (lf 9150512897748741242926) (lf 1663051) (lf 1663051)) (node (lf 1892547) (lf 1099000913752653832) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 990906273606893648) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 6789167508031340363788) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 1116978477548142616) (lf 8560136028093227171896) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 8265105215404137693238) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419314385) (lf 1004400584578973734) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 44531361882121) (lf 819734300642795536) (lf 6789203541226405904404) (lf 44531361882121)) (node (lf 65424633258023) (lf 1080981565829988376) (lf 9002947964452679057476) (lf 65424633258023)) (node (lf 5839052823) (lf 123159127523406) (lf 5839052823) (lf 5839052823)) (node (lf 136905775554745) (lf 12818677808) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 16107724912) (lf 7674692302657953431590) (lf 12282159239)) (node (lf 16980091037) (lf 9298140883638609985564) (lf 16980091037) (lf 16980091037)) (node (lf 68725718556701) (lf 9150666047623862812768) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 103361341546556) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 963849490866274320) (lf 990899676335603760) (lf 221207)) (node (lf 7315529803) (lf 9298167915131978907694) (lf 7315529803) (lf 7315529803)) (node (lf 16040927463) (lf 1004403881369075724) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 1098999263142862940) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2885787659) (lf 3473761) (lf 7305739392490930634764) (lf 2885787659)) (node (lf 26941189349415) (lf 426008) (lf 8117504242315940200504) (lf 26941189349415)) (node (lf 133605092909203) (lf 138550948364346) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 1044926379995160614) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 107214597963800) (lf 7453331363877431509012) (lf 720655664502898824)) (node (lf 1515577) (lf 9150368772665060474908) (lf 945866979670638666) (lf 1515577)) (node (lf 8120885273) (lf 131956025983066) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 990896933328093234) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 1008926169741606947) (lf 1098971775351783466) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 1135002771930906670) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520860) (lf 1004393985495842824) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034753) (lf 1044942872669356095) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826967) (lf 954842291477413904) (lf 1044949469739221040) (lf 1826967)) (node (lf 7315431437) (lf 927843783054671924) (lf 7315431437) (lf 7315431437)) (node (lf 1621361844068098148) (lf 1004423672578670604) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3211569) (lf 6936642379230459625480) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 7674692286165279014920) (lf 155659)) (node (lf 352291) (lf 7896161305839299887120) (lf 8117414167024857743410) (lf 352291)) (node (lf 131405532684431) (lf 16643981364) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501029) (lf 860288693830090772) (lf 8389501029) (lf 8389501029))) (node (node (lf 86321394720907) (lf 3375473) (lf 9002893890470824935436) (lf 86321394720907)) (node (lf 32439284441139) (lf 524312) (lf 7674755365147364638780) (lf 32439284441139)) (node (lf 6241820693) (lf 963883575726948416) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028053) (lf 990896932791222314) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 13087653934) (lf 936830093601931284) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 954848888547180572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 9298140911126400680014) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 1004417078461595704) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85835946946058649289785356) (lf 1134986279256260624) (lf 936846584397054000) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 1135002771931004974) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1013431976714698912) (lf 1004413776705437704) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211529) (lf 945866978798223434) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3342663) (lf 9003001974662858768392) (lf 1105927)) (node (lf 1515687) (lf 9150666003643397701648) (lf 936846586276347954) (lf 1515687)) (node (lf 62128917192721) (lf 9297996782744185028662) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1004423673115541524) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3416479) (lf 9002758786880050085908) (lf 13892722831)) (node (lf 64325524299827) (lf 16912449560) (lf 7674737355146901635140) (lf 64325524299827)) (node (lf 121510330671253) (lf 1080983764853276736) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 122608700391472) (lf 16577880247) (lf 16577880247))) (node (node (lf 10470203538) (lf 1597504) (lf 936839987327270950) (lf 10470203538)) (node (lf 33539064504349) (lf 8043708243428550230044) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 9150566962934502342742) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 891817742196850748) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 783705504295010320) (lf 891816085010481200) (lf 121506572181645)) (node (lf 50033081278475) (lf 9150539919346505515054) (lf 50033081278475) (lf 50033081278475)) (node (lf 133056612319426) (lf 860278797688422412) (lf 133056612319426) (lf 133056612319426)) (node (lf 3326229) (lf 990907373118521426) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3211609) (lf 882782497342357516) (lf 7305658333200028598407)) (node (lf 12550758539) (lf 95661806960664) (lf 7453367412465659838520) (lf 12550758539)) (node (lf 102157552558725185994768402) (lf 12482773050) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731804368) (lf 1004406082137194534) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 82209907356971112272592904) (lf 927848735286345744) (lf 6936804515414115024916) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 1117012562409111576) (lf 9002956971651933814852) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 117661971955796) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 134155384815664) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13745439023113) (lf 16913031292) (lf 8560172046994641551398) (lf 13745439023113)) (node (lf 516155) (lf 9150666010240467468316) (lf 516155) (lf 516155)) (node (lf 139103322218715) (lf 105013293342740) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 891820491177246788) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 819734301314039824) (lf 936857579513495600) (lf 86441664369572614215221262)) (node (lf 5033730061) (lf 837769590141796404) (lf 5033730061) (lf 5033730061)) (node (lf 16040911047) (lf 882782499154460684) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 127558314983528) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597722763) (lf 3162467) (lf 8560117989505461846028) (lf 9597722763)) (node (lf 131403384971431) (lf 119852807651352) (lf 9002956965054864048184) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 9298113878533520130106) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 122606687453222) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233928) (lf 13086752792) (lf 846758101054357524) (lf 936836693155233928)) (node (lf 35737953558553) (lf 10469408796) (lf 9003056054142271029322) (lf 35737953558553)) (node (lf 8120967193) (lf 136354475212896) (lf 8120967193) (lf 8120967193)) (node (lf 16846315739) (lf 97863783407666) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 1135030264486920288) (lf 7231952432688632627242) (lf 10537361547)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 794719) (lf 74773166424072) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 107764958199876) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 1080943082922835984) (lf 1044950569250865200) (lf 1318945)) (node (lf 1695823) (lf 1135009369000722484) (lf 1695823) (lf 1695823)) (node (lf 16712081641) (lf 105012756578316) (lf 16712081641) (lf 16712081641)) (node (lf 3227955) (lf 6936741458422261956616) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 7453367386077380771848) (lf 1204359)) (node (lf 10846928735012479320070) (lf 9298113855443775946768) (lf 7674728338052042227762) (lf 10846928735012479320070)) (node (lf 8781650092566125265038) (lf 1008922871206674484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 1004406080929234964) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798154) (lf 3178869) (lf 7748542315054057996300) (lf 85771571798154)) (node (lf 133603213631667) (lf 119852807749656) (lf 909830486070214716) (lf 133603213631667)) (node (lf 64327672045637) (lf 1135020364117164096) (lf 64327672045637) (lf 64327672045637)) (node (lf 138554908754132) (lf 122606955888682) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 29138736029715) (lf 117660831105076) (lf 9002956945263654748180) (lf 29138736029715)) (node (lf 138001394393243) (lf 1116978477548437532) (lf 138001394393243) (lf 138001394393243)) (node (lf 120410684874907) (lf 9298276019115222040654) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719037) (lf 990893079467360312) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663780156267462668) (lf 702640711002193936) (lf 1098976173398310960) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 119858445107246) (lf 127008023109831) (lf 127008023109831)) (node (lf 843877) (lf 990896930509520904) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 1044957722653294666) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 6936642381429482881036) (lf 4764803079)) (node (lf 15637733513) (lf 85765396856856) (lf 9003056040948131495986) (lf 15637733513)) (node (lf 132506252353681) (lf 1116992771199598646) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 81371108990996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706439) (lf 3539325) (lf 846758097833033748) (lf 13892706439)) (node (lf 64325255864341) (lf 1008919572671741976) (lf 8117477227315245695044) (lf 64325255864341)) (node (lf 990909030104334484) (lf 1117015860944044096) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2039929) (lf 114362027737136) (lf 2039929) (lf 2039929))) (node (node (lf 14228357269) (lf 13826023502) (lf 1098969576328527910) (lf 14228357269)) (node (lf 68723839311925) (lf 8265096193911231774748) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321749) (lf 9150666042126304673878) (lf 6510321749) (lf 6510321749)) (node (lf 974943) (lf 936852082962071612) (lf 974943) (lf 974943))) (node (node (lf 8117288054694580748428) (lf 8264925050528321617936) (lf 990895278289027120) (lf 8117288054694580748428)) (node (lf 129206509461643) (lf 9150548926545760272430) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852630117) (lf 765688908842614796) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 1098993770618060882) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 1044912086343614476) (lf 9739988966106397196292)) (node (lf 129205167022219) (lf 963865983540641816) (lf 8560172056890246201400) (lf 129205167022219)) (node (lf 120410953392339) (lf 1008908577555349562) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 1004411579695415334) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849055752) (lf 1135014318145765392) (lf 7674674278363839266836) (lf 82209907429036952849055752)) (node (lf 135802102669491) (lf 1117024657037197336) (lf 1044942872938086468) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 136353669906516) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 1004406082942500914) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31337759285257) (lf 1008922871206674467) (lf 936839989206581286) (lf 31337759285257)) (node (lf 1564855) (lf 95661807009838) (lf 1564855) (lf 1564855)) (node (lf 139103053766813) (lf 122609640030271) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 909834883244310596) (lf 1827007) (lf 1827007))) (node (node (lf 1564833) (lf 9150404794865009737744) (lf 108858899480624) (lf 1564833)) (node (lf 6241787973) (lf 963870381587218484) (lf 6241787973) (lf 6241787973)) (node (lf 15503777959) (lf 1004411577950584844) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 134148204101727) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11476787339) (lf 3309923) (lf 7305757406889440149516) (lf 11476787339)) (node (lf 1071961176664260750) (lf 138546787024920) (lf 1098979471933669432) (lf 1071961176664260750)) (node (lf 6241820755) (lf 9298167921729048674362) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867093) (lf 122606955397162) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1812111379) (lf 116561319460888) (lf 7748515297854340235284) (lf 1812111379)) (node (lf 66524816023605) (lf 1008892084880834588) (lf 990906274479308880) (lf 66524816023605)) (node (lf 1794139) (lf 138555109113976) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 860290895269298232) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 79168327057424) (lf 7674728333653995716650) (lf 14698111123)) (node (lf 1630403) (lf 102266258800686) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 860288693024784392) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 1098986069003329604) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830173) (lf 116557896908816) (lf 120953527566384) (lf 6509830173)) (node (lf 100949364644900102929465414) (lf 117653516058676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 1098955282677751820) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 882780298319101960) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 882780301003620360) (lf 1597587)) (node (lf 12282355879) (lf 9150548910053085855760) (lf 882803390747803698) (lf 12282355879)) (node (lf 7583965263) (lf 1008923970718318644) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 1004411578487455764) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3252619) (lf 9002920912068589207564) (lf 3154255887)) (node (lf 133053390700723) (lf 138546787123224) (lf 9002947960054632546364) (lf 133053390700723)) (node (lf 102762974726246480931749908) (lf 1080980466318344256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 97862910623792) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 13087719478) (lf 9003056024455457079316) (lf 46732801155093)) (node (lf 9224227824150620029098) (lf 117658213859356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 8265123246295321624660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975676) (lf 105015709368376) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121506572230805) (lf 7895909104260166680592) (lf 909828284765110320) (lf 121506572230805)) (node (lf 963883583311200390) (lf 138550143057966) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 942187) (lf 105012488142856) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 1098989367538212938) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 8117234002149041668108) (lf 10134560903)) (node (lf 15637880969) (lf 954848888546885656) (lf 7453331383668640809016) (lf 15637880969)) (node (lf 1080987069898670224) (lf 131953610063926) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991999184976) (lf 860280998456541222) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9346855575561) (lf 3506559) (lf 945837291111579668) (lf 9346855575561)) (node (lf 11363716799950966136852) (lf 1117009263874179096) (lf 7748569367438147846212) (lf 11363716799950966136852)) (node (lf 1761367) (lf 1135043453861691456) (lf 1761367) (lf 1761367)) (node (lf 8658034793) (lf 120959097602096) (lf 8658034793) (lf 8658034793))) (node (node (lf 3691175955) (lf 14631329882) (lf 7231952430489609371686) (lf 3691175955)) (node (lf 11658900734477227950108) (lf 8265105201110486532124) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6510321693) (lf 9150593986731289870426) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 990895278490615868) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 837748699420852240) (lf 891820483057057840) (lf 8117414157133615890572)) (node (lf 1053955576127045770) (lf 9150566940944269787182) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7047274567) (lf 860285394758287372) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 1044956066809110620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188963496839159812) (lf 3318163) (lf 801717706734059532) (lf 1188963496839159812)) (node (lf 12684976269) (lf 1135002771930857496) (lf 7674755362948341383224) (lf 12684976269)) (node (lf 120410819158163) (lf 116560715481146) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 990896932522786854) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 107214061027352) (lf 828743702544842772) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 8117504252211544850506) (lf 9076653869361651925158)) (node (lf 8120885333) (lf 131955757547606) (lf 8120885333) (lf 8120885333)) (node (lf 8389615707) (lf 891817741525762098) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 1008923977362178134) (lf 882798990016774186) (lf 84626873552489231146975240)) (node (lf 35738221944865) (lf 963865983540690990) (lf 35738221944865) (lf 35738221944865)) (node (lf 139103053717661) (lf 666607518017028104) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 945863680263340100) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 8855274904083629555728) (lf 111057922768944) (lf 1564827)) (node (lf 6241787917) (lf 1116992771199516724) (lf 6241787917) (lf 6241787917)) (node (lf 13282196226605860044900) (lf 936825694683004940) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 7453115184498247565320) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624500363) (lf 3228009) (lf 846753703007846412) (lf 13624500363)) (node (lf 62126769446959) (lf 1008906378532012056) (lf 7748515319844572790844) (lf 62126769446959)) (node (lf 51132995625029) (lf 14227767360) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 860290894329774122) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10134659219) (lf 136352529055768) (lf 9002893894868871446548) (lf 10134659219)) (node (lf 16644513974) (lf 837755296893321244) (lf 1098992666073202768) (lf 16644513974)) (node (lf 67626072694859) (lf 8855392031758801862734) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329235005) (lf 1004410481391730744) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 9663873040) (lf 8117477213021594533930) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 8855274920576303972398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1843297) (lf 846751503112175624) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 990900776048754758) (lf 3187075) (lf 3187075))) (node (node (lf 4362346513) (lf 131951059927056) (lf 134148204101680) (lf 4362346513)) (node (lf 131405666967755) (lf 136347495432244) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 1004393986301149204) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 74774038839304) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p38457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c1bf446f8ce211baa03c37b06ea12e2a02c16f012606d2a01c7710e3d500671e8fbb090e3de29ffd1cd218a121c8f9446f821e11ba9fec3790c0616ba190c35506414fee2fb80670b42091443c87df90161f7a9fcc10508e14fde2bc857b08d54fd62ea85d10eb14fce124831ea7e30a045c64c6d967631b41958ca0a7df0dec082846ea7db1bb419053838ee24e0a9f5c37b08dd4fa62df80370bc6016c413c8830f2b217c3ca47e18c86209c3f0465b813e09b2163c5c30cb60b1c2d0821d0f1621e2191c35506454f9e1aa86ed06454f960b881baa7c7157422153e18eb619e438353df840a0254076427986b209e29eec5b50bc54f6e13a93d98c5218942d753d7898213d29eac20f00ce091a9e7c4e709ca33ba84cd099279e42241e690a8a79f42649e783cb21194f4e2da837ea7a308bc170822ca79f0f4484cd09d21320f8c8414fdb89ce2ffe5ce8c8904fa28025efcbdf1fe6031c8254bdf819203347ed4a75a16a05647f94a619506298453a8bd105f62f7a53ac2ef05e62ffa530ca8314ea29841788a64a79b1d1439d86d8a7970d5433186670649488e1e983cf25a545fe1aa86630cce0c7a439c20f00da091a411c85f10451eb642f87ac8fb720943d7c80b0f5d1e8609081928d43488c181917e882b15dc21980af082904fe21782010ed215bc30b8353013e0c0443088671176224c3e087e111721e8444893c904da034c06a86410c86090c2e0803500ce008c2fb85b1048e1f743ed885f113e1e1c43987d10026168410e813f0d42073c39c81610dba0c8a9e4c61706a60a0404f826aa78f1d841b353c58ade1da42178586801302540498009008a00829e1d04f04c246b29e0d3a10ede1d629dfc3770afa15ec1d253bd82b2125409347ed80da0912078c8a70fd903ae07881d501d54eee0ac90b881d302bc07453b9821e11ca166c35105994ede3c7881ca76b009c0119084a7670ddc02380b907494ec6010933905320b829d7c07507794eb60b9816f07794eae2bd933b004205b40f653a991761f829d3c56f0b0e06449d2c863274722bc3db53a18dd21b9c2d753978bf618b2971c075077d47668f483cd23b1425684a92c5272e4aca84ad095079e0f348515095a5c60f9c84a539f8bfe0eec37785aea047406481683cd20454e760e480d2a7371bac2ab8722a73305a4284539787aa0f34842539580ea0f029c9c6ef08ba14729c8c557068e09ca9c7d38f258a0f94851538f87c60fa484250a1a1424bdc1f392c0a71715bc101938b0b0e4e3640a886990d621a29c5c20306d54e263e68020a70f1b940b5830ca70b0d5437a93838c361d629c0c5770ab616429bfc57906aa1bdc3ac537d8d1e1c829bdc671021e0a820dfc6610b5e1a9c34a41bd837a07440df53798562127407c8128a6ef171401d8392a6eb01ec2d385a304b205d4010478f91521e3a9b9c6210c991b6e08181ad025d1b5e36d873d0dad4dc63bf881aa6df1bec24d8684a6db207c445c89f11154dae37e8684a6d31ad40a582e0a6cf18bc21e5365802a018a1c1c01d07054d8e35a814b09ad1eae44687aa8f87073c42b88af0f854d8636286cb0eb14d7630f864ca6af188413c530b8dd614722cac5770b29211e1bc88468ca31f34097464b8c961cfc32848478c0601fc1df48298dea0c7a3e7c5af0c5a198c3ac47cd820203fc0f640038186000c9a5802723951e0e2f18727a6ba1f32001c0c3013e014c05080bd0132000c423472586b218ac13c427786b209da343c57d0c561062004c19b034a024c0f680ff001109ce392873b0e4d002604b802103360694985400780960082001c2732696009c01290b9004e09747558eaf22be000c3ec87830f9e20a4003800922561a1c8df819b034a024c1bb804d03da03fc01047d58afa1052139d34b004e09747559357042609cc528478b8f161f52447c7d3105b217c41648279176223a3bfc77f104d001e00380010b82086a9afc82726bb229c43d438586ea0e123ebc8a70fad000e00380030bee0912343c027004a001c00190b9225609748e5915f0bee09143eb877f112e1a1c8e68097003601d409a91c109624d461e891c68d0f472c2d88261235a1bf404b801b045e04d48cd84750d760ad4343484781864d2c9a847858f0a211a004c00900024d6e2df8390a6b3178c43ec78310f94d5e01391c9046644aa9aac78310514d4e35c905aa6a3009c011904ea69f22a43e7438589660e129a6c35904e54d2e1ba8382a6931f3c45487d8a68f229c3e647ef8fde4d1644f87daa68717042f1534181ae4cfe433933d91261e8299dc1450292008299cc1470286008299bc6eb02e6147299ac09f04fa03521b4c34d06d14cce08182a0986f01840104a83950630dc17c82ed14f130de5418c3705d62a72541c2f705d20bd45414ac989d613a426e8ac8a66318f431c9274a0530f8c814532f82064cb633382a0a657074c0ed81baa65305bc0b983c0a64f4c9c93283e7249d4c9e1ea83cf24b14c961f3927aa64700642d3822ca64307540ee81baa63f0b4c17f531d8b4a0a5c116531b8e861cec1278322a633040c01085ad05454c5e13f89ad850626b298ad3150c7218d48dc5315a37618f49545313a61e4c46676842b13fd4c3e214841f198d4c36022930b809207b2984c27f050626e2983c4790916444a982c20306cd) (ReplayFast.packedGroup 6 0x529e3b094a586d2528e38494a19132203aa4fc0af27bd52762a78590a9371b941d48508a93309343025497a6720b8aa4ac0a707f5524e20d858ca9231bdc290548f82c6064aa46c0910041522e290851f08ae15aaa3cd47909b552260b3854103ee218c9d180890329521e217828328a5514630a9450a90b09f404f948386d25164069547f8de251faa40c0ab01dd51fe0ba829b064951de30b827f28ed51f6056947b849209daa3cd37b064951dea2e9467912a190245bc60d0eba15240b486df07521c24a3385088f7f1efc45b47bb832a1eec0695419a832161a9ced39d032951d6103855d0b2551ce1038594a8e305cc28f546f8c2a0fe2a36c5d7074551ae0b4853528d31b7c2845467901622d2a32c17d0dee147aa31c11d032551863a684d8a8bf07dc2c3545d83ea516e3b58368a8b31e8c40a5457815a09daa2ac55d289151160569444a8a71db41b4938da71a161aa28c0a107f1513e1ec904e912b205c44a544d84121642a25c2090b291ece3d98814a893081c2c85447906e1e72a22c62104ed510e3158276a85f186413653ffa83e4ffa7fbcff7092240023ddd33d0f75508e3c28820a8331c24a06c89910c54fee41187c8a7e71f7c3e553dba352466c1f3904aa7a721d443053c7807a00fc0f653bd8f0e1f229a0c42f26824f129d8c1cf10ed1e9606986410f4a22529d3c61f082d4e7e2dd942ea7331b7c451538f8c4209d29c5c10f0ce20a8a9c1c8990e194df604180ea827f0d5409f5379841e4fea9b7c35727610b1e10682c6a6b70d649ed533583ee4e9a982d41f2819488e01293bca14316dc9b748c1869a4e2a45fd38f214122f62bb9422917715e4a0c48b987aa488a457c02727a522b637493828cb70d4c32d48a986b24fca453c34d278d1fb62fc87ec914715c49cc489f86de4d6a449c379273d21ae016937890bf1dbc9be436b869a0daa135c35304d5091e1078246848b083c12243b186e20ec242cc1ff2669161e2b78586871b0dbc1c6439386de0e4a167c351059d0876106821c8433083410c421b841a086a10bc20d042d09b61a9826c85a30d4416842cb86a20b2a164c35105910c2e1a7830a852708441494819869a4c121b3c34d06cd0d961a6836486c70d341b1445186e611421c7c36f071d0e461b78390872b0dbc1ca444d86e6113222ac37308a9113e1b9844e8a0b15c428245098ae214221fcc57507f1140e2b885028f8b20643e248179032205a400c81910011e9640c87a4839f21ac0e747bd90d61ef241fc86b107d202e43588588f4721ac3d147b390d61eca009c80b00251fae40587ea8f2f202c3cb47f190161fc23c3c85f0f0d217642f885c9123224c448483d912620f2425c8a310951fde45187f6913322bc4564857915e215a41ac8af1069201645788048feb22bc3fa4875917621d23c4c8bb0f11215645d8854906f22ec41b48039176200a3fcc8bb0ff12236446889890a3223442847e9913e1fa23cdc89f0f35213e454884e8fcf22a43f3486f914e21ba3bec8a70ef9210e45388428e73230439c4879917a1ce243bc8bf0e7121d645c87388b4321d42d0487190e21682437c86f0b411f2e43c85a08f9321dc2d041cf8f92073a3e3c7c7039d1f163e581ce8f831f140e747898f82073a009c78900251e1e3c380128f031e04009477d8efa004a3dbc1f70ade161c43188af0f6e059c0c988ad0dc21c1c43088bb10060ac41865441895e0e02184c34f06110c361a7830c861f0d3c18745078ae2141a1fbc57507ed0fee2ba83fa88a70dcc229530789264c1aa0ac35528294c2e2bc930aa7db0d549f653f986f64fe29e2c201278921ce2fc8872a75b0de49d653af86f24eba9dcc67127714e561bc9394a703081c9c05387869e4e1a971c37925c54dde1b79376a72715e49c9535786b24d5a414c35510514cde2ab933684eb0d6413a427b86b209ea20cc57d08310e1e1bc83868a3315e428c438186ea0e021e1c37907850ef61bc83bc87770de41dd44138afa104a208c57d0821105e2be841685bf0d5c16f42e386ae0b8a172c35705c911ae1bd846a864b0d54192431f86aa0c7a18ec355063911ce1bd847288db0dec23643a386ee0e8a26dc57b09b513662bd84d889af15ec26b42dd86ae0b72170c35705c10e961bb83a487430ddc1d0439d86ee0e721cfc377073d0efe1bc83be87830de41e0447186f611c2269c57b09a513562bd84d48b2315dc2c845218af2148228ec5790a39146e2bc851a8a3f15e428f532986f24ca22c7c5770b1d16362bb858c8b2715dc2c9542786ee509a9fbc37b27ed4d8e2bd9362a6d30d5c9b447b191461ec2a1fc105026950f6016837ea87704a4a1cc7db06fd50de2d286928ffb228c3fe5435808a07b2a19c6210c9150c60b881b4a85f1a0c1bf8823113550b607c9408a8571eb444d54298baa17343695427809a175c1d25425816a02c4010437f86da0dfaa11c5590b21508686091b7030e415298dc1792635507e23d8495092243da237c37b08dd50761ac80ad26ad506e0fa832b02ce064a964c489259150660bd80a903d9505e0fb886d03261efe40c87bea82b1bb418f541389da13a426f8ac4a823187430d85ae9143228c450540f993e32a42238caea13f0f341f3909ea81b43fc23e92cea603446c96a84872601502e39e87450e3950261b6802d024e)) (q (ReplayFast.packedGroup 6 0x57dc6b155e99c8238fc6fd8e511c9a391473587550e860d6473286492bd157de1ad8e7182ae29926d7cdaf1c8239ac3aa874306b239c40628d63047a399432486372be32ff413e8b649ce339c47248e411cd61d543a183572be208f473286490c6e2f745fe82ef14e557c67388e491bf607a40eb8d6301ce055c4bb4e719b5e3904735875503d21d0c0eb82390476358c0738e650c92031431b89ca9ca339ac1308daf07ce4d2c7284e4586aa0d5c15c82ad1ce2391472fc667053d38fe7358e3f2be239c41ab83552a6e39143a587431cbe393438f82af0dfa300457d95f386562fba72fd5f11c7e0d543a5874306921c741308daf07ce51047284e3f9cd60d5c1aa95371c8a57c4af98e3f2bee09840d88daf07d2397aafbce710e960d543a18e4d0e3e0abc37e95f586062fbaaf9ce710e961d543a1835904b63904735871f1c9a0abc37e8c0116ce0d6c13f8e49185608ec32455f19cd60e1472883e707c636bc72f95ef896206bc09b55ed803604caaf5c1af026957a631b8bfd16ca09f44e54aeb95da2bac1968afaabcf1adc17f55e58b7e578e01b8392abc31d0c3a886d8abbf16fc9ee55dd8d7a303aaedc65f01fa1142aeccb5904fe3032aebc4ab2bab04140994bd397a6299c1778bf0aba71d0c3a886d4aba319949fc55cf8e861d4436855418c2e5502a71c43129c54e9e21a93a6ab9b0cdc4534875869e1b8443a46a38d462fc41968be48d470cc419b8c4e82830cb40a086a3051e0ba416688a72b971fe440655c98ed607fc14194828e73205c39c55c78b4a0e8423384daab8b1dd42f78648a98f19bca6355c38d3e0a3c17682caaa2f0084a129516ab8302240f98194ab7f1a349ec55bd84ee09e412682230b5d56ee104843729c556e60ed8520a997029ca6555b78e7a1d3432455b590d2202c2c381c10a1154ce29486df0ebe07dca58833b2a65001e0f69585000d56ce0be86f70a3956c63b7868f0da956be3bb86d4ab5b02a40558020ab57156cad4c77728910596a2c836a810f021c0b28194ab4f1b8418655a586864f9aad1c6b305c956863af85290b0d21e63fe8806900b201443c559fa81a1c32aced5850041566e99d84d8a71301cc9c4500ba016056486f55998a6a14bc693559788462c92acac2f30276564e34f82ceab23564493a86bd2605564635c86c124ed563e554958da79e3372abad575155931a637086df18d1562e0a584daab131b7ca0c5587a5d633842778aa4a5d7138c2728aaca56f426445c92b707ce4baaac2c10d021207b2ac1c45f0acd56062718a40aaff14f429f8527168d55f622b84d2aaf714f429f8a48aaf3106421c557789d6335aabac4e9154555ce29e853f0a6e2cf2ab7c1fb2add55c6103855b0b1d55be19b876105ea0d9aab6c35502e207b2ab5c5510b2555a60b88322aacf27c42128c94a9b74c74a6d55298c5602e420b54d7828254a2a3ac805101d4f7e1a294d69a27106ca3a8d130ee2193430f93df2acb33bcab0c41d085627d29efc09529ce03aa689c41b28ea55849ef80af1a264c3c6a34d13885210746895561aac228ac2148a2eaac705c49f65561885610b46a3555f8cce1a52aaec1ff27921dac9d4880d06d5556e0b4852f0f4155660f9875d011253929cec1f30f461ef49ce533fa67e034aaabc7ff0599555605a822b04f11f1e3e380d2aaa7115c26b554f82ce0d3c0f9954f031e030406295518f821ec40af554f8f721ed43d887890186057aa9fd53f02ee0a72aa6c035043954ae315952aaa7f4deca9f829eaa97064caa4c1c702bd551e08d81f1032555160fb84292961550e36f8708aa830a04320553f8cde1472a9ec14305b920f641e886682db05b409681b6aa770a3c9c35539851e0c32400c141100154de081829caa6b052c26c5533a81a1c1a400c573069e1a8c14782cd10021ce2a98c0a1013e2e9aa0cc75f283154bea128278aa5b0dec1bc851a9a5f1394697552b817209e2a94c6a30599549e00b812eaa4b19f4090911aaa471f144205521a6de16baa8fc1dd0fa9547639e873f2a25546e3df8194aa331efc38347b78a821eda916c6372459545e1258276aa2b21f44385511843e09d49a6874d2a21544e10f82792a23078c171550f88ae4d8aa86c249288702e4a21550b848e00d4a47c7870fb9046608c948eaa1321f440e55078e961c8aa82c6f52a07094419154c986aa5322a80d3c7004153fe0ee80eea9fb05cc2a881baa8a7080ca2954fb820604caa7cc17d064147668ec91c2a9ef08243b98594a9eb16a434a54df849e537aa79c85710c553c61b494ef832a53b63de8814a9d7028406954e9a2fe1a52a73c23d0c95539630694bca8eb1dcca3a54e38ef21652a70c74728f5537e14a8020a8ab1dcca2a416f82da05bc61b430f82ce0c3aa6ec16d02de0082187c333061d536e16c82a08f8f4cf43e354d990ae20e2a6bc17127cd53560b6812d0371534e39e87450e4553461e791caa99f1ab43ac54cd8752532e30c83f8a9931bc419094c78cd61d62a62c61904d5530e3008258a9831bd419154bf8dd6153c39154bd813e185c3d254bb8cc21a52a5cc24928f607749f354b782ce0cac0ca54b586721d841b4548986665222a59c09f04fa034aa58c541295f1d7c2c354ad84921cec39f832303ba51ea09fc281027d52aea3d94a98e8e0c8a187c6e1061d) (q (ReplayFast.packedGroup 6 0x192437e82670c6e2f2a6acc35506ae0a7414f85a906b2006c12c865301e6367cb098edf1c8202143a587431ab2373474182610e3e3ca471a8eaa9c4f1bf41338b669ab302143a5874306b212746ac82610e3e389c75d8f391d1a38d613382b90dfa2d9a6acc36d010a08346e28db5047208ec2fb8d591bde37a2713c49d06da0214106874b0e861c7c0948ef71cfe08e411d85f71afa3d0c6f7c8af0b824fea094c49d005a0d5415c86fd1d162fbc600889b065604a26cfd6131faa38fc7b78e351bde12746cf8f1f056e02141aa835706b20a7c2d48e2704c23a547a28f111d8d367e1b6808506aa0d5c14f85a9047208ec7138d9f1f963b1c74a8035115e1704133881b268e086a788c2671e030d6c5ab4edf9dbe16ec2db8f6e9dbf0d541ab8e890b72397c7ea4eb18036025a745c4890caa4daa744c28d1ee938fe1aa83572a6d0a1e13382869c4f0d541ac961c9bb30ff421e4dd380b2209c2f04dbf82b6049a6bbc5bf0bc135a61408283149d358e33293ea810b358c119808491934edc1bf48c7835e025a148c02706fe4edc02c4085a696358caff874303ae0d5c3a88359046258fcb028085045e3bec6bb8f012c460db42df80371da20844464877f072612fc14885f30b4616a4437822d0cae197c00b8f251e224facb1484a31c1e1b642c892eb118705645544291abfe3c046bb80370efe0e4c25f82111df6009c1b6835706b2231c792829100ca00543be822d01fa1694788962901f2383a148cf010efe0e441f787d704220d541ac825911860efc73d886f1e0e01b443982910ef9231eaff8f011aee00dc3bf839304223bec013836d0cea195c4638e0f10de230c3a187510da612fc1088d772bfe3c0401b8efb004e0db40eb835706b2019400a801b045a16943be80fd1e224fac25285912bf64bac67748c990f65862463c65704220db407c849d06fe206c3bf886f0efa0194461c35506b209647808e7b072217e41f783bf1e0d227e2fc93f310e521fe0138825103a1e5c43e805b05e64f721d5c79700b5021611896452c4602146b983ab1ab2098412e8d692c5e35f21d5c3e71b3d0216b1195ff046258143aa81e90e86075c0428eb11dbe19247c186370756039c6e980c507590eae130825d07550eb61aa83571396277c14789d487573a24b178f2e810b588c11896052c8a58fc0f481d706ae16fc1d58e9d075a039c6df8085018a231c46482e911850eb674e83550eaa1d0c130825d0c923bb476a8e790c6e0d6c2fb85e117fa316443f83311c7d0eaeb2280272c7e58146ec837f08ea00dc2df836d04220214130825d2c860eb405e80590f1a1e5c1d588850d2a1adc9ee43ad8422009c6ec837f08ea00dc2df962306da590435b95df27d221ec0ab877f07220e4c1f784bf07561a5c1d6889f00ca006c3be813327d603f4713489f8e861d2c391835706b24c8c0f281df0042025c0d7939b08d604421d6c35706b24c8c3a587550eae005400b8229012e4fac2d793372bf218121d5c5bf0efe0e441f7835706b2169432985a9045a21bc97180150756227c7454085804e37641bf8085075937662df8357103a21f4b2343ad86ae11d4b0d80370b7e009c1b6835706b2577c9f4887b02ae1dfc6d4839102660fbc079801b002e1df411683ad0b460efc6ec564385ce590a042c5bf06ae0214b23d61b27b9021601b802706da21ec4418795104658dc02c837f02ae031404284751c0a1df40798132ac8b581411895ff1e9e360c01b96451d56588c4418ed90f2a591c6e680232c61591e130825d1e5258bc7415645abfe3d3c2df8eab2c7e178431b8f6eac871d0c1ab87510da62982b20c35714c1586e35b8a60ac333c7c78085bf2c3558167e58f692c323a4c1f38de904c23d0cb0296232c5e3baab0cd6191f2a0f347e5563fac7e3da42dc8fcaac7f16c42da8f6eac5f0a9cb1747c18ffa1f02b1ec1b1026158ee07e877c970b0a0c1408b84ac73142c235542d893a50b2b1bc03700b558d6aec8bf0ac671aec6075631818a0162b17c35506062f92b16c5a90d251e66062877d0f320232b15c6652c53041425593eaac4f13041c95625802e04cab11c35506ae0d64b10c29f053a1694b0fc01704593dd61aa83571eea397c76c561d80e60962b0dcf991d4558661aa83592c2f180c03f82589f3318dc2f0489f8b7e0dbc3bf886f113e17e42fb83ef077e3e62a8ad5150bc51eb62fb886e82531eb409456158b460efa911c0f905621a0ca159222ac270d541ab8e5e8d0716cc1588682ac230e4c2ce8450ac1f1144b06c78510552b3e567852715a534fe2d985e31102223433f853d0a6234fab05c32b28a558262d986b927d1579eaf385e2ac0f1b645305605845e3c6a4bcc97905e225f2b01c15900b51a0e32b8682ac031ae45565561aac2331c21089fcabff0d5c1ac95fd8bae013411655fbabf61b0435e8fd0abf73c6c35c8f24abf30d5c1ac83bb077a168c00a822cabef018caf4c015012d39ae0ae805a9ccb0ff44234e518b7e0e32726c50b2729392602183a28d071ae424a86829c8b12b41c04e4186aa0d5c0878671054938fe44586109bf70bc4177812728561a0a6d7c6d91505358e1aa87550e8638fc6fd8e6b1ca239347228e411b5e358c73286492bd218dc5fe8bed012a0cac57c4d639c8238fc6fd8e511c9a391411d823d1c92) (ReplayFast.packedGroup 6 0x15dc2bc87011d52393c7158e809c5f02943a981eb0e8215dc2bc8de71be61c046e5825b045e09dc6dc86491b7a36cc715c2670c6e2ef42948bc29c073f647e487011e99350e6a18fcf1c06371c7918f1904c21c0477c4e0383ce1d3c34986672ca1350e5118df91fb23f2438082611e99288e51186fb0dfe37cc1308f489447379c7e186fd04c23d0244fc2a10649161626283d3014a1d4c3a4874103c21924701889f0b0a379c7e1826104ba18dc7a08323197a31e41948c2a913f1d4c0f585791a8618dc6f9825d04ee597465945859c0615ec2bc8a230c6e37cc9ea826104ba59b47a48e971f3a1614107837106f64ee4b31963f1de23dcc32983030b6a227a511c5771445380e2bc857d1b7a3b2c76083d1275e3ad2511c5271a9116167ce84f91f6913167178e3907a636b42bc857d275e0f4471143d3898a288c1e980a51d0e3e5c70185f7041e16c4b3093bf094238ac1b98584acc30e049dfc3e71c353d4e25193f69d0f0fa471744c5814a288c2d883d31f2e15e42be934b2cc2387cb3c967b1d0e13147b0820f0bee0dcc4389355077a0eec00a85a3277e3d4c260839326ee00dc72a82311b0d181e30385dcacf70f9c51156799f2e0f9c70f874903c23d8432a865f1ef23b746f683232ce159dea8493dcaceb1bec33f567390fa4f72b30d34b07d20f9c7b253798b823e6269fc26726f134ae33d8d2a94470f4c0528e392cc23ed451185b51a7e3dca511c0a507a638e4b308fb51f2e3a5c9ea80830af215f41dd85f31a7e3dcc0158a2310360dfc1f284851f863f646f682629447083c5114d3f8af202949ea87410aee1d3c1c08385288211d47ec8fc30da2195435c8d3eac37099c6da5523803604d29eac57b0afa17042df8f82a763006c0974a2386e61f5c43793d50cbe19541808ef12ce23f622cfc57b0af2288a1e9c3d30b3e4ec47ce83cf28823dca9d8d52307aa0e049d8552387a6167c25783d527630f9c7ac4f878b8200d410d4a23942a288c2238a1c9f073e1ca138e6e9bdb06c42bb8579096237b270fc4a52c35167e2cf934b1c3516162c284ad1c7a195435c95148b3f0f3c71145858af615f42e085bf1bfe509c70f4583964e14ac67743d3acea59cc1e980a51f42161435c85828b0b1d043a786d08b0715dc2bd8cef25d6338227ed52307f113ee2cf859b1f0513162bd857d0b8216fc1face55284e3d4a1f9c5770af615b42bc857d199633bc6748ce107ea0fcc2c2858309fa13ec26384c527613e2e2bd857d1ce6509c7c5563f8af615e4b1f56759f260f547e15673acee0e14b39967507a659ceb398f92acef38bc1e98e22aceb0f3c7b2567387ca3d62b38c6672cdf040c151566d8af215f49d7566b8df215821c8c03b0b8a0e42b34cccf09ca334ab33c043277d59962bd857d2c09598e254961aacc315ec2bc857d077a0eec00d85a908e5597e37c8692acbb09fc5e0565b994634ac13f8bb09f9f1d043a786d89f2f15e42be8f6d80fe180c1e14ded8e361592265c6670545132626584c907ea0fcc9d840a59f9e02949a58f6c814b37b41e68f968147028c052877cacb3528438256578af615e4b0c565585ca0bfaa15d42b0d09594e0818341054559461708a60a98b029ca62564f85c60a7a3edc7db02455936279964b909e20726f6c5790afa4ebc6f683e71f9d59261a38722900b1b94402953aac8f295c13f8a94ac8b5284383558d8d6e15dc2bd84ef2b19590e133821aac8315ec2bc86530caa378cb1fc10508e558be4468880ac53139c60f561b8af615e4b0d561d820604ba9fbc66527ed586e082846cac330dec9dc4d9f8bc2367c02c56139bae509c6d9560580860e7aaffc5b50af615f4aef8dd7284e4d0c6d955fb967a14a459a55f98dee05f419155978b2e0dfaa52c7610dbe5292a36c04d28d9562eacb8b1aa9e3129c1c053fb8eea1b629f9c5b526d71b042f153238076086a7e8c4e518153ede2e583a08f4f210c3d34f8388a200341c94f75ac1a113279cc6b909e13cbe33f860d0bb93c4630183c09e0315840b9856a9dbf15842b581730a413a369b182a09d1316fc01b83909c831704aa64e3f8b7e178a71ac4330741389e9a787809c1f0b4c1504e018c1a33526fdc5f5277937d635a958a9bdf093c0bc831c9b6b086c14487e90fa136a628593f89b4707d4a78400f801e0a4a6cfc2810435229640b88a48fe30a4c3f887ca9ab303c44044b538ece0daa48dc3fd00ea142c1de46818b521a4210ac78b104904a676f8e41010a08341aa835706b238fcb098d9f053a0a7c00d86530b5209640948e891c7637d47db8e9906da098424385f71e963b3413382151e4a08e411d8da31bde3f4210ac35905663c02094c35506ae0a7414f85a906b2006c12c865301e6367cb098e3f1dbe02146ac8da9025209846e68db51b76099c34041299c7e584c6cf835706aa0a7c2d48359053a006c12c8d591b52194c0798edf1c821d2c3a1871f042a3a0c74681291cfd085615b80850bee085437e8f290d02099c7534681893a00b415b835706b22d4c6fd8b56842b0214106835706b22d9c6008be112360854178886f112e1a026d4c0850e961d0c1ac8da91c02098438f8e151c0a0ad47134d5986aa0d5c14e829f0b520d6400d82591b3e584c71f80850e961d543a18d591b52383c700826104761c7c70a8e051c62)))) (q (q (ReplayFast.packedGroup 6 0x2a842bc8aa7154615ec552802d06fe20943cb87af0cea3d4c33284731b3603cc97580572812048c34784252a662aba2eec1130af615e4291852b096e048c33280f308e5160e1fa85770af615e462287ad0b06361c0ac8aa515462a9c55484c125d63d843478f53155e14a47b24583846200e21f9c6670d250fc6afd8b368073176c01c8e5507e60d7a01cc5db06be176c3f685b507ea35441b789610aee15ec2b6857d0f5a0dfc40d8825104220743bf88430f5e2234428887d16fa398c5eb85831cba1304228844f1276330c66e83930cb21b8c05180390bba048c9eb86bf02d207dc0e7878910ee21841f885868b0715ec2bc837b27723d4c2c14bd78af615e407d80f91cba586472345dd87ea25842bb857b0afa176cac685dd0c5e2f5c6618cdd084610e472d4bd78e8215dc3a784c1279e39747a986d096fb15dc2bd857916fa336c2938cdc96fb176c3f683f50b6a1eb41bf88250f5e15ec2bc84c11cba0dec9dc8e4701f22df45eb818b04c2393a5ebc0f90246056c0ac8e4b0472359a5bec523022615dc0ec81e11b6606dc0c48b2309ca048a3f6c02d06bd1a0e000837e8b07391c3418e7287e71eb408987410aee15ec0ec81e10e9e15e42ed87ed1cc60fcc72c966d1b6606dc0c48b1d163e2c8c59084e30a52160c594868f0da11fb61fa87410af61d3c2ed8e450da22df466b8ce10942130472e43f387ea3544089857b03b2078473183f31ce61fb4a788db3036e39740c484c1163d0fce3a0874f0bb619d435c86d107e51fb6b368e590af615e47228e6329e2397426087ec96fb1ae47394a6d849256923f6c4f919b51eb62cf87a98f52124c24a8f788f5311f42cf847527ee124c7b0459f88ea0e021fac3f50b6235321fac3f51f16176c1af8d1d0fda1d043a781591a2d0fd61fa8bd908ea34743f685db06be00944b0857b0afa12b40ac8a6d284e3e042cf87a910fa08bc2f186c10f5929b668e87ed0bb60d7c5ec83f502b212b423a80251cc6167c3d4878f1cae34743f685db06be0564012857b0afa016c017839e8b3f29b4091818b03122f5c130859e87eb0fd41b68bd908ea34743f688af104222342ed835f022636e47c584b90bb60d7c2bd857906f64ee43418b7c9b7319d41fa836d17b211d468e87ed115e207443e88250f5e176c1af8a6d004a25842bb857b0af215f40ac8aa515422aa4553940902464bac271868f0bba2abc211953297b3176c6dc8bd906bd36e62ed835f1a3a1fb46c5c159154535362bd857d1f050fd62bd857d07e929b607d80f91a9a29b43388b7c97af15ec2be8bd697b311d424a847d17b13476b328d1c9a9b15ec2bc80f301f611cc5364d45856e58ca6a1c0fb08fa36fa4b0c5bd0b8216fc4b087ed2cce17042df89610fda34761188e5692c316fc2e087410e9e176c4b087ad0db205743608aac9a2f1b44b004c458bb60d7a5bec57b0afa2df25eccf8b27ee29b24b0c5bf0b8216f411789611cad2f5e79894271c9d2ef6089835e974b06bc2b14b7d9dc2509c7234a6d8af615f472e94271ef925862bd857d07391fb62bd857d1b16509c6b347ad8af615f478294271c95167e2bd857d2c2514069a3878c89ff083c13387ec89f71e5c41744c9898a58a453844c589c613bc53643d385a60a7a1afc3d3098a0d7c2648e391c8a386c2bc857d275e0f3471144c987a615f41af85791c7a4ebc71180a50e821d3c36886b904c238e471e87490e8215e42be8e170e3e1bf468b83a91a890f4e262835f035e15dc2bc8563098a0d7c2588741035e1d242bb857904c21c7c2b3435f898a0f4c05287410e9e36b46f985b112c2375c1af8df92c82132436886b909f618dc6de44c986be37e405289611bae387c6f187410af61d3c36886b909820d8623d8d1c86bf25846eb87ad1be6387c6f18d4d014a1d4c0f587410af607642b685790afa12c46f6822f0472372c6de864904f2039c1318637281e167c7cb835f06c209f46ee8ba5176a2ef428084ff099125863d68df31c3e378c052875303d61d042bd81d90af215f4a138db312c208e46de864904f2039c31b940f0b3e09f45da8bad088e2ef24b0c5c10b62387c6f1837308ea12c46fc86b92c82258443d8a23912e3cba4b0c5c1041a16c45be47ad814a37cc2d88e1f1bc60dcc0f387410e9e371c3d682e31b6608342e089610da637e435d9641144612bc6e895ff10f62df643785850bea36e47cb8ddc944725846fc8e1f1bc611ec62282c31b86040c09a8c0f03620ad46e549619c3e378c2bd8579096237b49978dcb1b860a9c1618bd917ae111c5ea488984024d0227dc5bf1c3e378c1b9857b08ea13042ee896110f61dfc42184fb10dd1eb62be857b284e375c6f980a5046236f42df85b11c3e378c6ae80371f3221ec3bf96268b0b083c2d887ac898b0f4c05287490e8215ec0f0857d098a161437c871d0e46096c13095a51b7237cc6de96710bee16c431b8dc30c22221c444934710fa288c6e38b7d1b66509c6eb85bf1f312df62e0826705860862511c5b104c208bc9bc8db28b0b13141e980a50ea61d240f587410aee07842bc85851a8638bc130825d0c9209dc1918a231c0659c41178e2b1f8639bc7658f491d2e3bc4133830316f614a45be4e2b83c21d2419181eb0ea609dc7158ec11dd23d047488e631d0f18dc181826716fd38ae0f5875304ee) (q (ReplayFast.packedGroup 6 0x437c31b90dcae1b117472d570b843e0bf4120570988b25c1e26b84d302920e82b82c37b06ee134ab81c14b05ca4d8cb80c37b0ce216ba372c6e502d6141ab7fc44509755bf638d8698adf7116426956f9817607b2b7bc61f0afe10eab56c203066a5ab2b7ac2f714955ad626c96b509a55bce67b8cd90cf63042b78d33729b3536499f56ef8a42076c26d56edaaea334c2768ceeadd733c42778cf6add3047c08e8ad8adcf1b7c0b496e58e0e5b8e3df8192adc30ea494756df8cfa303ab6ec89910715b6e20e8aa0adb3150c33e870cadaf1ff416656d591724262b69c75b2ade0cdc33c9382ada313b44f3538d8eda07ec29e938d2add5b3e08e8196900b15c440256cd8876192ab65c4b1026d4e9608d93a4ad93006c00b80baad8f052c17253a586764e92b62d6c72d8a2be2b63c11b023a3062b62c11f167120161a88804a82f505c2c356c3905a4c8a59dc11b16755b060e8851cad7f33ccb5ec4ed19a959eeb3d8cecad7708146ab56b98ab212f2b5bd3a3032d5ad60a28470ad670e2478c56b182763b823c7c0590f031e3c3c056ad8a7e5ab2b57c76d2d5b4e3440c56ab8a9e147ab54c4e51a355a9e01b96a5abf635dab51c7cd02995a862778c88ad3f10cca25569d821607b29c1d383101d41a6993907120ca0f34834569b8e021bf493956998b8a0e52b4bc17d02ea11c2b4ac14b05c55a4e00b8062a6471714991569183ea0ce4453566381ce598c075568f90ae203ab46d58508e15a2e0b4951b2a85070608d815e832f065c0e08198ad13106c2ca554b83e615047da93a510ca218c06287b12746552ab43c10f096d4e962a08fb5274a0662b42c679023643c2b41c75f0f6d4ecea1393b326995a066a38ad72cbb139469b5331acba0b7a625cc87187e0bbc5554bdd82ea30da540ca81181e2f741798a729503312c17c82ed1501312e62582eb15ad49a6998926b0c6e49a2b3fc4e519bd59f60be8324ac2702c4b0947278b823e1c39385e0ab2b1d9c0fd9594989304f409d8c489a5719e4695567b89de33caabad3792ae959e66798ced09de2aaab3ac4570969447631b92c4a21b44748864d259a663492b33cc0b09de299a88ec63d0c724472886d10f0c6e4432b32c11f0cf60afab31c2090871598639f874d0db159760a182a2aca31e543ee56419f4204da416c7d3105a4ddab1fc3d507f1572e201804d07415656aca95cb06cd58ce0668290ac531d543a982a1053e0c4c08381ecac4f06c409b561380e64d32b00c1e301cd57fe40a811b0f7a0662afdc82700b15746ac28472ab8f1cfc3a686d0ab7b0ffc423559f80863edaaccc321020e30daac6c40308715626056934caaef219c448863eaad75574ab582f705ea2b5aab5cc0f05f629caaaeccbb17fa0be454d55598cf20bdc9255079a0f20f3483a5545879e41faa9ac1d103ba039a978d2db25e20f3c85555258cfa0a42a7ec1070541536e01380351f0e14062808058a99b08140da54bd87fe4b8aa5bc043074152d632b80f9052552ce10280e69b3f00d440d8825103a4d1c3cb887d1b3d52c69ec95bca9370a04a5e548383fe520a9b7c5ad26dd521e2db96749d170ae47454f998b623e62a42c5292b1151de02494daa82710b4aac540f8ed651da9fbc1ff29094f562a395248f6f0cc43db53cf89223d026cdc10b1b352b26a098ac891e3080447845838a56160a9dfc5b528794ee62e093f2a74f14acacc537989de55da9a0c2832ab94cfe05394cca66f05aca4d52eb83fe52ca949c201290d37760a38ddca30f081cab54fcf83ea52d27e4c20729f93ed60fb94b09f431dcc45e48af86da22ba40cc76d10313e2e25595d09f0702bc9d34e698af24cda01cc0391cd13e068c3826722a93df603385f704893d86249837e9e8316ec1bf4f318a160f02797c7cd02693c6635a95349dd3171c2e487589d2315547484ee18d3e0b32760c341049257e274bc587107a0fea748c4571cb539be3b4860d2b3e5512731c15b092629aa72ec01b01c606a404b4e5b82e6147272cc2070b1d395e3a687470ce6504272ac5a70be138e6025839e9c5f005c0a295c69c5717ec1e14e238b9e0e82707c7550e9a15ec0a484d91c07011c0f64ddd844a0b8a6ebccf11b7f33642758aae9b73081405581ec9b67170410d4d9b83c2077c6b3d4c70545355e2be80af03d935461bb85d7274123e647c85ae9a9b07d40ff81fb12e534ce35b958e9a3b34741f183cd2525347694083d124f5345e2b785731a652cee523811f167531166228d1717ea046c5494d17824204745324c4594762bb408f8b0e95a70ca41958af695932b245698ac909c234ca5ecc28f05792f5e301807f0aae0f025bec6230b5d24ee3a387d491e30a0404f842f267e4f12460c76d11811fb605084270c2a0fea3d6c07d0a260f02371c73f0e8e1c7232cc76f0da1160e0b485828bbb07dc0c9458383ee0652263c1f5296d0ebe7d08f971d35028e9a580a2871759dc1bf40a38bb6028c1af41238cca11ca020c04100c5028e01c82310072028c0ad8159045e35ea051c3f50bb6160c3d685b5005a0dfc41287af103600e43a085770af61d3c2bc857d154a2a8c5538aa1155223c41c585dd0cb2028c07980fb01f23b9497586671c1e1b62051c38b06de048c051877d03ee05a41d7856d098e13046ab87c30a0919662bb8aa90afa) (ReplayFast.packedGroup 6 0x1cfc3a68467289a22dc048843908065e9aac6c7550ea6194245bd6010e7e119ca26874d116e100cac748b78e7e119ca2697a888cf119c21b958d012a036c0719793086622dc233843701225dd4b8d80952c6a5f3413080910eaa1d4c3a697b9247e29846ee93392b960b8291fd23f24920f3491d57b981221d543a9874d05fe08bcbdc933905ca572eb4e948c916f020c3a685cf0742572c1ce8e0f04825c1c0b082e70a1e58d4bdb97cd116e046cbecd7b515555f5e57c8bfd067230aabe7ccbd06762c52bc9d58d012a119c21b874d087215ac2b384032afa561abc7c4ed09ce333ab5fcaa3154a137c556558d8e9a5804ac684330412039c0558e2309b202a423384372f9e5f5413183490ab65e3cbc98b4f2d7e2ebc270978cafab17f412c57cf81565c6cb0097d504821744be79764afab5c6cb00874d05fe08bcbe097cf852a56b2be6d7b716a20cec645558dab1a5f32bd4c4370871563621b958c88cf10dcb898466ae8709843914b3baaea351c9ea95d92e85119e21b8b3b01d65c9ca7f873f28965ea43a6958f0e8e1cfc3a6837708ce51b4be0826116fa199c38f446786ee1d3426b839916fa119ca4657a98e9a563cb9785cf0c5a17f4ad297a896771cfc3a397cf0e462cec201843304c25f32be7cb3b015e5f3cbe9c205012a039abe8cf192b0d5f3e59d840308661d34be785632b0e5c14269846509b20524a469600af9f2cec20184332f9a1d1c39f874d04c21c7c25184d32b0d5f363a696012b1d5f2e00d82a2967710dc39f8b3b2f93513421c57c78b9e0e72be2d38b096d58060e99600af7302ac0a3804e967710dcb9797c51c462cec5308f1908721564bc7979318e7303c17a8b4faf722b5a59dc4372e5e5f1471185230e8e1cfc3a684390a9e51542ac96b50d2a1c7c19383432f1e5e4c5a781f5181e31cc59d81932746203cb98876b2d7e2b5abe2c0ab2cc61d1c39f84390ab2098434a871eaf8700541129339009d5f06b2a8240975f328413f8baeaf7b4f445a897bd2e1e0ae4bdfc2ad24155ef665e8b15066631629e8d24b219e0ac490045d18eaa1d342e893d104815eee5a78b16af732a7413f8a5caf5b5eb453257b7af2a2c32bdaca8f04fe2942bd9ca6514760cec54f57b183ea07ec522827f14692cee6078b4f1676048455f57af85f60bdcbd6ca7304fe292abd5c7470e7e1a3438f57a98e9a388c026801704820a8cbce53d595a22a6413f8a5a886f56ec21b8091012a1d3413097a70c36187430f87470e9a0ddc1ce85af2e0e116433284632806158c6eb957527aa34cc9bc57a7ab36561a9b7cddd26dd54866ee9520ab375c14acd57a58b5e0a64a464b0b86520cd419b8b0aae4f074cb93575795a631dc582833b17d5567617f822f0296567221bc74d2eae039c0f1861f0c3a5da426c80eb086e561abd1ca9903e22c4ababc0eb0c8a10dc30d861d0c3e1d340e997572b1f1364ac3d5872b1d5e865478c892f3f13bc642579d85fe5e6e11782e49a4b2b24aba8d24af330bec17b8a66aeb3199cbac57578e9a388c1ce804d09ae0904bab82fe976f2edc13f8caaaee35764642576faede2ecaaecd77119d922de45b95d92f2a5decbcbc7670ed633cabcacb2504fe2b7a45bc8b7190d5e4ebc684df2f23335413f8b92af1f320464484df18fd5e3666f827f17295e2e19a97312f1353b40cc578784c60c8412c577982065de2bc2cc872f0710a46425781973a09fc679577f84fe2e725a7cae704fe2d3a639c16902ce31cabbec82f0f2e0172bbcd7792b59556619b9558aef707d419a973129da063aa77c1f5066a53bcb98559d8eaa1d4c3a6804f09b60decace4b09866a0ca458457798b5a0a8256dc33506522b6a583cb0715f20cac5f64b07866a0ca4583571b8b4e5c6a5a8cb5104fe2ba619a833715d12d4619a833716a15d963aa87470ea61cfcbb25777864a0d22bbac5fb077d22de64588b716195dce05784389a8f351c65b827f17895dc613f8b98ae3f1744b8f576f9a6209fc653576d8eaa1d4cbb5c07100de07b2bb4c04707415d9e14794d6aecb4fd411645d18b8e174412057638c3e10eabb0c4e311f14f5609b8abb14864f54538575f9486048453854ff83a253fabaec4b7097a5d6e3328692aeb35c0425c5379a6f233bababd70105c95d0e2779742917b082445e575580a24df2b92c1d32e495d4e30e861f0e9a13b427388cd13ee5cac4fc575188c6395a5dcc4e717715d3eb958b949a6713bc30e861f0e9a13b46999707128a334cba6c45928215d2e43c8308ae934e2c17047bf8dbe14d40b487be913b15645c9478b8f162272ba3c2ff04815d162768c7eae8713b464e48b798fa22dc6415741a7025afa57ec11b023e2bf2b9fc54d08ba56cab9ec4e3158d5cee33a82bea66b14fc99a570d8aaa5c3248ec8ef05e62472aadc3352ab55ce63a68ddd26d2052c711970109b55cdeab7933f2e6b20fc40a57338b9e572ab98c1f5066a0d9ab97c5a50b5218b2b96c89927c15caeb8494108f7f064c3df93e09ab3074c26b433f9ab20cfab94c41d267d5c9e0f180eeae4b078c076572380a2057ab90c45909ad5b962a396e4ae3f08b4120571d83b64c2ab8dc5ab0c595c660b3832f0f415c5e346871cae2b4e2c9b157138b8e17c25bec62716f95c4633d90e0aa8b4a5caa29284a22b445423c90fcae1f))) (q (ReplayFast.packedGroup 6 0x1db4b564b17886e28bc4eb96f70c952b9e58b827d15cd2f365e6827d197d5ce617c8d68ae373ac409756f589ce26d2accd599151d554617d827d2de93f6e0878470996b153c38e4c35986a32d44f882f912f932d617a82f7131930d660789c105f625da58ad71b1869275e2e38437170e2c544eb8bb5151e32a630f874d1fb613b4aa88ca893af09f465a89d714a12c56500975312fd2b7658a828115b95cae65e8281171d244613e88df09ce2442b4cc27d14a1275e7ed84ed1785275601d9698939f099cb6149ab939e26ac4ea497993ae25e417d82f3139d275e4f8898d05de275ab8dc28116d55c3e3af8e96addf19e433d8a16934f269c19b83391325269e4d38335139924d613e81ff2c8e28d419c8a5e922b24d413e8914abe3007404b48ef91de09f446f5551921e09f44974cbb84fa2dc24d5c27f135526a665d89a8a7e30e640275309abe20a0c1408b569977272c13f89c0937726ec13f8a30995331fcb958c809787187c3a6890f2e9e2e4a5dacb9d04fa32225c3cb8717135bbcaa84b87886e26c2514c9e709be27a24d8c9e3136227fa4daca29197626d24dbcb87136d28a6514828104fa32a25c3cbc305062e22514cb8705062ed24dbc9b7145132ee4f4827f1439296e54c827d14b532d613e8b9c978b2f1413e8cb697932a7413e8a5c978732d413e8bc2936309fc4d84a2f945e4c2465d827d17914c2698493f0945f5c3c5174b8985022e226b4c97f1ad22aaab8bd71704fa2ba45b1571793920cd44d049b7936e09fc4f6570fa61227c2b7dc4b9097a115c2b356ef85060a045c14bb389de139c5d956db820a12d2b40c74d26de0b84bed9410ab330be45f8558d85fe1d34bea9339052e5e72aaecb9904fa27f2aa8cb9b04fa321a699c7470e7e5c5a2e8ca2b146615044d244378ba256ec69984370ba2561c04a820500c2187c711874d28c2076c0a284d32e0a5544a08813308c653340db83470ac155463a684d32e0a5d32699c5d12b7634ca9eac7470e9a5bba936d26d21ae0ae49204d33886e1744699861f0c36187411c97392b0d34ce5308d32a4eb247417888e69a6717446998aad0c3e2aa451e8a8f0eca5b6cb568a669a6717446999274a6f31d6c65c5275886e49d42e85331926a0bbc49152759292018430f8e230e9a5044ac396fb26f136d601d8db49a8f0cbc6274b4f8eaa1d4c083969c8ba32d3c5558b4f0ba2351c39f9740a0df1d1c39f83470e461c7c2af86949a8f2d3cb3d4c498682098a5a7d7b50ba22d3c9ea97af2e5e10dc0308e230e7e1d34624944d27021544b5a978e99271d1c39f855d2c913126bbf8c888ba31744aae85d115565a049ea97af2e5e17446498c49190d324e19397bb2f71312621b93d52d020184bd78e230ba2324c67980510e9a351cb2e84d91891324e67997af00a204e46498aaaa063093c0404c93ae5e40c4bdd83270686351c62c8bfd17162c54649834f02ce07c408d857520dd40c6bdc8c871a8f5ec4b238811181a1ec40e097b68ba34f54b4097af2e5e10dc3a690312f760d0c99885d0913b227493a45d18ba240c4b4084372e26082439f82391a8e0374ac6970f117a3112837c0a72aa117462e897b4913b41bc1f392568ba35a0481885d104fe1cfc276889d289940c62e890312c6a0be4bda5031a06217449ea96812f5e5c6cb97843700c2388c10487550e8e1d4c39f976f2fba0d2412d8d4701ba2f7419281ed051a041c61b80812b3217ec1dd8c450a9a5132accc3492f62591c13f88110fee5664bd68a5f2c5319e415d4bdd82f22f72accc74703b60c9427396291e325e32818d3d52d025ebcb8d972f086e01843a6832704c608e4118959920622982accc43700c24f5419382632d025ebc2fe862d26ea08e4b9786932e365c4c10487550e8e1d4c6a380dd2b1a07b4acc97d500360a8cbde9634ab33093cacc533185ce298411893312cb95eee3a3873f0e3e1c8c2ac86948ba35eecbee85d119115f7621b96812e26082411c8d472e1e0374ac657af841202bc21980ecaedf08f411c92490c6e491ab9ec76b06cd5a065a79678acbb08e411882e2969f59745a75031a0620b7a6a3c23d047249a25a7cb4f1a8e59eab2ed77109de5ed26a3cb4f1a8e5dfcb5053d5886e03849ea80d901be024404a874d047a08e4118826104ba30dcb4081db02ea0b8cb2e56818eaa1d1c3a981ed06464ce4b2eca6124d22c1c89e916d04ce2e6ab23c76706cd4f561bb97ae95972c4c62b833319710b2609d82c8951709fc5d54a41ad022904b9e8ad0948313bc2738d30898b138c2628acb15161edc5204bb7976e591cbb7973d27a9591e5db8d472cba2d3a5dbcbb72ede4f542719646aedf13bc273976e976f351c5a784e5176d5f6e00f82a2afaf173c1d257cf988a4432be6d29d0c6e4a6abe5c3cf21f95eee6078b4f02365eeaa42c60d29095ea6bd48520af831834a0c5031a9be5f2cbea502ba05618f431b902ca05740ac31c9030af735f5c5a897ceaf5f0de4b8d80af08252c1e5838bfd18b20cbc58a57a98a3e117c2b557938156013aaaec5d12ab9594eb29961c98e716fc7cc45d1af5e31ca233c0492ec910de21b87470e7e1d3423380eb2e4e53fca25958709b2135cb89826104ba0c8c9c5979d2f8201342e855cb8a7e149c5a248b7840607dc0fe8a3a88cf4d2c21b9713086e) (q (ReplayFast.packedGroup 6 0x2842462ca0f2e7e28622e8c5d1003e16b4462812f0d265a122e8c74d0c36187430f84ed119e15d40f888a7101a20443fb85af0ba2282c33c811b057d282e3ad861f0c3a184c3a689c5137e5c2443a869d138d174630e861b0b5e07c445388110fee13b430f87470e9a281c33c811b09ce174415e87bf2e120a34a7c8a18940f187430d85af0c3e1d344e2970909ce271a467c8cf140a139c2d79709140d235e21b89f1186a25ec0f88b870c3e187430d874d13e6235c4e696470236139c408881514421fdc3de85af2e121a64b778a17057a556c1469751144d27c64d389a193e60cec4e0497b976a2eb249aca0b174e09f464a47b7979a28ca2e8c1370d3243c2212cb870c3e10dc2e8842514b610dc5c3861f0ba210945e28ae116be27c464282f903f2296413e971716f655bc5718ba310222054276811b0f6220fc5d587bf1776115c3db80c9019a5524bbd47b78c260fec1fc8389074e4f52212c747086e2e1c30f85d10c2626843b28a2512f624d45488a3b14ca028421286790f6e3ed4a998a8510c22a5c41b817d07f20e9c5154a5380760872515c4e329162a5249ad55104fa24d451a8a53102a10944348fb4944b184c21b8b870c3e174427789a1916e303c5e48ae7179a54c408d833b0ebe15044d08c952ace3a5caa5838914c2139478c8caa934315043af833b02360bd451480c92a95174661a85d113da28ac4c48a2d139226846a689a72c8e19e408d898190221fdc15f45d1986a22dc2e8897d12e625dc4c789812b9a2054434841d1f69174627785d1181d27c665c827d178d275e19b8cba9357151ca314995932a265c19989d892eb2c544d54467865e0cc458c419984c22e1c4eb864b083610dc0cc8b6308ce1d1c30d861f25c62f2c64989f112ea2f244bd875b2d322a1454b8a4f1522299437083310a624cfc33c96dd0e0d25ee52f827d153d25d64c789751302261c4bd89b98a625bc2233c261144a26e421b8b870c3a32a45b18b870332081c649846713e228944dc80930e9a09f43b382fb173e2d6433c83372ade204440787f711320aecb3282bf051a044c5bc81b903b65e74b404b798a46156c38386e116f128965da89b9886e2e1c30f819916c6324c3a3861b25c62f2c4eb864b08365d4c4dc49f18e8e0974ab449b9981e27c450589b914665cdc5124bcb8aa251c25d9c3370662316a233cb6313ae0664103873f086e1d543a984672e8e018c5d993c688cf1cfc0cc8b63170e081c30e846717670684a244b7b84fa2eca5b1c437170e187c4eb96cc96bf2fec13e8b6295c31d9c9bc4a598142027c5d149a586761efa0ccc199151e275c21b95e92bee26945c3861f1c46066452c8c88898b139c6404199898a09f452884c504fa2e1c4eb8199086e57a430f95f71c4626945af8ae709ce3c645704b5f84fa07fc30d861f25c6020c3a3873f173a1d9caa88b5f023628a4bbd852302c205a40b387230a3e0d0c5bd4b5f89ce3c645af4a2982365e2a0ccc19914522a3a0ccca29170e187c26284370332275caf495f71c46269452cc4e71e323202514cb87098a0664041827d0ece55445148935146a292c52f88150a921ef4a7784c702d2293452c826115d30974afc4a298c36187c97180830e8e2b7c3b381ff16b2046c514977b0a4605840b4851f172d28a657495ff2e6106660418ae717922f3460781f30236152419d81992746203cab78c88898b2eb421b95e913ae13145c38c350e8e1cfcafb89a52e8657a430f8e230c9610ec04185230ab2153c78c8a290ece5d4c4b98977130e05a4a774bad886e28024c6c5591a665042262c437186a2e1c30f861b098a020c3a392e3175a26345e5897d12e6263c4bb87671a9a269cb238549102a53bc3de816102d206644c381210a3e15344c14bcb886e020c4c69753170d269617f971e931b26944c689f11466303c0f8811b06761524bc4956e975b27b4b8b8989134227245168d4d2ade046c2a49788932b0cb419c8994970b156439149b3970a26cc64f4b1783f607c44cb4a57ae5609f45e549b384fa2eb248ac9e7142a09fc4d9486798020bb461c44c593ae5d3430f9741085657c430e8b1701061314049891510ce4cf4a1a80510482098483784ef09c6295a48ac2010c3e1d943a3873f09de161c27185232c92295a262c9d72e9a187cba0842b2be2080458b87650afe020c21b8747041613bc130825d0c962454abd95e9012e161c038976d10ce0c8c99e84c5286a052c028971eabe35d04ba6861f162e1d1c39f95f1012613bc27184e914ae0d1c391855f14aa09f45494a578402184c3a68a5704fa027c54f8a91152a14f4b874a578402184c3a68a5f14a6295c29e80a12e1f566c1c4970ead672e3c5ab833116e95ab65aa832d16cd57c658b84e309de0b9cba082012e9a187c3b2861305fe57c451d8a4f15222a5429f809f2d663a5aaf8c27d146a5ab452554358402033c27780a1013e294a837c0930e8e1cfc3a6872320de06840d49434922b57c448a49bb937627caba6d74d086e35a2ba6c4ef162d5d0621b8b1709de25fa65dc33118b12c5658a8283197555965a78020922b186ca5e87470e7e0984a018723012e504403897408ba315fc4f88a330ba2080c3b695cd102a21a4ab2858691ab245446a5435a6de119e3aa875308ce50d41165741af5619942908562adef) (ReplayFast.packedGroup 6 0x55de3b7871ca8b31a2432c542b899e012c1d1405f8d52136202ec05f00020172435c5bb10d6195ca1549b3a3f2122c8e6491593662452984c5d30eb12e26351945893632e244d849a9a61226a2ab3d46d04f218acbe355638eee1642091c4bd024612daaa8c331066e314aa2ccc8b0652319a3f1c61929961f8c136416582ca034a067c1ff019e51641b3554b8b4a5da264fcc9f238e47e424e90c0aa67109cae45531866e1d84b22956eaa4317fc1dd4437902220343fe8803086e0b32a7cc68f29cb157c13954bd8e8e1cec3245495ae2a4da2a45c73b0e8a1b42a3bd315236551c62f693a0a8cf1d143878658a8c71d1c39d864ca8b717a49d05435a98a532c3f1c83f0fc5504e2f593a08147028c052540d8eee16529f0c76b28ce0d92095c5ef0eea193a092c12b000a04929eac0370c6e16c4b5253cf83920fe29cbc0fb01f248629c1c189031a42da81fc377207d2b2ebab8acaa6f31da43af8cbca67b34f46a4853516914cc66788c8506722c8a7b0c0251ec13a2e2db8e8aa61f041ca3b53058502504a5dac1af1769164e3b98592962f07e458b52b78d5a5c8293ac6eb2d5547f617996b0a2271864a4a4e2f8d5a38ba84ec027279d4266377970ca12b1ad4b4a50838bf652f21a2c3452ac5001e1bb800689fb15d427e47f184221fc2837c42d29c9388e2018e22a0d7572c676503f8b9e16ba1e4d09507920f641f083c721053f6e7ed9023a0460f641f09064a04741ac1f392509fb749ac92c83db20e13a5e1e3924e9c1f1af436091fc9b6b03843254d3389de5d825dccbb90922124c8624ce18bf60eea1e4cce107920f6c95d4ce1a11a0f1484e4cbba60a507c2498479222d2f365e68d228f671ecc1b14cb783b61472654c07d0a2e05fa64fcc9f218a125c85c4c9f893612648e64c938c8a03aa63dcb1b083e2c92634c209086603a261ac0ad01cd2f365e68abd158f13745634bcd89d65aa252fca5f196d12862508380912b225456e4bc98ed255dc2c34a5ba8b6225644a8a5a978f00ec9de4bc584ce536a5e1d023078a0f648134bc1804e4e7a5dfc00d28112ee68e6849521712ed6252943e976319543424bad99ba13845544b7986562de25d4c41d1991164e2ac859297470e747118b5b1746143c7074ba788124e5a5d1ce2316b6005c2384ba18ce23f6a5c3ccf32d7a2aaa519c3c707b2470245bca33116d2dee67982f1187d2de60b38da296c7107c99f48b7916e5e8a5b0d58508d92d7eb5f978f19ae13846704b5b8e9a173cb8397c696a34c3c6764b1588522302573c7550ea65a3248ec1fb03ea28f2488c91d12212b8e889848521f12b86aba96ed15512b763b5836a94bf329c2738a98923b49d417d891c85971a7c1654a5b8ed6190252cc159219d295e44a945a949b13bc51e4a33916e07ec0fa8a429457043c25c4a27849205c41a08322944b1b840b38a1094331b7c0b485350a0d2846b71870894170dec1ba801f140f04bc25b49f1820a19ca4dcc32918f52656aa9856692f705dcbd449358b8a36d2488d33111fd23be2b384bc91af2fc413e8b5888bb11742b548a7866e229cb9848d58fee2f62465c347273522e64d3899513e51efe2fd83ff07751ede15e8b5106762b7233dcee1086f071c18642bd94ae0a0cb95419983322a3c0cc969911ad06665c388d703320af430e84371951174684c92b711720fa41f292ba857b2d8c5c388d7057a324c30f84370f6e24d42108b8d0ba2316c46589b91961174615e843711aa0d042e887bf14c1066646b82bd170e2d8c103861f033210dc47782fb0cf60de41bb8375003a006405d806320d25674488467b91de0bec5b18b87057a066446b827d1926187c30e861b0c2617449a585af11960eec33d82fb0ece07e44bd80a1084227c419b86792ade13b440a880f107e22641fc8b792da927c65b08b552d5a14c41b3968f266d25ee5ad8c6917420cdcab785312e5a203a33dc8cb0e7e1d345dc8b6717522f049c08e2f07522ec434c81330cf6047c88548ef96c62e1c15e88d704fa324c30f84370c261edc49a95310842303cab78815107e0fe446583a9177d232e39f88c58aa251222e8cb87057a066430f8747068255a42e88847269641a2212d40d27c10af615e8b8711ae2d8c2128bc9119623bc4bd898d140e23140b38a8f2aa209f44f8854514a9281e46b842511de2e1c15e861d0c36232c2d7897b17921d1c39f83430f7e500c3918a610cce148c1908161151e27c63b3808929dd109646b89f1170e187421b8425195127c65c382bd0c3606645b188d70c3e10dc46a8ae7181e263408d813707020224820903907c60f3481f903b0a9e0eea4bdca4b04fa299246bc43712fe10dc5c397531759229e2a49382857b0af44538a51119f09f454748cb947609f451a48c5950a09f452648a7886e0af44bf47bf970e187430d81990e9a098c2e8824f2a4117465c3861d0c360664131824f2b1a16ba15ec2bd086e2664586827d15bd0af621b8b870c3a174415e8ca912f517464bd82bd170e109613e84ed0c3a139c5e142bd92f610945c3861f0c3a186c21b874d11ae0af446585af09ce27a4b8496d0857b27c461a84ed0ba20d2415e837b06ea007c2d688d1025e1a4c25c42bd83e2229c40887f709da187c30e861b0e9a281c2d786790236139c15e87bf051a2314b8486992ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x16342a68a1f885a4d7466a499fab723ce420d84150b1a15342ba8cc12b72106c20a899e941f0f1c1ec8f56882b106c79c95b906c21cf450784150ee61ddcb66857519963302507c54d2aa6074c2c74415a6960d84adc8f39082a1534b3a441588363ce41b0873d2e0a17e4adc87790eee17c420a45f98b4a0e5cbdc4415ab721de479c877308365b342fc83610e7e1ddc20a8fcd0cef380466c441588ea28742088397070217c4bce4361ab723ce4b6685750ae6106c33b8a0f0e7e1ddc3bc87731a0e34ec69b842d0c1a287c10484150b1e142c2a683611f65283eadc8f39083616342a68573199e56e420d899f9e7216342a696cd07025f1cbc5978d1ead19deadc8f392d9a15d42b9841b141e267c33b8a210b1a16542a781d51a1228743ea4a21ad9a267c33b8a0f2b723ce42ba85730ef21dcc6848d39082a28762cf97c6933f56e479c841b1a361534af8858d1cb2163c3bc82090ae6267c2168cde933f15cc5108a1d133e18342a48fc09a3715cc6674a0f8d6e56e479c96cd0ae6106c39f858d2896153c2a68d1b0c3e283c69cc6b70cee5d5c2168d389a2305dc0104ab789a61aa46888ab6af8f1244246847b1ec6142c7af4d1189da3442adcc5750ade56e466357bb88c61ab4b8355b99e725b342b6856f083656e41bd976108ae118c6698b7d2f7213341cb976f0b5e0ecc3ea81e9015e1d644fe97bb2f7b10b467657bb8ada15bc456877519e219dc67757b996fa104420b83b303c65a942d755b98ae615bcadc8cdc9277076c0f1893b0a4156e679c841b2dde5ee43a68747081256e426b57b99e72106cbdc81e30faa0ed40a296ef07320ddc01057b988365bbc1cb83771e72135c3a286ad2f521f54bd8c3b30b5d5ea60ee840b0a413ce62b8856f1e723392b77c4d509a6078c3a684169e733ce4ba64d59a81a1aa46ac4f39af62106c79c96cd0e6615d42b881c50e5a5ea426b81d30b1e50342ca85230ef25bbc2ad97b919222cbc55a8d0d1a1e342c17d83390c1a528ea518366af735ea420d8f3909ae074c2ca8779281a134c2fc83970be23f349a585f907b23daab77c5712ddd5ea620d873d28961d342b897a8af6b53b41b357b188363ce42b88773289616540e9974d09ae1d34bd4c64d26515d362b8857319b557c63b995f09e735e8cbd485f90aea15c42b9841b1e721cfc3bb87790ee6336c6628ce719d6105c30683970be23f3279ccf392f465ea420d85710b1a512ca3995f10a46516e99485750ae2072c3968cc5190633ac59089fb0c3e0ce404487d51b463c4413e9443172d3ce6bd196cd0ae2106cbd894731e7215a42c64f398ae2106cb6697a32f523ce499497b10b2a075c1bd85750ada15cc66d8cc52f561aa4ba6861f28b61d62bd5c57119a233a42768aa6a6535eac6734f398ada512c104873f0e861ddc3b9858f2b0a3ce42b4846d08e2105420b85a9099e4ca40f657b18eee1dccb7757a9883607542ca87792f513ce62ba85711e7233eabd4c5750ae25ea466280af2f5710b44fd57a98ae2339abd1c5710ade3392bcec4911ed55e3e0f184daaedb0774290551f8a32146c3a3951ea92305f4a484d1b8aea15ccbb64a0f941e10b468d4f398aea15c479c578d878e3dc2bc5c3d7090a0f6c1e2849d1f22376c7109789976a3e3a665cccb0cee3332bb7c6ef0de616babb6ccf91a0e19dc68457178b765c5abb0c5730ade3372babca210cee287ab96c74d0812136ab77ccd119d619dc674564b8b921ab42d74f399a1a19dc68748819f323ab22fcd6cd2c960f64b968f3911020f742fc4f398ae615bc7af86b908f65bbc2784881ae5a5b34440849508f651047144881ad9a1ae4b2586350b66220479c45f99f5e11ec2fc572dac9618d41e396cd0d720f642d983dd07c24d2c7ab8f631b9e39342d4972d1103214444085e6aea712347b157418aea15cc2b78d071a065c3e3bb858cac974d2cb2545f98bf23ebab77d6ef2e19592e7b883db1ee25b346f8964b090a5c34422884f2e81592eb2583c51f35592e1eb83a71f6616cc7e0970f0a1616a49fc8e37005a592aba8c4850bf35c34422884f1e710ec62ba857100da17e41d8574f8ee61632ba6c7752b955d0e3bb95caae833ce4246847b092a3f04b9fcfb3176a38da79cc5730ade3ce2b9bc5511cb15cb62b9856f0d7213c423a849508f638646d48f5eae570f747b8572187b23f02b25c5730ade124435c837f2c9613c29fcc4a527f15c7e2528da8ae2f12141bf94232e195c3e7e08df11f3639347d9570d8ae215cc32a844cade701d401056cda6965b347bb56ef90862132b76c85110555b8e01280352c0539462ba85731ca15b7e42884f2adbb15c42b980fb089d5b560e984d4ada300dc1c756cd87b23f5ab5fc02300b121fe2e08035103621fc9a3954cad7b1da42c347e3814e1f8ab57c2032d5d5ac63448b7cad5b0d5c3558758859f1a6c3a682cf042609e2788c07f1e215aa602696a8ad5717a42d7530da61a08b2b54c5d707415a9635884d8ad33531c14f5695ade65a54602867919ad446688c90fd07964422b4ac6772dbd5a368fb91db07aa4152b42c66d0cd21d62b40c6ad0eb219b426d56658cc619843ac56498dda0c92185d475061550be053942eabff1a9c35285aeabe315642c655cb8d521b42acec28315b95636218861f0ef2193aabdc68f0cb1) (ReplayFast.packedGroup 6 0x28841b0841b0812103c2098d170b1e16340e887771a0e1994253869088271024510840f0a9a0e02207c40906c239142094409881215d42b8840f1989104e2ba84090ae2106c5108c9106c219d439981c50e5a163c72c858d04122ad459787770ef21dcc5048d0d1a16343c14182fb0672118c1b5440f88362884b9b840906c21ccc2ba81cb038a1cb42b984130b4a2fdc58d841b1442345c20483610cea1ccc2ba81cb038a1cb439b84571982333463e840f15411cde20d8a211a2e10241b086750e6615d40e581c50e5a15cc6478d0915660ce42078cf90a9a1634ba0877905f6332c68244638e6e5962209c41b14425cdc68b840906c21ccc2ba81cb038a1cb42b984130cc619945078c8f165a34442a684629a23342467c86751a21283e20497ba8827106c5108d17082615345074d178ee6153c2c64413883615cc39681c5039615d43998361081228845fb86910eee163428584129a23103c5594bf797ee081c0e88675188e341c2a686911ab233e46478d091566103c5964d078a3a1cec2c64c478a9e4c2a5fbc5950b1e503438a854d0d2105ee0bd8d10944315bc2ba8409198d17e62d486968a2b1dfc1c64415aa361c1a204c4090e7a341cb82841b188e2fdc20a873f0ade17e428a85af07661f540578a208a2b106c204873d1a0e5c145fb85f9082a1cfc39d83611a2e115cbd885149a2f1dd43b886909a0f311cbb04ccb8e6e5964b234c4797ee102439d83610836311c2a6858f03a214742538a0e988f10243b987771a35307e9b48ba126c52fde2b8856f17ee339239bc3610cea1cdc0e2872d0c6a18e46834bf786c21054204877317ee1adc3494bf7af4610242b8877719d1105e104858e882b105420b974c943f1c1ca509646882f102420b8777082a0d84332873f0e7a106c26b936303a6078c2c787d52f5616a41b0841b095a0bfc530939520463c8220bc56f082a15c4672441586c21994204873b0e7a15cc2b784152b66147472d81d103b6105c50f84d71a322cfc2a28faf08fa11e471683851ec5287e204841b0e760d84332841508c714740e8858e882f106c2c783610d1a15cc2b792b71a6a2cfc60f854906760d2479f441586c210542a684b10aaa15bc50f441588120d8438a873b082a118c20b87750d3124eea5083688a2b1044bd487d4882f15cc2b78d311a6a34643328f010c1a105c290446388120d8438a87770d31105e2318fb3070a11f471b441588120d8438a85230cca169439f873b0e7a1ccc0e2841b082e5ea43ea83810a2a1ddc3bc85510be224ec66a8b1d19b231fc20a83391f9a18f4a53493b8702118c20a8b868a2b0d841c087150ade1a643ba8cd319da311c6784417af1e105a205c11b182d10261b0893b08161454204856f19a612c42aa8a1f9a2e267e5918c0b0adb046c554440b8a2a5e8c50f8515081215bc20d840b2a3e103622b8cd28817287c1b0856d133e07a4206840b2cca332a4cfc3b3143e0d8420d899f17ee198c6964bf78ada0d8450f8bf70836267c1d98d2d86f216ba5fbc6650a3a076c0ef972d2cc9287ebb085158a2a02f4a4985230ae2106c2ca947303aa287c2a695f128b5287e20d85150812287a28ad4930ae2106c28a854d289627ea28ac4090836512c4fb44098a2a106c2048bf71a5a15c42b984ed0b1a153c5614bf797ee34b628a86b708ea346e34c8360988f18342314bf78ae615bc20485711a5a11d45fb8c470aae2cfc60f8121026e345e1b08e3707b2391470c4c478ae215bc2b98d2d0dd61c8a5fbc3610e360e045074a298ad656ca4d5c17d0dee0c8228ac515081215cc2b78ac50812145468b85710ade15cc696836113562cfc60f811f17ee34d4734962b1a9e28a25fbc5730a2a15bc2048c1f17ee0cdc6534bf78df215cc28a856f08120d8468b8c1f023e26ac59f85711a5a11d434b86630cca2fdc72d861f1a62183471b81b11e8d2fde2b686630cca599472d8d4f036235524d5c5730ade26ac6534a298ae615bc4af85711a5a15b437596b12d5a1d6462386c705d638424d5c11d030215cc2b7895f0ae234b423a87330ada072c0e2872d135634d437596b1183e04dc17a8d4f1c221b1c3ac4a1d85ea28a24d5c67513560cec19c8bf68a2b102449d841b230e0d8433a87330396071439685730b1a153c6408b1f154a338c207c3391355102620785710ade339420481d52d11103e20481e90ada0d8420796650836145450e841106f25ee2683c36b114a1b0a665c37908365ee2510d7bd13f928763a284cd2f5114560f481e30ada106c3ac851506ee0e5cbb7451589b61454208440f8812078c3a6840f09b1283e50797211ec526ae2a395191355283e1eb972a933f189c1cb84168813102449dc57108365e8ca25935d26512346b32866512751026204841b082e0e5c3ea83b306f20d842b688d10b5e332c49dc66103ca135a468c3790cca16ba231cf7108f2122c7d9850b1f8110561ec86351ed510261b0841b081219943a6970516f9104e5078f9b078a3dc2204c74d2dde135c204893a86c3106cb668f392b720d8420a859503a607544cf88d1143a1f54209874d0c4e188c1bb84d708c616ba468c99f2b72106c20a859503ae07540e98f390b1a1534a2583610ada288446885f919961d345be846309ad332ebb787590faa1ab4bd84a21933e56e420d84151e72)) (q (ReplayFast.packedGroup 6 0x44e401d83e1242e0f5490a918d0bbe400c01a888d1a1e484c73291688bbf4d2c1f3918d144244e41ea921507d2486c511803b07c2485c11c9203043245a430188470f5a100439242198c6e17042d88aff04ce1f649a7887d0fce08642ef82f1050d343e57f82670fb24d3c6d94a2180760f541f3934b242a0f8490b8393242646344468231200522360118a2080774d2c1f3803b111a44e2511c5ff0a220f021c9c3fd2d5101e67889443077900ee9a583e70726432c01483e1242e0fa490d83d5242a083451180790802181c1df88470a16168c8b4939724325da40338373242600ec3c387dd1ee9288e1f3934b042634fc511916907aa48541f4921b0c063c4428887ad0e4b1c94b0b825b0641288e1f3934b1446343c9094da9adbe20aa69fc3e72696288c909934b07ce0f5490a884722d2343e8c68aff04ce1f649a7932294474d2c1f3921d07c2485c0648edd07d2486c1ea921507fa3edc00a804b077a144c0f6858b230d0e4e1f3934b243a0f8490b83d5242a288c69f8da90726484c1fe8fb7002a0ef2303c07908020ef21c9d34b07ce34fc89c83e907ce4d2c90d83e1242e032476e83d5242a0e4c2c48da90f7e343c90c84c11e2245a49bb8607105d3dd657f918c9b534d2c1f383e924360e4c2a8813689f713ecb1b4d3fa6960f9c89c83e1242e032476e83e924360f5490a8d3f09ee142c28892191b524bfc9b092210caa11ec7ba95c508713dd61f783fd2426171401d84c11eea0e5297fc39315c1461e1f383e12696485c1ea9215108e10e421d91690c5e02f48c6911584ce2bfc144c7d90fce0a226d4c64507fe10e269fc20d07260f9c1f0934b242e0fa490d83d5242a3c442b091690bee34fc88a86470e2a10e491083ef07fa16dc90985c50076461c90c8da9254f16942f85187a4260dbc32a9186a22b34fc9a583e707aa485478891690bee0fa490d83930ac606c42b083e1242e1efc10680c91dba343c90c8373222a1d64387952124420fbc1fe85b70caa484c2e2803b230f21c42609355072944561c9874529761c7a69fc3e907ce4d2c90d83930ac606c42b0876f1a7e1d14362871e9a7f0f9c9a583d5242a0fa490d8edd01920e4c1f092170f7e15843b7837928e21d62687d6851b51288e1f3934b111b08cc90e48498a2254821c9c3e707c24d2c90b83e924360f5490a84750962129491092190b6e19541c990031a1e484c260918d109208dc89c48498b8a0dcc1ea83e72696485442483ef108e34fc8b4484987aa0f9c9a592150b8a00ec1ca882f10561f7c3c28aff089a45a427b8f1087270f9c9a583e92436129490c84b12442195423a83e1242e0f5490a8393242639941fe85cb22d23edcb54839d002a44e425f83bd09ee11344248607a31a1f7c57f439387d20f9c9a5921b094a48642608037047608cc8c69203227203140ae977d26ed004626085bf06de1ae423d865514460044006839310561dfc9aa888d10f621c4303867e944719542df85b709821ae42288845108621f451150ab87fa0e82854c77f1d11429633290238a1611c27e1c21f04f13e4e953849d25011f0609d87c123f93dbe0f9808929351f8630b842d0fc24f227b4c2ef04fe22527b2c5352d153d6e14189c49eab12cc09b4aff84ce3df2575caeb1616119c57f4f4f8b8254527a3c2671f0d3cfe2858f8a9e730a3c9004f298af6533a780c53d28313bee21a88469db3531c1524eab8506109c52d430982ce0c22741cc0f14c2573272cc34506421bc434b41c3a2b64624181919881af08140dc40d181a2070c06b47c586a204ec3e24e27885252126d1c76102d214d46d14e01814254ca6f3c527075214262c394f30a1137661e693509b9b1cbc1864d83ad523c626acc5b5052135562d2869685db0cc41764d4f8d561b6269dcd3b2156423c1ec90a487bf0f7c1ee908c9a7734ec1ed83e725fd34ee96d83e1258d34e62f7864a9a6f17b42d74d2dad4607b267cc3d919f1346e2dc85b50b764c0a68bcf1104c534461ac87790c421d62686c5ef0eea0bf436c4d0b86ae050cb4e8d058d560b825b8d4dd03692da6a08864896cb389c10d40c9810a0d541ab83591d56342c7418d05019237340948ed916ca0984794830316d20b0c11d8efa96cb03240948ed91d56342c6828f6f06aa1d543a1835706b23da4324863716fe2dc41478b648193342c7418f6f1d5634147be87d90fce4d3c041808503d2075c9918f4f1a1a3d541f08f5b07fa03246c180e7018a4d9c14440c99a163a0c7b78eab1a0a3df43ec934f010a4c8c7a78d0d1eaa0f847ad83fd0fce1d543a1959f1ed2192431b80c90511343e1fe959e9a1b0f547b74d0b9ede0d541ac96171eaa09741ea8dcc9a130a9c5fe4d078b821782064c0bd019237647ad4d05810a099c7414cf986fa22fc1ed83d72151332e6da806299231f340994bf7a22a124c23e92cc978f07ec0ff898883174e0c819818b20991df6033877c965b3f0c5968f9326960f347b24b2f85d625d2596d34b1eca59b46f383e71f852ace1068bc6944303149ea4a0f8af615f42044a098982579246ac4292d79122607d84890caa114a33dc17702210bb6176828f0dc219e433d87f3057519ee3fc88030cf51cde46a88068d23027c3e344a78d52134a231c68b0b5d104e1ac86290eb1103e1028095037510262e5839c86c3) (q (ReplayFast.packedGroup 6 0x169c48b88f912ca522448285552fca24ba466c5ad2fba501c38d869286a323dc466835111ea257a1a8c8f7119a0ddc1bc837b1bea5c1426a977d07ee1d143a681db03c625b447e82f30a4210644b4895106a20ea44b7855f120e23f400f8379123204bc08d82ff21a90d4637c88f7119a0ddcb82874d06f20dec26a81e3083225443a281db0a4225a4bbe896d1bea11d42d6801f0ace0ea40c0835112320a84349867924512336466854d0ab2156c29185ad003e16ac2d3812f280e19d4349977d11f225944ae89172fc624ba47bc8f7119a2432487c5ad003e0dd41bd963d28b632ea486c90d2efa24f2486c939121a5fb44b1490d89da23ca47bc9592522257cbbe896d09da23f2321c76b04fe190a47ac37506ee0dec47b88f511f60f54486908691ef0ddc1bd88f720ee0f3c85384c121252436260908091f70dd41bb837906f649fa47ac3e7079a23d247bc37506ee0dec96684c12561233646f907d0a9a11d4add97ab127e240c49b88cd0752022447a48df91be25243bb907d08ea15642a6893f129e251c481860d20ee0ea449b978b2d3e243c98288cc91eb0ddc1bc837b2122130484b48df89ce23ca469c94509de252243bd76112b1186627488fe86a30ddcb82874d06f20dec26a81e30832076c3a2852107ee0d4409c869b2efa148c46988fd11ba23dc47f88fb11ea5e743b2855f083a0ea448086df2b6a1ffc43b861911be24bc17882ce91a70ddc1bd84d503b65c143a283f72efa0a342d6837511a613bc48389590abe1a4c48c84b9051e06c4190892891a70ddcb82874d06f20dec26a81e30832076c3a285212efa37d44ad896d121a25ac4a981fd0abe234c4b8886d102e3a0c49755a1afda240e49c855b120552260fe875f0a460de41bd811b2dce2574a48892702ce1b84b418a2507c210529ccc3392a8e53b4ab752e7a922159a96ec337125d4ad6a448906a0fb41f4479507786ee0de41bd9076a0fb138449c5077a5ce130496e4913922641f483b5291a5222564956d76111ed4a4626e84e111f94a2627588f8a4ff4ad426092aca4f3244c83ec3cf06ea0ddc1bd927f098249e27b7c42d1edd41de1bb837b20ee130483e51fd927a379e27288f2923f0224478491386ee0de41bd928909824a42469c4eb03fa5d842af8971083a5682168c52303020b423e0c3a927310fde1bb837b1bea247a168c2d106ee0dec26a81e306f25c143a6841903b61d142908df509de241c490896912a207c40b4835123fa15c43e087ff0142029c40588d312264cdca3e892885a30ddc1bd84d503c60de4b82874d0832076c3a2852102721a6cbbe8df5097e23ec47388ff11ea237447e841d03ee05a43b283a90b0e379c43288610e621ff441b82d1267e5b0c1fb57ed91e65df42768948afd707d40b48192afd31b7c3b08706afcf15541a457e58b5a16ac2d388f912ba2594bf1c6df2a615f760d897dcab5f1aacad757e183c21d62befc6ab05bd1fbe07e829386060a4c3f78872961705c418e44558ae615c422a4aeb95d62c2abeec01f025d5f6e00e88c6af9b12e438d84b69a1b1aac68657c7a6e20dfabdec7450e761b52529c5c514a55eee36997b98e8a1c7abd8c5272de15eae1bb83790c3e10c420857a98cea501abd1c1fd11a95e762ba88f4af1f1d3413a578d8b5a0dd41bd86930969522627288dc9f6b52247da552d8aa254b2bc5c62b06ee0de405c8418aefb1aa4b82552d82e654b2bb0c4ef09ca5d844ad86a912a95d86272970512a91a1e05c8686abe7132c9c5810b261517a62d285e916d12bae19c8aea96172bac58595f2a8eb51d4b48430b8dc20c2ababcbed17fa30ac19696aeae9b12f45705741acce303a4cac9950ad55cb6bd78ae0ae575a142385431868250c2b90c4350c9540c60bc9030ae0707dc29594169f973f2c1f38de8a83315040fb9418adf31ddc36c56f584125032b77d76b2df15b7e35a9702ad9b5b14522812114e55b1e35595b0ad7b1aacb51c76f0db159d6a9597752ce95a7617e951ead17400cb44c10f26c5497e1e6925eaceb211c13a565989d634c2b1bc45b2b7305148b455838cca11c2aa0cd6909d626daa99c6890b5d272e613842b13954476a99863d223954ce961863925ad548e10480ec953f2a7c1988a84aa3f28bcb7a8d68aa3713944da5287a50e438c24890f0a50f124c24a9286aa3354ac42354f3a62a5f32a67c45b097152861a48262a9271d1c13a5485a4a611ec92d5471a1fe123487c545b8e361a5a6d9c49309224482005c2670bee36cc0058244a87313fc8bb53c987b24f22597cb2f1ad1455e31b9156a7930f1c95c53978ad6159c9c1c50b09714daeac1856a92f725ec2b348798b5221e29b3c0af01520efa327c7710c9d4d460499522a65318840cc400f8606003c12353039352468297fc77724371aa436c52198ede1c7c3a28658a42b47ac24891c2a42702b413c5187815e187c21a87d4a2d31aa426b51398ee250ca865c42d2a814296a1c8124a0071ad4b634f758a162e82510c2510dea0c9243cc24d26b51f9e198828f2a7621e4a6b47258b824daa2efc0351cd500ee9a583e707aa48542ef807f22d200ec3f39003144244e401a87249a7f128c8524d0f87fa38e23f3d34b07ce0f5490a85df00fe45a401d9365017a463431b8231222a44e2392cd0f2319177e9a583e71442) (ReplayFast.packedGroup 6 0x165c2f246bf804a580a31dc63b0d7e179a7aec5cf2611006600c95328bd300642f44f37803254ba43cc01910f134de00c8d3688c700642314f0d80325bca771c0192edd3b8600c964a96d300645b4417b803205ea5b8c01916e13ae600c94dc9d570064a094e83803257fa737c019292d395e00c96b09cab0064b554e25803255924c6c0191319379e00c94de97bb00645ee416f803205ba6efc0192f85373600c97a496fb00645be4da38032395a6c8c0192b7d350600c95169a670064ad64d1d803252c2688c019271133e600c93d8986f0064a804bd9803252325e3c01928212f0e00c935a801300640044bb180324f025d1c019275506fe00c81be956700649d047cf80321f3a512c0192671287600c933a8e07006461b4021803200822d7c0190b5d007e29886150c1a1d7436f801f116a1c0a166c811101a1ff440182cc899313246074a0b83be5f82492c75d124923e619c88f88f8314c43e046438c2e190a503c343297125c619c8da292df106c67c48d18af6234248bc6a5122d25b63108fc292d7080c5e3496983fe56724b2c5771a21258e352945892bf1db49bc436186c238924aec3611d71256e1b08f5c92b30d846c8495586c23ea24a9c3611f4d25461b08ee2929f0d84786494986c2377a4a3c3611f5525161b08f8c927f0d847d1493d86c23eb249cc019284924de2e78ba2925f0ccc51248a78ec2229a495c1f7282d24a62d29758924f14d4b734925850241ba491c37d178524860fd8a1c92331abc9b749178b4a5c22489c1f12749244629e8e6e88cf0ca4233490f83ea556a486c2ef2b29241ea2193b28b5b1da42d649058ee652fa481c5352a8d24063bc938091ff0d8479b48fd8e765122098c1ff02610d8e9d1880f06c523ee21496ae91f314d4bf442cd9b9a0b32479c2091f4123a6474847908fa4342474d0d90926494a386c2070ab606da385c70d0e521c2a473d5192b112396315977491bf06bc46ec075012d171601b85c52c35234e678854916451f6e01687da919b1a9c2ec4877805a03ec3edc7db06fd1f9e6688c5f19b2333c3f38c3a900f302c4608bf086cb1d84b2283648fff1714559452f8a5e151c29d8d408317062ca1047fb8a42146c375856a8feb1fd419b833516791fd660d833915e51e0682891c107ce477a320cd4d06c5186600c868b296116b6100842f293516ae3ba94328b4f1aacb2e45958d560b8a26fd1f71bb2476a263d2f1213e4af41ea908e888f347494b928507964a921fbc78100b50dee20e97b086f3187c3244377a65219221bac843112e2ec2179c205012a30d2060c0ad1f85007e41f880b083e0ea49e79468803b05a436f85711eca1c2445a88b3039e224406086408033007c1ba837b00320bcc1bc92ad096e044c097837b00320dd4179801d06f24ab425b977d06ee5e321bcc2f3003a5df430c4377803a5df41bb837b1bea00642d6801f06ea04cc15084b5068a19d4530837706f6007426a970502721a6cbbe8df506f2248c607892b051e0fdc166437985e60ddc1bd801d09aa04e46fa84ef11ce239422388e885e70ddc1bd801d09aa074c00c97050e7a164409c977d1bea007c1ba88fd12da248427682f310ee12d425b867502264cbc1bc896f025e24641a28929088f0a3c77083f78ff61fd45ec8329125d0de600c837b06ea00741bb84d503a65c1439e859111fa5df44b684ed10ee12d42d6965e85a35b5c40341318c2a3aaa00ec0190b5a16ac2d391fd003a23e44af813128aa56a4bc6896309da2552098c019003e0dd41bd8a0723fa007448285ab0b4e16b447c8019003e0dd41bd89550262047498390f908ee43da00ec019003a282c83e401d803200744a294552f1a0fda00ec0192b52251200cc019127a379c4a282d1088e56ecbd58019127a0074bed8097030254b449f890306f224da223c01911be24f21fbc94909be24e21bcc37906f6111c1d488fb0926440a00cc0190302568446642cfa336467c1e691a88033233416897050e7a007404b892f06ee0dec26a81d31bea5df448881e302721d341fb80830b2a56ec07097ed003251ec16787ff0f7a148c48184c712490066bbe8e5506ee0dec6fa80190b4e08b4ba348cdaefa234c47947efa90a124423c926e86a3197c3f742d18b5a16ac2d3835105a234cc48388cd06a215fc46e88ff09ca4ad4472855f12264b7448048ff85a224f246ec94911ba0b4448388cd06a223fc486896509ca2402486c351120e0b444868181003e0cec47984e5025e5ea4a44490d922e139447248ff8ede1a3c376871e91bb0d440fb818105a2241c46685230b5a007c2d585a711ba04bca0386750d1e23fc47c88e511d2240419781670ebe1b8493c841491ff0b441a884e5122e249c4b2832f2911237616888cd12c6303c495832f12250b4646683510a4616b400f837706f20dec6fa970509aa5df41fb869b0e8a1d3409c81db03c61484488841905a213bc49b896b0542303c190892b051e0b343ff880b266d0b46bbe88ff119a0ddc1bd8df52e0a13540ed874507ee241c1a8857f0b5a007c15088e5064223a414782ed05a224042af88dc920f0d4448392ad0c3313ac30c490786a25df42bf85ad0b56169c948928912a923361a888cd121e4ab247bc439088623d60578418919b2334bbe83512fba501c33a868f11ea0c9c29185ad0b56)))) (q (q (ReplayFast.packedGroup 6 0x79c1af82b91e7603ec32a8373014a16cc4b0802908a63a041078067095a1f243c38df304723602256c5f71e91114e2bc857b030a4b74228961903ce0d7c01482b91e7603ec32a8373014a16cc4b08f971e6a01a4117823900723d246c0820d006a37ea228c01d1dae0ae470641e78476061600e83110e92079c0f0874f1da6061479384531df20ae4709835f04660b8c228953688a70c441308dc71e460c441f3934b1dfd0616188801d1da6199c3a781e7030a028c10982e3053e0e0c596874108a61c6c36c83f288a71d240f0845186463e5c12e8f091e460f546e34185862200747698383165a1d242bb857b03c206141f98d250e3612b47918eff09860f349488322830b0c441c18b2d08a212b477f801d1da606147098667047a3e74261845304c24c12229c74903d607640f0832308a609741248e551d4a039c6b444c38cce079c3a78ba488a71d240f0950288a30c442bc857b003a3b4cb0c8f13030a384c23e823d1f3a2a8a0c2c311003a3b4c3338383165a1d5c3a481e70e8207843a78ded265e59c425882e30646557c34b85cd04a2006200ec31107062cb40f585770af615f400e82af055a06141fa8e1309620d7c11e8d25026e17bcbe98f0e830b38f44bc8bbc803b0a341888383165a1d240f0877d0562007477c83211e9a3d4c11c8f3b1b02009411d80a50146258401a92b508fa016c3c68797268e2094aa688af051e3cb42568a88803b1df4158831107062cb400e8f271ea63c4c0c280a508fa11441198e4a88a30c441c18b2d1ea63c4c50792f11e0906162ed87410aee15ec3a786d92b0d007611c877d047627b40ec81eb04c2039c3be811301460e0c596871b1ea602944b085771af6386c6d68daf1b0e352c6ca8d5d0f5216d432f837f10362074421887d08a2114c2f1863b0bc2130c27384e30c7a18dc318887715aa26240c2801c9b5f36bc2da85b11ee536be01a89610aee15ec6d78dd1018a056435f8989130a1e5c27188850bc536be4b08d9f1ec136b60528d711d5e00d42da8f61276e1afa6bdc3831c8a2cb26b0cd69023e24524f6c23b014a0ac41468da7045e39cc76782611bf2031412d8e9b1de2099c31b82888efb0c443be89ed07ea384a4f6c21106220e0c5968e1f177a4b74789837301fa08f41198d7b04c2096c7918e4b1b8e39f475280350046019ca478afe92f308ec793488d8c6e29023bec3111df20fd611d835e86230e0c596888d1ea60fd411e89791ae23af41b989ed1d42199c5418e090566009407d8d611d5236f411982e703ce1d3c1718e43053e083401a8e6b06221e343be8e76950712c4a7d49ed92f222341c18b2d05520a9c7048ded1d5125e61fa823303b20fd411e81eb12f227b46b080e703ce0b9c3a9874f05c609e454185ef1361358644683f505ce1d240f381e10e9e098412e8e17064608cc15482e31cbe3b5a4f6c979111a0fd411e82e70e92079c0f0874f064e0acc153835b1c1a199c4f6825d06462e96119964e93db35840ec81eb0aee15ec6d680e7018a27b44f484e512f925e60ec888d07ea08f41c18b2d03d615dc2bd84b129f625e4153835b1aea2e940738dc3018a279c4f684dd13d12e961c18b2d096215dc2bc8ba492f308cc1c18b2d096253ec0f5875304f20b9c3a781e705c637b411e85770af2393c76b82c3174a36040ec81eb01ce372c4ba80c50bde25e2446c1e705ce1d3c446821305c61d0436a8a82911b0fd41c18b2d111a0adc15582b51b5e08cc7238e4f020606c40974daf846637fa446c3f5046639ca1fac0a506be0adc1598daf014600e41fa8f4d04c237e47678fd9111a08c46d34daf85ce1d3c0f3821305c61d046d753139dae09846e15309856250b270dce1b005a009c6b04e1b9c3600946c3530782b65022982cdc707ce3c8a978c4c1257a5834aed4f0f88824c4c7874c3385d630ca956ccf1255a2aba96ec23b1779429601690a4a57b13049bb486b856221aa95ac1591b014ab62728ce2a5233e5c7844f9d82b2056c6bd4f5984fe296a778cef105623f6256dc27f15b537ce01a803707e903c601b80f087070e0c9a58df31f3a0f2c7b94df387c60f447ac43838af215f49d783bd070637cc7b983e91ba137ce1f183e51be54a263a695c4a4ff14f44605279978e19323e1c7710c991f060b4857101421f0c3e0526f99f23cda929c1fd02361504aa49546914f0bdc33c860d114d48a63b0854901122482342c53d2d5d03c6260815901f613cc426877f10865842007c6570b6e1bf42fb8685112e1f5c078800e88a303ec24384508d5b1ab40a284d4a3fb1b3c1f951db8a7a14c461050d987d2472a853c6a90da9427e9a3887d1c820b04af3490382d2240a48fc53f123d425e22b84d4a12753643e046ef8dde11a472d4e038096380a848c76928bd423e044939ca10f14f446a5081878217fc39145cd84264fd42e680a28e6f1cdca9d507d816e008283bc4292ded41be38d86652d2e4fb2828c4572aa6154cb8e450982d207dc2844fc38956199436786948d5b134c78c86ad0541049e000800d024d0a261448f7c88a703ec2294317862e0d227d6c6eb0e3d3eae3ae860d2a853ea63a6873f0da53e9e2d788ad0be13e8e2a6859103a6554a7c6c34703793d9608284a9026520b64168a528bcf009caf28037105e1dfc3cb887b00b613b4aef45e58bce) (q (ReplayFast.packedGroup 6 0x3b2e81c9041079a40ea75ec493092a123c96a4eb593da0e82359c6b30d5e16ba314c6290c4a118cae34eaf8bfe0eba754cc0f14d613bc60b4ea58d8e1b341d7414d803605320c2c18519093a8661882eb151d3a6e75587229c9705747254e818e861d543244e7d943a38e273bcbdd06452ef65de92489ce7211c1e44e6b9fd605648564e559f525712727d5c514c1392e0ad8fe694b329648034bbd977a4aa2723c213010a07b451287989c871dbc38f4e3d8eda248270fc7450e761b4a70dc1a9034207b201cc49302b23d843ed8825001a00e270bc57f09e1384e0a681ec9aeb427435c8d751039383614d85ae9c131ea42d74dd3806a17046e94e03ab3232226ffc103004137ee37d8701237910560b486df082937e66fc8dfb12ee04844b94dfb823a047c4c94df99306271408d899c9be7132c14f81431b8d095e14a8257004137b603e81ec9bc7094430245199dc614626e8c73d0e9a19326e5c5a304b1371e2ca82e30b9217c26e1c9f904fa32026deca1d09a936e6b7684f09b5f21442784dad8d525c1a6d3c36f06e647426cfc46306bd36563a782a09b1f17fc1e14d8786b630e2211cc0d1806108c6054d8182f235ee0ba80209aeb21f42f24d71a3b228ce51991df078a472a6b3c43526b935763ba85ef2865352e17e95109a5b0bac79c4d1187661bccbb684189587138c2778ac284ab09540bc94aa9a171dcca4e4c91899a143428783af0026388a61bc3fd284d301e024804503d92ef68779015251a2eb43c687970efe20945de92a5180e4a1450484a12541301e80a85b51ec12ef680a8bad0f2e20945de928509324efa5decbad0f1a1dfc01281571412582495094f125552eb601b8bac976316cc9a14bad82ae009402d4ba58b7650f25b2c4d900be52ea5b0c4b12bd52b8e26b8145026512065718481222e125c87b448188fe120487f4ae395c6446a596c07b03d907060fa82f503812b561df83bd0bfe1472507c1ed1d721142009c0131c0527b60098f5c9323004c7d3498f80265a624c3c0132ddd25e6009972a92c3004c69648ad80263b62209c013082522360098c908ff3004c68547f380262d823e7c0132d011f360098d668f97004cbb547c980265a123d4c0132cc91e66009930c8efb004cb56475980263cba3abc0131b711d4e0098ee88e9f004ca6340078026001a3a4c0132ad91d060098d108ca3004cac2463b802630da318c0132991173600993c68afb004c456457b80264fd2004c013001115e60098bb08aef004c9b044ad80264e12229c0130f9d1146009865087eb004c3e643af80261d620f6c01303d90d8e0fa833506c6243a1c5c0132d0a57421c1ca9909ba2a521afce830da90c46009819b0ca109ee0098e03074107ae19c96ae802316cc00841e795262b041968a8883b305a4b8140a582b2029207dcbad09ba13ac5524013802603ec53341859902139454740fb802615dc2bd8fd1180d02962dd9308814716eca0440398f2e1afa00ec5a50d29004e0c2823b030a004c1178038802706140ec8013047235c2009c1d9030a0fd41068025006a028c76785790af6007475096191d7a19540c2801307ea03ec1b9826104b608ec6de8ecb1cee029403385b10bee25849de41e18c6e586a0ecc21303d61d4c13c818501461d042bb857b0e9e08ec32486d1176d028e0c2801307062cb438d81e723fa02944b080a30cce35ec0f08ded047209841f986971c361adc23a81d91b0e16d41c541d983b207ac07380a51b5e36b20f3c675003a0c44009832705761fdc45881e107062cb438d818503d615dc0ec8579262608e41308d751d42039c0ac80c5131e261c4c486df0ebe1c1a0f0c01307062cb438d8ded030a00741af91fd1c19004e00e8383165a004c0f08f532cae3bd20f0c013030a00741c18b2d03c23bd477282391aea079c05280a304f6391476e427b92c2061496e801d1c1a00942da8487115e367c75041e1830a08ec0c282390e9207841d7832300260e0c596827b1c8a02943a987410aee15ec3a78ecf1fb21924368888c84f702944b0818525ba09ec7dd8e9b1b4e3de4a008373115e08bc7ec881b1ce64d1c2c2954d0ca60b0414f427b86be06143a981eb0e8215dc2bd866701460f4c14f827b05fa11446d643af88a6004c0c292dd03b2078412e81b503ce02941af8961075e08e405184ad1b7a35746f180251af637442da84870987367c45744ad83d606140ec823904ba039c7cb84ad1b1e0e0c59683cf1c8a361a256c0a3042607ac3a982791f2e130c2568eb489870d7c0c387530e8203144c8899704fe19244d144ad87aa3b2a1d7c25d048606141d78df9095a08e46d344ad830e00a40348fbb01f60dcc0c28df3045e39cc767820d0f31114e0c292dd1e76385c1b980fb0476114c12e8dcb1f2e3cd4034818525ba385c0098f4d04723604012801d06220aec3f987f90ea607ac3a0857b03b2029405189611be608345b2878704ca1f4caa694d70c923aa407389b488a7004c7a68667030a1d4c3a481eb0e8215dc2bd81e106460f4c14f827b04760bf475484518c922eda009c1e706be0ae42298dcb04ba3a0410785790af6061496e84512c32079c1af82b908a6372c79d80fb0caa0dcc05285b312c212b43e584c31b0200946f9801300da59b479a44c384720612229c5790af6061496e84512c32) (ReplayFast.packedGroup 6 0x148c44e92730d722b3a507d74114c23bc4b578c8b2d422a7453c82ed1509068e5709587296e168c2d28693297e076c50781a2a97f07b473e84cf0102227c25a97e7077552ee1278324a87b04bc25e525d8bde50f2619c11117b717bc94493fa94ff30cc5ed8a7105d229fa5edc2ef05ea2f6a8b8cbd305d20bd453d5143a28645c492e8935235151d6a3a8b4d0a862cdaa5cc5cb0b925e9a930c3cd24c152c6924924107b248ea706ce0d064552ae938925507b2499aa51c10b03d9527676383e71b75526eabf96ae9df73f6c77d90688fff195c3ff45e9ab6e1dd42f486d308c652363338696913f006c0bc889ea9031dd43694b13806a1704b0d4b05a3360f6c8254ad3960a2b4c5fd832f18ad2b4e569833517d52c165898ad3160951d62a285491a4d4fd619b93f49c5f0a74717829ea7eb1d84a514111a91a0442796ccf116464cc464296910a921716a768196822308ec088430f99e22c8c6429475061d044608895bb0b8a3cb404a82ff0eea4a24368864b2b8a17a49a5861b2106118c2b58c991596111a796c1112b760bfc3ba92890da208e40758f2d2b8a17a49a5861b08c615aca404f2daa6a0814a6681bb05e65f4c99784b1015217e4a5e97868223098417f823901d610d4a9a95bb0eea56dcae285e90da2186c9fa846302220d242b58f2d108e1742796d3cb0d2d044607584352c0254d4be986971a6619943338f2d02210c3e591830f18c1525e1398fad0ac5523e3ad86790d853bc67788cf08b8b1714a46c2ff204f17bc8134e0d84a238341904da38eaa368a14dc24f06420a6c3815489943a135a2e2c5c505fd1a1657596ae8b8b1a142bf862f017a1dd42f792890da2522404a8091259257146b394330bd2186c231856b2ae6171464cc25d22fe1a5a2e2c57f2faa08bc34b86651b5a2d6c2e28aeb2f6613ac64c54898bde1dd434292890da215fc69c95c50bd252f4131861b2b7a4fd423182390d2e54d433285210ac25202a14c2050aaa06ea9c2c091143a3c9cbc984d5021a2f62989cd6726960254ac38ae12626036c32284511e9a5bea989d7271ba250a426c530b978e4c4a980d6a92f4d4b2611f8db48d0b098411d868505fd36feb508a8e8d0b08e4173928901d6106c3ba83270da21a14ae285e90c36118c96446858eea4a2436880eb08360c9cae285e90c36118c3428dbea59315fc54784eb2615409e3b885e90c92186c9c24fe1964e33dcb418c649fbf409c7ef83cd1fc1409e1f383cf204d4a2e03d82588b8b46dc9459011229217148ba4f05a6023c149648480824712dc3288122a90b2bbc5f8833918211f9e3f38c04a903098cade85d0a8bf19444bc54598d525a8aa1ec7711d0256dc2f48e550afa0062a16d6a90b9642541ce54299f6e567ca404d839b06425249ac2671269509e07280dd03d93bd677a83aea84b1dd42f44b4f969e0a72a10c6650221505e03e83bca827023c0105411a72e12f2a03c7a90d2950063a38722a0f74a7483d83e724f94a363a2928ca0eb0f641f09074a4e741cc1f492728af702142bd53f588c60e029ecc5b31ba54f3e0bd851aa78f076c0408a24a7830c8c0ba8d95063d4c361ab8a25004207b408582e4a617334c66c868518fd068e25e84b90346143c2b34e138b9a384a5bcc76716f11f3e3e796a50b5d1ac635885d89c4b0514986446988d24c2a6d1ce25004219446d153bd86aa07b25a3c0190e3d14962928b46a76f42541718e6f009601d48c383a4a7670fd432884b8a64b0efc1e447ff86de1ffa83cd07907aa4c929d5cfad0ad54e96924906307ce48ea9d0cd8320054e26ac397d12d52400a189c3131e4d4e1600c95c6a6f32a9c5438a512de22a82469d57f11a5293629f8a4d164d4dde577853f18154dbe2da85b123954d86b0e935b825a34cca595343846e36d299ed60104824ceeb54958ea613037c984504182b605747f1502f82ce24aa80dc157093a126c80d502182ae40bc24c9020984f410461353398d660b9299bc6b52b0d4c4e30285aea61b116c26a445d88ba159a984c0d907ea1c0a982d6e9146a048452552dd864a1bc476c52d59d7a446a95ac16918a94aae3a6873f0da94a8637886f51a6d3be62e596a4895b0d541d784ad1df14a463a881e509b14a363028ee0a3b301d416f90f78e8a43da8e8ce830da14506a1486d30d5608b287bc6050d654106568811b169140ee37b967c9fb31dc43244fd18d4e08b27ddc5c10b7e45027d3c5d90b5d3e760ba81ed020e0c920a6c0150299269608d89a49f2f4da4a364f798f924faa7b9cc8b17e219e46444ef198c230f47788c0a9e6b3cd46ca4f5d83ae07a40734f53ad8a5b3455e4f4d8f521a4a7a4d57f26793cee79387cb02fd3ce610281b69e6b0b6c16b82409e5f1d1418a82e49e5b02a40d88d33020a3ca656a85d09da71c4c7694f2781c6036c0f64f2380260e7a789c5a527d53c3e3b7877c921b084c4864f0183fa3c02356d37b0d593c2624c84809e0b120424e930098672fec6198a989dff279c4c182ef13a53be637885ae994f33c46538cf69deb3ca435885ae994f13bc55749bd938225dc17789bc87070e0c64c486790ce32fa64ccc99193a13945494383870613ac2708ca69de30bb46774ee9950e0bb453d4ee583fa25f276ed47f064a3b6637a85ae9daf19449f54ed38e320eba767d7cb2211))) (q (ReplayFast.packedGroup 6 0x395cae354abad8a2af2a53c76f0da551c65518c0502362c72a31c42b1a454e0e9c184bca8c31a5ca28d72f0f513abe2fd8eaea88b511464f544facd22a8a14cc29905c9363e6c78e2b0ef9511628593fea8630814a18543d8d1e1b5a515c1031455117622e84b8a85b18042fe8ea4a6db4db485c49278236249aa10c55f09691f3ea3087cea83b14fc59453eb8e62529a784ccd515462e4c61d8f0918fd4ede1fe9615296d4e269488ef4a70b59d4989533da67a534482c533d879a4cf29bcd775077e0ef43798ea4a6db11f48e25361a7d632ea9a1d77514460eba99ec3d5209d4cee03f8262958f4cec5638ad0a6771384b2c4f6d9eda585a989cf111356585a980c4d909a6051469f4f6d93563db296ad58b16454b3e8cd90b5090e468a4d9c9b3092212348e352c996062cf41968b0ea4e72cdc59984e5147d383e70791a70d7246aa935c5a508e5497e67c8278a2db1d143a385d8926b48f49239241227a45b431e8934a3fb1acc7375187897a12e42a68472a12f1d341724e558bde3952837c0352c6514262958508801f0abc0074877890e21da784c1fb1e113eae251906e9f0714c47d5486b893a21aa494c5a9125134463118d1084ab02c412a4f69884e51422bdc2130af539660b88e589e13185c7b44ebd8222598a740c4752d991f8614087e096972d2c59f84e71485389671283d924bd389693283c524d538360ba8e0c9b37122c6cd4dd19d7a51c221ac43529553736afc96189b37124496a4d67897212f42aa84729943199ca104111ab7604424d2c1f11349324e5ec960095d74d2c2e8489395d6224a4cac3e323c9264651282e091271a8c64546db951e046c586448389063c2496745e98bd24164a2790528bd317a48e183e723d117a61f083db2395119e23391a0886b224c1eb83dd24b10c4e651833b161d04462f4811104765c82088c1110bd20bf49c485e90626044417e835705ae10d471285eb13223aac3339402886b17a411d81110bd2265404a961d05fa024451283570c963c9c9a583f32e9a15ac2b3850f09710c4e08885e9132a025417e92c9062610d48c397211ace5c9c9a58dd1046a1dc417291fd0db64e5cba643138bd2044417e938906260d0c3b88ca10bd22654088835705aa324c79386451b350c4e08889950bd2328404a82fd06924e241ab82d5062532862f48995259204441ab97271ba2192c2f5823505ca32842be87c32e0237345ad80ab1bbd32864ca81110bd24b24b938dd10c9608d417285eb28c6097c04a82fd06920a5c14a8bc70b5e2f6469986051bbe4ebc204955315c130ce8019586943f4d8cac349958bd208e461995b7022217a417e95352c02287c9a58ca104b638941f98ae126c212f4a6689949c4b52f43b8940316d21a34aaf4ca1986604442f482fd143e4d2cb0095b704c6324c1f98ae126c212f425c938b068226564ca9586992704442f482fd2e421dc41a1864927162d6cbe84a1f98665c8408885e905fa4e223adc75b143d30ce11d85e894f31acc17145e9822217a40488a7901c24d0c6e88e6e94f317a40888c330bde29e2619c091144a0d5c32582412b6e3c9c11282e102162f6253cc1110bd2024451285eb14f210d47c18dd1276e3774170946d2d122f622f4c1111a1a17a40889587046242522f4c1112c0230cc2f78d0524ba571430d85e8986703ac21a960118660904adb933a986703ac21a8a79822250b4be8437b952e2a1454c8a4f06f62a42526c34327165f32468c2f9194107be17b82f5157d068e17a8aac8223068c64987711866293408881ef1926068c53c826104823aaca0187710e4609742f58d6718661914712839d11a216bc34a86050aa64eba712d5870122566c3a8938494f3068c3b88d672d5207bc0488c33046656dcbd34a4dae4e29e244ed36d0c2107be0d181111866324c07596011d0208cc0888c93034630cc075960114c23a04755864508363d74a9a87711ace507444e97932b0e2b84ba08ef509aa389484b937b1a66008451080e72fa6094c0f78263064e29346428b23187a31845548cef2287591c77dc13b051e059c1664a4d949a5abcb509378913b068c6498111269603ac619960114c23a043228f5d0ee23aac1d785eb2a6a359c20483a1099a005c3ab812f15c2450c25b871b11393a063b886492b6e0904b99958e9927068c3b88d671866324c04880e126961f0c99497751ae1324e0d1877118660444530823d0c924d2c99493da912749ac92883e324cd119e8d483d92335068e0d188932696024404a8c3302223a04649826104ba298477d864701c6511404a93132e820d540428ea31dee39ec233826716ed3bee50e8dd12912265457092b708b61a4ca1e4c939866561a449cc33022229849a58efb034617ac0888e812c0230cc570958714c2324c07586471eba3d349a5953504c641a49a58647086a224c1d7914309aa425c9bd86072fa6283a8a1cfb7099a1d5ca9384b89d0308f40d14a7994f2561a6dac7c909ad29e657092b724f1068e61981112e4256dc0d180911b6a4c0412041a3ab6e5c84619811103464cf2507c25b2eed068e9a5823118660444b908e81297a192c20d806101ca037453095b70c5e02f40d1889d9df6098a0d1cae12b0e2984193825b0346450cbd384d32afa1164349889f141e3bc4ba08a61113a5a849c68ca6913b) (q (ReplayFast.packedGroup 6 0x28941724f9395e614cc60a4f79940633d42138ccc9953280c2168cf498eb5544651832918dd25be1948c748feb1fd44b78337065231da5efc73d17bd30a65318a77065a29923fac7f517f519b6afc8ba1063e0c743369696980f3e4c8754b4da3b630a25a1cb4d0a5a2d0a5efc7450e9a3bd2529cba12bf24e2a086c10d19511a461a98690911f223c52949cb8e8a1d343a88ef4930b4ef415044dd89ba13ac4c249c99392272a5c6c3cf07ce4bb217ccb57171a0be45274b2d835206844c34abf82220de61bc864a8a433b8c29049cf8362502a21dc3d9078e49ea1bcc3790875269eabe9244914b465c8f0916723e60a9c1a847cd9d6204d2318c631056e0aac8644631a1e20aa490842dd8c6255b416e464d805a009c7f3464795661c7a322c7711d3512b61aa8f79292101de03b8b2c85bb18c460342cf957e2a4c17b8a6a84f709042f782cf04f60b74530427b84f60b3c3238fdb08624f6c77090690b16211c1318b5f2dfa589c25f84ad1a160ef41dd8015003616a47db90230fde273c8058aa2895b5bf4b4a88a484f7068c12e8261059e191c3bc84ad16be191421885eb0ef219341038093289206842a893af17be4a3413d959a8c9b191421885eb0ef204444d395e9012e3edc755944f271112b69c7864d0332119a16ed09516bd0b3e0d182dd059e191c2188ee120d215342ad8559108e0eeca9083bd04c616a400d8693025e0d2444f9095230d0b7616786450c8e10c43bc8111228617ac130825d14c212b43e6855b0126493c51290f705ba4eb49c58ad48f9b0d5c75880970f9a47628a1c2cf0c8e1de42f5826104ba450c9c089a78c8a1de4088809700ea269a8a1c7790ab23a6a167c2cf0c8e1de43269373033217a2167c6470ef249e4326935d26e616a40cc92e303460b3a750d61704c52f4e5e991711d4144fe9ca8a7aa18f10040f640b7816e0e8a839d69b24ee1bfc9385071a37a46ec37d91b6a0cf3abc9ca4e03829241c244ed27d251e0f3494e44ad8222227425687452b09068e70197990346303a823c07f270941161338726939f44fc1f3904520ce273c8235071816e4fc24d3d23f261622fa4d0c3cd233d265e4d389a1132d41b662b9484a0cb078c9e34ee19dc241941f283e724e1419683883e320d93c1e15782b9218d29ee53d906507c6498277dc7450bb13106096819b002600825efc0c91e3e0f347834a7ba4b249c41e59264914b49dc92d83e720e5227625687452ad11a7e2778ce88c8f09042ed85ef2b0e4254bd0974114c2191c19382610d3e0d1c1a1811112d622744528c3d19de2c8c8a18c60914b13bc40c8c41164e3bec632489d822225fc5548a3d17be5bda34fc11112d62294b75956f1022228444e8c3d19de1a7ca47489d822213bc5008bdf2719191e12085ef2b0e425453097412f422b8423a85eb022218bc44e93290c8e1dc475587232806157c92a868d2afe098c9fe90688c8f09042f7862f15c211d4bd097412b0e4254530889d265204444b585db114a5bac19b956f2962296477b92491022106c32381130fee3d3415f95590df65abc67748a594f62ab4557869f2b9a2294a47489da3363fcc8d49199004e0cdc44e85f722b609749ed558b947a329cb418a86a4ab1a342d7524f812639ba832d25507a2493a77cc7cb012d3b8692c925507d241926dacef90b5e3b846da446b8f9211aaac2c6b32aff513c04b557da4760f8c924556d84a216baa27c07504a6181244ec5b9113a0dfa22cc459097103ee07d944e9d2f303c27484ed14e1389671292591d2e4942985c355095a1d14985874f063d05fe00b817ea083181ca0b83bd002a258253ad04114e9477e1e591deaacb461cb97838aaab7134476b4e39ad5238e2aa1c629054154f638d856aaa67044421d552faf7a55daa96c7530b5d38e684a839d1c72174c1714c07a98216ba0bfc01502fe301aa8bc6b305bd015e0138056aa07009c0168fe48c0317f430085769b5f208435c8daea59307ec56e50898d961b142bc87a90d2d396e085832298d718a415149c9885a10a44e44beb966e32741958c6a8a4b14bc29c85248feb2fac1968c2887b70f6c94243138fea0c4c5fa4c5798ae322c19d8b0c9ba356cc72d4d9b9b36374265cd0892592328c1998c5298af0cdc19a8b289713322c6428529190525be62b8331197122fe3518b8918210f7e45f896f07bd42269648339065631ba1efc3df25a60f8484452f3883e33f2658c17b282d3256818802098b732545c68cb12de2316a96fd2f3230a4b7c1a8922a953b18acbeb4a95952a138c54e450582d21412a64c4bd299212e2a80c17b0a413b760ba8edca9e33b8c28e54dfa36647ac8c79163001e47a2a51c3570c5254f2a37c74d21ed50ee053946e9e0b00b4a1d4629820e528a24dc1ff1249120e314921289033c14240849b090549363bb87730d31353e3bb8d4ea2df1fa4142513fa49a45bc4e7913e8da71d443a186d29d9f05cc76754dda85a118a767c5551e713b2e7658bcd9d9e0f541f390f2958f2b1c5e654d99d5e0eeaa68d32d0cce4ef60858107277a0a7aa64c50f08e5531e75783c0a1b342e4819905587ce430a827d055209e43648e35055a0aa0f8c1f29058a0ab47dc1f39054a67b211c3c04e5b9cb60d22493cb17124d1e0699e8780a97f122c24990c0a17f124c23c90bea96f) (ReplayFast.packedGroup 6 0x3fbe31495429fdb48d45c6905c9fd70e6478c4d59964a10a459142919fda3ffa0f0d545201a07841488d590b724aa20f0cfeb20263fbc80a85c103c140368069284aacb3fd489480352a89351e6a38b0caa8b46b47fa8d592371541e3a19506a01b4a0c8069145162645ca464c4291815015e02b80271191550eaa1972f1b29505e2899416971b2e341ea92b8a67b224c83c52f98ace0e7a8e6d57b22af1cf43a294d309621c7a854d0a9115d41e683c954481d304440744f239eba3c8a074c41b01d22d42791d5351e4544deab284b89f4f04447d380ea98432d9c615827f18012bd657a8c209f4f5dcc07347ff81f21ffa772c7471f4d308657b8533184125ae4b58ee4a24b47348af918d001e472a891d125226a44dc0079122a2ab46dc8fc91f72326003c8b2507fa2aa455c8975075835e5c6a800c25d04e90f5e1eb91ca87b741d41ed4ff183f21a4228bc51707793bee38f8efb0c8d0f6e1ed907e9fdb3fb47fa9001001e3fc28c2d29925f24bdc915800f2309441699e8262a02f0f8c1e691049fbb407c80b83d51fb9416e00d845b29111ab678c86aca093087ca955033a066416c1589048a3b714f48ed4ee584023b926cad59f1b29146e56a851a9a9b353451d4c25a386124c85e4b4d984a2d32681c56f0ae615d468153cba7960d22affc1db27d957ae2bd822c98730bac61c55818036383412c55558c7a2a02261c5b5098550c64698f3ca3b7149c6594c25a3b6149c612445d88ba15aa6bdc31d1bde35ea523ca432b02291aa14ce0f1632303a565c12d00111f360d787cc91732b2c21588b8a6370a5498d530795622af42138982a4a704dc93d4c2d951a0cc419b82eb18590c460ef83108987009c26140f188fa03c2358c173285111a60bb84688c4f189c3585081812a50c279ac73d1e6937ce3338df285370a6c1914f3b81c63cea3ddc1f30f75408619d92529933098464c4b138c6e2c4a80dd01b2041105629a84148623074418844c38b82130a5a3c493260d1f060f987c0968701d484045258ede2d1a1f8c3f10a4a2d0a040c1db03c60202754c12d0041396e1508e5b053d042e150829f02164f9a74bce971d5124e649c8cf904ed08aeaaa822b2b7f1d3473755bb85022762004c213010a0022accd5bb181d42a6854881a93971cf44e553d1a9122874acc4b19ab7e2c62318c63127a1579e1508e0d053d577e8cc91ab055e4622ae8c22705c556feadf90c5056646f2adfc2b5056e42daaded739145d56ee17c82fb14952c668cc91ab057242d2588c62905391e960f9842d01121e92414c82916222c6257ac5270a7e2bd29a9c9cd18560a0c60052e7a5ce0d22986cb23163e139451e48298a661524659404fa98220a40e881dd02f20b5c027930ca6374c6c0104b118a622c4282bd35320ad287e50f82feaa830884aa04d4184423502adad1af225246d4978918aab5b46e435c91bcab43400c5af4a318d52566a18ac2d7062a0eba516ca2d085210ac518559f86aa0a720bdc17b0a415676125954aab331cf48a15595a6d612e218bc34906aa0c5a0dac88d0369562e24880c8ab0b010c031557f86b226c2791cd571e45559e9bb889296bb09fc5ae4b4f8ee651324ddc27f188915762ae9320862f07b418b83ae873f12d45a78472857b0af44dd40b9aace02d405c839ea8ff2f0ca3f954aaafb03148425579961a14cc641556d83ae1642620c1a51881554606d9578aa334ecc79d4b4fadb612f247dcbe511f5263ea8c961684e358844c78271169d3f8677897412b1613bc7f04b2789de2c9a230cbc308c2552e49c934caa8309bc6a05311a62210b421489fc9acf4ecc6b35521991633d413f8b9ea91f2af44c182831525503e5c9940f19a9521625e8997896a041409747b793521edc4cb4dbd9b7a2d7aa27c475026e4a1aa10c77723a14fc61048c348373081c0dc53e1aa56484c21e53c7a8863c44343535b98fe335414189f68d0b1a140c24f5baa6a4d6ca664ba998323d6c5fa4b5196a210a45d453bd850630fa9d6c09300414e3e6068bf10506270a9bbc12f2c3a040418e48fb981a2fc4605937711f54e260979385ae3603fc0808f26a6e7514434a4be597ca2fc41958aee95b72b6c13f8b5d09d6292a99cd0b121c643b47f38bc521594c2e5fa8c53065e2c3a976cadb160d4a76293853f16414a3ea2196a91786552c9a6528d845e27c293dc313112619b424046b38d6649e27c6c55f1f19085610a8e40a4f3587409780ff05c949deb16933905fd49c60ee81d503690a66bc78298a38b11dc8e25265aa822452930d1b724b34524808928122ea2f149515255a9160c924f8c27517864d343a687471272040c4f851f3927209da87bd0f71a494786af68133144a040c172429997864d340f18299127147669c59671284258728cfca2b05c943c616a82d71672282c0f64d49990e33d419c8b24953f0e243f64a8d953e0ca419b8a8c98b74cbc9bd84b6945b28b42168d4886f7230462d84ef06f541f687883ae816702cc83e4b0186522c0214bc2972829431ebe4843c8d630e5c35847ad8f5a431a8b3c61727c1450e4e584d6833f069c0cf81eca1ef400c5299362a1e315ec31650c993ce267419589dc997357e465c4081810228721b2c32d06c9408ea9b93330cde55a259cc1ed063631aa098cb39161e26740988b2aa017)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfa563d34b290923be2a485311641120ea3782e4883308ec06b809511de0984117825d251a2b1c09781052c3a549c09b972705fe49e4ad1900322ae0e8cab3841909052b1ea2582ff0e7a49e2477c0d701b6038c9c4831103da023c4774a8b8ee6191a529d3ed1356159a505d64304ce45bc3e848ef944a0bfa06bc23b01ad1fee10480af086603ba3eacae12df6561a3c5c111155610a455446e797560d22326d29d118118f62e78ba68b07321c5928ce712e233d2101c1fd0406299218ac2d313090a5e9d08b5e83c34a6c93e91470986403a06bc29701ae2c9c18a822f012a024412e8583269653fc23a80bd0c7a224c0f095648c7b57e4191873b097a512c2b341e1ae4e53fc23a80bd03c200bc01094f30c7a0824b7a8d5705fe12f42a693af28de467a31ec0bd0222565425d925908be3d222c1d34b012a09cc2ac825d29fe56942a98475045e02f42c18be52ac9160e139825d29fe5694b0d822f2b12024404a972701060444b018d1b0b062c1c815910d0c9a02bc3ea8a231c861c7c17f873d05820b949c586e70c7a18e483791588dcf41fc261803525fa4bec7c092f5042e1e2c745464d960e4ebc933907f09864bec1e692e08b0708bc1738111017a4ce4a79864d06fe20943f5828b0dce206440a87bd164a160c67346e78222309a24cca2529f9116625e8e1b143a359a14bd34b062a025414b80d708ea2c9c11780bd08b241b4ab24459862a036cacf825d0122025414b80d7164e08bc24c88932bf21b9c25e843301c6036c0888589276644dc22c95cb143a0bfc0cc8f2720061ad459c8a0a8dcf57e404a88ee89330c5412e80d7164e08bc07180db08ea02f49d98bd9005e078214bd34b062a024406b8b27052e126490c82fe852f0c5412e80d7164e09cc2ac822f02224f9c37681751c862f6417f82972992380c21c449984e6157c2a980e301b62894a8c40d7964e0c5411784990dce53fc06b8273017a09741c092530ff62a2a373c499164e0c5411786e7010602f404a825d0ad20e04afc88930ff64f0c85b9565093a46f23fdc111017a53cc99c8e81158d1b9e1178b27093253fc18a809504ba56941c094f72c36484c291972729fe0b9c088856327561cf43b782ff05ca294c3fd86e715a62c1c56d9445162a4c2a56dcadb2f9d1b9e05e86e7288a5592373c1111675126659383150dce09cc1c080db083608bc05e809504ba567c93d926109322a2e64f95648933044405e9339201a126454546e7862a2c9c373838101b6106c088809504ba567c2b495f911264a1c54546e7964e586c18a80e301b608bc0488f2308661dcc38f8efb0e8a522c37386ed1cfa0bfc63582e49e470c5412e8095045e2c9c9d5876f21ee0bfa593c261062928ae37f8dfb23fd1e3e8fb86fd23f1120e8da91bb235e46e400891bc862b4d2c18a445d947a2c9c591438386421d14a459654862b0e0c25e845d07060c5413187190f0111761c18315045e098c38c845d27e2120a22ec26308ba1c669c18f1088bb12e47ad871908ba4dac93784828e33586c90984838222585424197ac8adb061c8464315870654d418a82050e1a3e9a241cfdd02b23b2a230c36f006e1e3a18ad34b062910660888bb6862b0e0cb009535045e0c5410496b901ce0d2405480ab04b6008451594cf1dba283c791916c862b0e0c25c83272a6a08bc173831505fa522c9bd8a0f2b8e120c25e8523097203ac20d9535022255ec2a989630d521a9c23980171f4e10e41d181d508323c44b24846111f640cc0c290552d5e15b4591446181d6044420d81852d5e5dc218ac383097212f4b009535045e044417f871924aa0d2412d8f2f08c20c9418a8199272e1e0292ac4bd01d6044492a84390f020ff4be85255ac02044492a92131da6503e35a8bb6a4ab1d3452682e4a3a3170410e4baba4aa0bfa1c1d5350706533479c94b301d6096c6998bab2916571c8e894210aa2181c30251d1840a3e9a691d5431a452eae117962087070e0c11796272b8e484ca458e4301d60e0420d811104c62eaca1082511126513c5454baba916390c075841b0ad604446cd831315150e0e11782e72c4e0bf4ae392132b8e522c19380eb0702106c088825b0706082421987772842039c86386d10b52181435496390c0e32ec6858a8a958f0444a554a8b98fe19dca078b1c8707096ca45832701d60e0420d96012a6a2eac1a48a0f26f645a465d8a290aca04441c18ac729362a2c8274bab916e571ca458327083604443b7865912c655dc8e886a90a4618141d396390ac632ec1d98383158e5cf4b578815175633f441f943aac4f2b8410480e7045e34ccb10cb5f2d160bfaafdceaf26cd415682a90b8a7574eac2b145e3abf6178ab0dc73f0e8e1c7ab0ac4c720f20ae47654baf8cf22eba20eccff083a348aa3bd4f328ed5846376960d8ee61c7a976c6970e1e15da953d06d27da2f924f6c9ed0745351e80195a307492f965f28b019a8e0cd45804fdfa54e1a526e5c9ab1b9614827eecfdf1fb91c6638c877aa4cf5e149768422a45748ac93382a725bd582601a9006ac07044405e911d160e4032acfc22f04ba4d32969d1c725a218dc96955458dda390a5aecbf516ba3062aa1ca8b193953b68db91ad079646c2954c7150e1e282a91ac04d00414176a7697eaa02b01f41df44db9396136a809c6670215) (ReplayFast.packedGroup 6 0x41849188b27246525ae11c90052472232c11d92370b6208bc89d91970c6e1c9c12e826722d5232e91c803b20c122262858f108c17056424990a48623549c01e8311034a17322fac1111895137611c80d688b717dc2fa918287db4e2c6fa8e2e86671b841999418868b17dc2fa917c860b531c00d8978859f47ec7ff90a923ad0b168fa8ffd2152474a0dfce69078102c60df80b1269627241a39455058a025404982cf28b20c141a2855f15c10d16a69959b29120d14232845b29ea44fa1a2c021246a010c13d8442860b27241679459058a06fc058934b086a157c2ab94f5272a3892167c2cf068e5154a69855f01f50b3e4e494552d46561a162c0b126963b84058934b068e38220dfc0b1269627241a3945529ca09cc9c88e7d294e349474b81bf1c12024c0d7948926f618c4101cf072f7e43820dfcc1f1a4902c64e48347059e29843b797bb068e0b3c5308689037e168c37495e7068a1dbc3918523016253e4a2a8a7f24ba312c3b488cb0ade4d2c4e483ed04c62f5c1e4841b20f21e041ad84dd054e080c5f18b5717a2161c1a783050c2e0b149e944dd9fda18dc913905f079e487a1f6c5230b46579c6258a7f0302020c04a8093034206a40d7896b119e23542148863106a29741d383ed07d6182c26e9477217a463c15980f9184a3c1226ec8cf189629fc53086072436391c12080511112137477f4a5d9ae210fc5be82e384ba18120dfc2cf14c20d1ca7c89c9037d02c63448d1d01620d1c67c94f90ede232c4e4807905c606fe0df96a285c71ba4a4c42cfa6960d1c167855f29a63774171822715661c8c740809315962644b43802085f3566417c82f705ea2972740c3470abe534c9a58f8d26560b8498d91d885c7493c99582e291a31aac927932b0b290b3e4e496bd28aa2b820f7c2cf1d0207bc4684e81981e0bec5fa4e09a0d234be5eb826290131f5c4044acf88362d44a4f93109587149c5618d2f159d358667c97d49a27586c7ec49c99e5a0d1c74d82731d0206bc04a8f231cfa586ca728e0928aa08cc11d825d249e09d453089c924da2c646b08d132e2224524e4c9c926053cb61a38e9b04e63a0404a8e0927c53c8e3b785ed0c8d3a061a38e9b04e6382474092711e5a4f8c7914f2d847a5f4a791c3471d3609cc1318bd729ca0e041e44e81868e3a6c139944104c62f5c70494551d024f8c1e44f0ba0160bfa77dd22b25313ade6b089a89d3738241a394551df61dbc2f686cf0d8a3a6c4658ab30e463c2c04a809327c64c441198879249e3adc34783810d8a1dbca6389b11ae13c2e77d876f068e17b455987231d363824a2a8e8127c64c4436782630c0209341ab8eb79e16233c75b4e81840a3a0277dce090be2172c2e4834728aa3bec791932b2b1d3c8e2af8fde9df751547048093297217c274dc6891a6d3a0611e8fa6979f0b0c5e74e7d8e7a5ee2721c7150e1e1ea4a964e098ee20d1c74d855f07021b9e11d86e69b9700747044dc384e61c8c00e8ab29acf446480b90f907a243ca6abcddf05fd34fe7ae80d69a37556c0f64c9f81ae0d5cae782fe98d343c44c24c33a6f656cca9f4c27ae2a400a5fdc43126b92eae0d78758974f1434a2f4439aa6610e259dc3a90f3a20dc7b44895912a20543d1883f2c7e034a593c1af27112c56a2a9640958f1294aea4a5785be199c2d74a538bee091a321c27f14ae190a4cbc7610e1125ee39f940091f7172c85548cf965e26a2414c6511a7d20162a684571f4616443a296c08f830d242b49491108e40ea373c233047a09ea158c2b129691ace41488ef0d372e7c13e8a028abb370c5ca441991de2ca21c1ca51119e25fa192cb0d190631f43e08c8a852f07cc044819084bf2ddc5b697671729035e11d80d6835b06b49c440d7864a03ac04a8325052e035c12f80eb026e09848e68261025e0404b0e80832dea044c17381110706148c52988931e5a23eca3b895f1556321c4908b248707265c09b425f864a03ac14b832501ae04dcb7a84af291655dc7b2812f02021474469961d05fa1adc12f8321112651dc95291b72546179443d822f04ba1f5c9a39149001645d212fc25f0dcd0c961928205012a3e9c06b8325012a54d4b008b152fa602bc14b82fd0702106411782630aba211cbbc8383117e41e220cc325052e035c0d895a8864b035c14b938908320c9411782632c3a411c9a5812f026e522c8e6897b29090c961938419052e035c9c49535026e106c17e82e7022210e4117952b269604bcb0e825b2c6e522ca4286e7064a148c2a986590d360614b5788fb19da339461e8b9918c2185c3b5880488330a5c06b93892a6a04dc17e820918d21ddcba18fa10da25134a4586a70d4a12bc2a69333208204bc5078e0d2679080e1018a7103f62fea14bc419052e03aa2c9c2090b251abe2ac8272852f1064b00953501ae2b1c11786af026e53ec1028d57052e0bfa357cf5b025e587435986af22ae2b6a357c263020a3d6c82393b12c0254d4088843926960bfca9582e52006372c35792f88d67098cb0e90472c020bfc9a595a30d662a2c128933c958f035c563813705fe0d04b1295ed045e4c64ad04ac788325804a9a80d7158e2c54117961d18660bfa58ac7572fa602a47544ac78832035c1178ac695b749e417f4ac7aa6a580410481ed015202ac754961d04b62b1c2a686070906)) (q (ReplayFast.packedGroup 6 0x456c8d491892336468c242800e880f577c0e18bee8623577c15382b5007502d66bd80b51a4909ee5eb827b080e5c6c04995b7132212d40d2819b035e075c530831100122b2c08283f50a3b0e0428e431183ae09041888cca896b2f6c203c23b2b6e192c13d971b0126101c565900b05fe56acbb195c4880f06940cd823b2b6e52f432581d702662234b1280ff057a1dd42d583af080e261a15ec2ff045e478213dc2bd04f50dee561837a84f7040c0eb812f0336069404980090c7609ea15ec23b297a040c12e8261025e53ec0d795692ce24e2c25a428185020af4081825d04c2075c09794fb0126408c62082fd0d5a547a15ec281020626a412e8261025e02c40d79023001223441f995bd04e63a5c15e43ada9a625ec2bc428185025c6a157c12f05fe03fc241428184c241d414082af045e024c6b483ad05fe56a44db85ad09d624522d6d5a9136e078c0eb8c4100be546a1d6d0032d390abe0f18093033626a405882bd075a575c1c282af0a3b29ec21a840115a90a0612e82611616024c0d2819b20ea26a40eb83f503da0084004863b028e012c0a49625119e26d423a851d01620af474b95d70b5a275c19b8331050227622d6d201227a490c978923c8503183414182812d66492228ecd691aae56a427289b6875b3a5c157cb2f1a0a56f20efd2ab2f7a1b5c3028e830ce634da0ebc3590ea207940ef83ad26960324157826103ae14742d688df135a1c8425286d309ae547a4d6c74b06aa0d64b068721057a245444989a90cfa3d2a390cec7079a3aca2d6c1d7026e4d2c13082af03be1d2cb06851d03ae03241aa87430a9a5a7c9d788931e8a0f34799451d8a3a0aba0ebc1d7055e1d0c0d78590855f098415783ad03be07943a883590b5a2ed426b8bb70da7574c11d95ce8b5b077c76685ad2696562a2d6c083269604a412e85ad1d3a3a9c73a800f1d8d16b60ef8ecc855f020c9a5812901920eb40ef874b0e860d6412e82610e421b4c2d689b7057a26a429e8fc51dce0abc79e45ad8e861d2c390835506b23b3474e8ebf1cea3a9c24b86ff0606003c63b89e118f216b45c046d384c20974041934b02520eb40ef8357017a26b45b78b7305ce1b4c5304b738e861d2c390835516e63b3474e8e751d4e0abc37f95f496e703240428b731dd63b4473c8bc5047235ca5b9c0c90e961d0c3908c2116e61bfc3808fd49843021473f8f431dee2f1411c8d7c96e70d645b98e99055e30825b9c08506aa0d645b94b6f935a0974041934b02520eb40ef80850e960d543a18359047609843908b6f1d463c9477b8e7b1da21bfc5b9c26706062e025b7c25d010a0d541ab8b6f1d9a3a7473a8ea705860c0c37f8c2e96df0974042835716e60b0c5b782671d3239fc37f8d8696e70d6401d8ed50dfe0ad46104b6f86ae0d645b9853d16dd26b612e8083269604a406483ad03be02141aa83591d1e3b9c75f8267135a08ec1308f151e7a0a9c6cbc30316a926b60428ebf04ba3a3c13380bd06ae3ef4a6d8d9701c208e47d28f150da6555228ec7432ad90eb63aa87430759077e3aa874303be0eb65eb864883bf0974130874b0e86075c0ef83ad14fe0254aeb84b10b22541c28e956728610eb61d6823b06ae55fc5e98ea2875b0eb411c825d04c20d5c99789ad06ae4cbc042835506b23a5475d8ed11e363c7c73d8e871d453aee3a183570ea2581a74ac35706b23bdc4678ea6935b077c1ab809517a64a9c77b43ad84ba098404282130e961d0c0eb81df075a02f404a95d72bde0e142c895070a3a559c4699260875b0214109824104ba0d5c997820d075a3b0c74e8e751d8e17042d885f72bae0bfc75d86b706e6197ca8a43ad810a0d541ab835912ea26a44d682671d2a39e47498637051e316413e83ac935b0d5c1ac8975010a26b41478d731dda3bac2d886370e4d26b61aa835916fe26b45ba4e9ba2e2061274bd0732496491437d92488f071e0c720426f849609bcadf42f1981e2f841788c008eb30d540e881dd02e21d62740c3ef25c52e9e1048ba72899284e509945313cd12b6a4884ad1ac6571a6f6c17120460c7264ad609227931a68a181e51de91d3e31482a30e9e3604a54456d8ada43f2456c629115a3604709474f8e9e31a216cc62905b2325463542d98c520b646f680209ce336049f343db87b641ea72accbb0972335a704c14d00ed351622b854d2b653496a7088a8983f1dbca4b4bdf8a42077413c9491251512d69a584b497af4d2c3734bd197be134a5d2d46f05bd2e3e24e8ba494ff04dc04a826294bb0d6c1598a6492d71b5c6a248cb81c2561201dc03b04c2232a01dd21112d6482c01d906104ba48e48cb916b06b629fc91b823d046644ec1338bd116ae0acc52e90cd2442510491982730e022e3a52ec03b20c229fc91b919704ba45ac119913b04ce08f4908896b24160d6c91c8bd114ba2d5a5e8d00512d6482c8cb835b13e243341598e7094ff2f4453f922097a325ac905803b20c2465c91c86370bb648441ad825d17a252f4a018e55063e1b046078bb3197d2f464b5920b2422465c1ad923917fa0acc8669441246609cc3808cbc94ff00ec830896b2416176c908825d14fe56dca5e940329020c7c44980931322298253fd197247218dc4b5920b06b62ff452ec2b314ba433201dc03b247109ee9a5827a94bb3bcc01d83d907c6) (q (ReplayFast.packedGroup 6 0x2b468e45b3ae7a206467641c183f60cd43d981c08b5b16b43b28767190916b6677876d1911161623a93608af3018c120445ba79a59843024449a69643fc890858508b644848628579223e18dc9a590ff1c7611241ec83cd07c64444885911b0b5a130c11790ae8af34d2c87f91210af216161f390428af308f47f48579269643fc89085b91c760f641e683e32222442c88d85ad06fe20943cb8233047616122d6c475197611c6726850b0b52181c2388e5d0ca1161685785df21c115e69a590ff004e116a28ec0eb13fd12d607080488953337c3068ce289372874b3f445b88b63fa2241c6c102ba4fa2224d11f06ee438436b86c102ba2b5a1bbd12106ee4d2c890844922160f3487f4449a69644845eb864b04ba42cc2fb820f210619243bc8075223e16c422d8fe90c5e43fc1b6802707c6446c24191011aee11fc2df887b11060fbc437877f10460ef4af2837f0a16112488b448387fa10e223fc5b51d124d7c6bb445ba18a08c48579121047a447c2e085b10c6e178443d87d7268e002c859825d06ef410c1f3934b21fd0dbe373864a86bb2a4c52a827d13050d163bc8376860f0c1c2a4853d16450c1ea0e8cf0855f2a34614404980c657dc01e803f1c35011610980852bd201140248e1a855701d40bd428183ba07540db427b969a4612108c2112c7508768388a2b0f1d08361f191de82a7462c8de82ab2331013e82d87450e9a18144e5401184f6097413081d70106054c11d8011009e0a0483a813729f604ccaea81a507021b4c1fa8099041a317c63181c325a611e48f6420d841a070c4fb8cd5180a31fc21683292b9108368db9193060645920e1c48b2389013e0088153045e0974130959f251a2f0c13a961303aa078c33288c712f61a64ab1916901f500460a9822f04f6097413080110502567ca21928d05322f0c13a96130b5a0774258932f0d164e4c71582ae8023054c11c822f0476070c0088fff23f644d423a804f288212cc25491f723fe47c437f86b90b6619545d8962f0cfd013e2e0936f239622bc017c81b213e2072008c1c302a608bc11d825d04c2075c0089133005e0b041a281af012631048fa91d5105a013c1f191c8809f12a426091ee805f054c12e81c304c200ba008c1c302a609741308011005f0bfcb8d8ded29f222fa008c239045e08ec12e826103ae0b0417e8345035e069404994d51d5231046ef80b3005e013c10685c1043a0d749a78ffd1ff20f8c0088306809f289423a913106de013c805912322ae49da1b7c5a921320f041e8912c86bb075c130825d068a024c62082c10b6211d411d820d0b8239043e9934f104622bc183804f0ca619c46d3801110e217dc8b04345a4f2455cab3430788ea097413081d7035e066c0498a252016120c39e874d22ae2b547a684a9224900461b7838904ba16c411d82612c3a024c02786530b5219c484c866710e20f041a2801108b5013e16a82d72cde013c77295688387054c11c822f047609741308083237646e48948ff50b62070cb0e83070582408a183d1b90b8211d472087d30f06208c45793c3096656b20e1c153047209847fa823b045e462c0e182ff04c246e4894847501060b0472087d3104622bc9a593c2838708ec13091b9045e44a42e091bb04ba457435b81c3237a195cb8d847503ae06bc0498c41236e46bca43836f0b0a225a0e1d5ef09660c1a0a9d71b06ba12d404981530d4215e413d825d04c2020c058847f2ce218ec0e18b5517da26fc24d8bee838714740e1463b98022d5c5fe89c114ca07e4492451d865a29dc17d82ef181e2f845128d0488ff12d40a9825d04c218ea1aec26102a602c425a857904ba11fc1ae8b0b117d11fe05895d7070a06bca7d851d19320a9c63a9193231a11fc8c8463b96160d7464c44b582a60e140d7857904c246ec183d1b707c646b20a9c6a10af209ec130808302a646648dd91bd060e462c155971b035e09cc8db8dfb139a30ac6008b67085a1dac9fb430784ba0984a7d8307020654dc1518919080f024c9d8415382a653ec0a9826106ba5394b0e435d82060d74a9b82a31126024c48c435d84ba0984183d61d0336024c8118acb298247f20a9c25d04c2054c148cb0b26ed054e130825d0af2101c18886a104f6075c04184b508ea1c8444981af033606940498acb29aa455431d82410522176c0a987010dfe47fa0a9cbef139a30ac6008b6714ee0d743f0842d02a60c0c1838e9f1fe11c86188915729ca09cc46e8bb52b62577445244b584c215e418884b517d22fd4196832b18362bcc0d78272896b15e425a8893035e0e044d944b584c21f341394407a2b646a48d591890dfa003c23a86d3080e09cca208bb509691b4e3ac831c8d43098412e86a10b5a5c6a350c25d288615e413094fb026e57549a880b5035e066c058838115aa22fca76457984ba09ec1409511288609842bc971b035e066c0498ded01624d4c2d695d50702147456a844706b630e454645ad834a06bc56594d52a95147604981a5033606bc0eb95d50a3a22322bcc27b050215e4b8d95d704ba510c0d7819b01260e1456a8a7b04ba54445e945798df2097413d82812a22510c13089f1046608842bc9567035e066c04990231bda2b2c74b95d5185a0d6c56a93cf17e62ea45f18bf90a860ea43504579aa22510cb8d81af1d2e312c21e9476896b) (ReplayFast.packedGroup 6 0x20443d882fb03f651343a185492f2a02540f28f3902da044c69983172fa50e0e08882972ade203c44c881111420cdc33c82fb2a625b4cbf484ed09ce1cbc37097910d8618dc2548ce71a8a318a1bbd56f101e226440888a1066e19e417d85232a6213bcb6997e909da1cbcaec97910d86153431b8ce6864b033c088812b2f020a5c1a2979507060ddcb1a832509da57642ac97908707148c0678111068a5e5429f8b4f2bb10dde09580cf02220a5c5a797712cf613bcbbf4345a8aa0dda095c0cf02220a5c095876f068a576447994552f225e5408e8383070258d409b833505ea513438d854f0e1e438c86790ef1c2a3a941e68e5719c2439a1c1c0cf022204ac1a295d928aa5e5447997910a8a08243b782972c6a04dc1f583f919ce05a448783830f6a1ca442a8507082b11141c08cba87f31bac65a43eb8ed609fc1c181691a162e5a1c1c1fb066a0bd4bda87a0868b04ac06781110afe0ddcbca853f06890dde1028095016208e47d34345819e044414b9635064b1db42bf81fb02220cd417a811b124216ccb5780831022205420d87b10f7a03ac2ee80512a910c5e02881ed0272057a0f2c16f2a6904ae067811102565dc4a908761052e14f4b1a938d05ea55bc20d8429159e204440a8b250f621ef44909755204104ae06781112a4204ac19b963482571ddc0958675019e08242c885230222548414b963505ea55bc408880f0fee226415f870b023e046c306867727022c92095c1e5019e0444095823d0ff60824a908297017a08cc9a5963505ea0c5c07580e72c0202a42ca841b02223b8483483bd0a1615343f786771e110c5e1309249249648ec8038c950c1e549212fcddd0041079611d812b8eee033c10481112a420a5c09582e705fa58d419b956f10221ff4192974309ba08e43a881e90eaa0d540f280851eba5f4c12f831704ce097473f4325819e0444b1a9521052e55bc4078899066e1ddc10487610cea1b1c2c8969f0a461c2c38397e90c1a1b846738c630a9a4dfc2fc8d550c590a5e528827f155504ae3bb812b0d4e1b62095c0cf02225484b1a833725fe0824095824100c2392414b8d4f2f5e033c08880612c6a4bfc3bb820917a60c9412d834504fe49a45b68a51172a03749a581fb028241a45bb96612bc232c445692dc868b4bfc0308777041204445558cdf187e07ec0a08c63281a5984af08bdd25ba03744564325866e044492492470c6e2aac66f8c3f03f60504631966117ba0b7214bc0bd04c20974070829717a624d2095c0cf02224bfca9080bd28da08c49a58325012a09840959527044a2ef45e9860d0c1e48ec9239007247a540cb5343258412039c055812a852f2f6406c87f882571ddc36c8d4f1fa1033e4d8812b052e409c067869a852f04ac14b87212ab90a5e4d8814f97ae0d12095c9b10256053c8138c8a82572e0c4f1870113624ca41928dbf190a1de40958c8b28aa0d145fd8b0d0bd63aac63e83770aea0e0c0d186db052e148cabc85450e461d6463f8327189e2014aa7813d0ab90a5ea2a8b0d052e19fc3da8c83106e342ca6581d1074e49d21bbc16102ce313c1a182dc864b26c499489e308361f0c645812b085632120a7c0cf025632144d88775251217bc368838309d60fe463f412b819e2e0c4f187010df226c40a78c830dbe14c41bb8d0d070630c45e9813b064a187c218812a864b07e4641835318fa0c94210933f075256ac41d883918fe1ec441a8857023e057c28180c508f20faa1bbc9b1019e053c64187010ef22ffc1c189a5161a4e04ba240cf8e0226c4390955d0ef20ddc24f841504fa033c5c98b970a861b7ca988382882b0ddc4fb841517fe13b41c1441593621c84aae837713ee1c043bc849f066e34341c18bd32ade047c4c0437793621c84aae87790e020cdc3b09381093e0ddc13e81ff019e2b7c5cb80890829127e4d886750cf22ffc94485ef0da10dde390955d13621de43598a01251217bc24f414f8e0226c43bc89e31706027c0a792890bde1bfc1bb849f8da20fe63458b6886ef2c342a489e301121be462b86db032e1ef445a87b5106e1ee442585ef0ef231fc09b867d06ee1c2c6aa83812b8a34e45fd8613083631f41fc83a7079a3b2c24f90e31d6211141a48dad09591bfe4d887791189053e4d88bff0ef20e0c273855d09da201463f40cf84fa2d6413e89b10ef2033c5ce92890dfd033e0ff827d069a26c43bc86b70ece0bdc9948731173e1f0ca2a89050eb22fec20d8adf064e2ddc5c880892e62059c2ba80a1019e20343c4977b029e0e0a398c9b10d6e07fc13e87790cf2231456f85490e611d661a189048e630ce43b382f72b9a1d6c408872f11421cc41a246b38e0219e419b82f70e425574359855d09ce0e0a359c6f913621de49c08805133227ec35981f50dbe1d6a390c72117fe13bc1c147318bb61b0a37fc6ff07051c864d88d390afe1a8635095c48e3b0ba44e8470191ae270a37fc9b12b8a07fc17a827d1362409c5cf95cd102a20fc2f786130e8e187430d861f1722028437f955d2452108456f83f9074e0ea45e58b968dff13ac368846317251b4e3b88abe8d43187c21c467f814205a41d482970f6a20dc42a83f90e62228a338d4bd0ee21c743468b688ca70444ab0441d883a10a4979463b83e207cc0fa897c85434c742d78227054118be056925e8bc3)))) (q (q (ReplayFast.packedGroup 6 0xff4971420f8606083a10dc1a900ea142c72684710c0e16a422c4217a75e01d43fd8096841f0cfc158411783ea2d4a007c00f022e4aea08ac50b0f7e0c1207bc61704d9032e3228e430c8d030e0d7938516c101b60618a52809301b402483d1079a4d2c968406d80920f541e383cd2696422c961806d07f243ea036c049079a0f5484582612506045412e917900da495c15980cb01ee1be4107921d06a24b2c33284a30d2d083e33383f3279a116cb308e8327f6472472d9513135103de92b825d22f247241ad80f706020c0c90e84cb1d6202c460040f790e6202419e40cb80920f341ea908b04c24a0c036925705664b6492b86d72bb9030e180938a80db01b411c901c80db0b9c12e917900da083c7b58f6706e200940ac822f229e00d48e484ff04ce1f743ec87950f0e4d3c02a80f501ee03e410d82170186032c0e785c32aad0a4e9a48216822f0ae407c8657052504561e683d521160f1c961826106e202f407080db203a4724012825d012a45e4107806d06ba08bc8a7934d006a13fc13387dd0f2a1e1c02a8115022e2b621aed1c92506495c0ab8a5c848b56e474640498092426c9a58b8c80bb162438a856a80931184970934b25720f8c974805d06ba4ae41fc9107005a16e4249837f103620943eb87af09324b94024825d04c2025c8c0929523ba01942fb8245048e099c19791531a8608bc9314499a57216e4883802d09260dfc40d87d704ba098404b9181252a01942fb824706020c0c24c435d80ba4d2c95c846125c20f8c97483f9220e16e47ca818103664a541ae92ef0572127a1aec25d00924b94251835c80933e5402484a982b221da1aec493252a1994336835d204a05643058a9306522a221aec2390462498c8ee8bc302b60d7224fc60b00930124812405d88c24b84070902526964ae41f192e907f2441c05e85b91ec20564412879700b912669c5922488c34d2c9e4441583ae4c22108c37304210fe60eb8b2687d7009c2ef438386aa3e720f4c1e92bf504b63a5812c86ef075c3a043258ee60fe20bcc17929750c5e03e851685370df46b8429787e649da138c32724f507f619d892683e31d3479a41d986aa4f020e3d2910f9d0646b118270825b19bc59c40ed83ae4e22051c2b70145015e24985b9177e015a067c88f0721021e21684211991007e09580cf0222321c045812d18fa2fc40768c830412021c5c18b6310724e8c0c881c7161a07941a281bb1916156c00f867d18fd071e0678111025603b45c18c871906022c0968c7d16c620e442b88410752107c05385710c2e0d4c54781f102d214cc27e87c50a0a04f4618844526c632020c8cc83151e020c04a8b0d0db655e40f88169032104b610487fb015e10ccbd7823d00c208e41188bd929462f4c93440ed819e04440958c87010e022c0768c8b0eba2fc4547934b0c1a04b404a825d161a1b6cafc81f10a9224bc627412daf5e3f24131884720da41e2076c2091a15022e04380cf02562a3c08897710116322c07686eb09d631fc2a9885f2f41046636d8bf081db04ac06781110116322c1a28b0d190605a4bb8852b190e1da40768bf117ca1b6cbc2892a81db033c088812b0116322c1a28bf10db62c3464181692ee214ac54781fd190e1da40438b832f0a235499a8861010620dcb94934b18fa02bc07681d12b4a4fb4788961d179903b637683551f4e03b45ee8e770536509c9f6824f0931022e06780870256022c6278119040a025484093e5038e59ac7ad812d0e06093c13141c78d6253ec4d5415f8a821da40b486df03b218e4508411982562fc40678a8f02225dc458684ef1912150436d86f918ae07f464387691706185cbc2860d210e2444489892b1792219433a81188117033c09581112ee25e1437c8301117e04ac5f880cf151e07f40438111190e5a0c2758b0d18fe02543588e271905021e09580cf0222021c1a38c8b0682313c3708c870eba2fc404a81e5064e2e0c30b860d0116057cbd78c7d0aea107c0e385310a86320c63f95ab19123dcc1768705186222aca8788750d3a32020e3c6e10e125bc445a8c83107e532c1d388fd0a3d057e06781110256321c0438347191618341a08c4f0dc20c9c54797712f0a3c02045c0cf022204ac6438087068e322c3068341189e1b843ae8095064e2a3c5c185230e1222d4434883f01165e8cbb8408b8222321cbd7855118fa2d8c6414087864e033c0958a8f0222321c58681f1010e322c1a18bf1189e059c0af95470f6a4e8c42a886311aa5dc4045871b0ab2153c63f813719061054372415f82562c340678111010e322c0af853f2ee105b6347957682bf148c045cb4f019d021e0958b0d0a92033c088812b190e1d7437c8a8f161a07c41938b830c2e18345f883490db6021c7c196d90e16320c63f86751ee6022cbb89785210e244c4958bc910ca04660e385db0f62020c36b82e72e4634fa045c2090a9a558a043c12b17e2033c54781f10222321c5c18617125a02f445888b511661ec443487bd107e224446a80872a8e04640cb9771038e05a4041808b2f5e320c63e86f7083e444c31f84610bb6057c17381a317a659843bb877c8257033c0889635019e044414b812b2f0205b4277977082db033c08883252a4204acbc09797070605b42a1979082db033c088812b2f2e5e0419295210706082414b83772ade) (q (ReplayFast.packedGroup 6 0x97412d908524fa0d6c1e3901901d603141449217054e2702144c6672cde0cfc997404da4a245dc148836f24fa098484292c5052640649da80c5222a0a248a6826504664b0c9ea92af009a175cafe845b15060f7a22dd36907450a4e11e8231258608648a64291a2ee4944148927d04c24214962911d046608f48a69019006a099c14982c105864cbc90b4291a2ee4944193835b08b6485c18182a705222f8a22dc667265e040c541893908b6377435594d30d25116e5418103265e199cb378d811ce253041f982a111a258721b7c3270516494422d835b0cce59bc997810315064b0419f9177127257e47c592bf06de02145c58caf04ce453427c82db044e089495985af26363aba19fcde7044a0cfa145c23b047208bc9619019229a170496285b11f324114393888522ee09943f5825d025655f4145445ba42e49441ad82a706de2ff21e3d1c3047a08e4a73911d24a20d6c1e38d09242d0f1e11882390cce59bc19f932e86db040c5b0435d86ba0db47f38231216e43bc1e390ed0c6e42b42dc845b2162341c43d800b8fae4d1c005445ba1de0f9c12e903688b316bc12c86f12b010db687785b9216e0f1c87683e70c6e40dc12e90b106da411411790ac86db0f1c0288241010a0db485b83c721de43b41f3903707c643ac1e690e707b243a48418075219e025c0d081a90c6e011422c845b044e289472384011659116e85b90ef078e43b41b683e321d60f9c81b8045079a439c31b95fd045a43942d18e8108fd116610f8e4f18950f1e85b90ef079a0f9c873903700ea08cc1b8d675003d0db685b90ef2696438c1b6825d2696438c87783d921d2036c1e690e7210609dc00f436d87ce40da1aed34b21c50d669f0801e86af1efc1ff854f08710d56472945682eb02b412482770e8e05d21a8c24928fd0d2e0c082f50236171432041958a6a1b7c0b481f5102a203c3de880b11320654a3483d5132d0cfe128824f23f90cf61c0906886230d0cb0842c7942e183450a40b5849202d20bac24904aa0c8c0ba802104f70884aa542698d9e5c4a0f0c1e104d2054c69981e303ba328405780db03aa044413d8695281a2d4213dcd3303c6077465080af01b607540888b512dea3e8434941e184d2054c69981e303ba328404a80ad04ba098406c80af01b602a49a58085045e08ec0f0937904f5078634986952b4a11d45f281e084f7007c6b8415384c2013e699810303ba02b412e831d058e054c18880d9015e036c0548111012a04dc02796f52896164c39e8893132229840efc01f2331013e23a810304ba0c74082842329be09ec257842308ea013c9d785531126403c906927d253e490432b86bd1781013e0ef804f176d09ee139851b04f50c466998105020602bc06d80a903aa07740888261012a097409b84b10b1e2b5428d8af508463bea163c1531a66041408180d9015e036c05481d503ba044405e823b04ba09a411782612bde02542c78ad50a360e1457a842325be4982134c08501b2035a0a9c08501b2054c06b8153047602b412e8d33020602ac06c80db03aa02f411782612bde02546bd858f026e0e1423a808b160255920a9c153015a007a0a9cd330206054c12e8d33020a02bc06d80a903ba098453f84b309622b546b8415384c20c440a941d7810a1374120412989820cf2064c63b162e3532042d34b078e021475183510bb63aea042c3c706a203240428357025202f411c82ff1ada1adc19f412986e20b9c1e38d53010a0d442e080c90b6a176c1b683550eaa1d0c1a583590106075c12e81291c0a39d474e823904c203e46b68ec70c923a9c01a85f706060ab41638be30fe22d544df8bed0cba09a40ff86330e722b721a8c0c908b23f2c22c8ec306a202141aa83590106075c12e81291c623a4c775826706b911661a8808506aa0d5c1e383710106075c12e81291c0a39d474e823b055a0c0c5e78ea286e30f1c1b8435186a23a9c1e3c359003d0d761568d9686a303241a883c704c20d74373823b06ae0d644678dc507ce3c7a1e3c3c70192020ca4e43c784c236ea1b8d49d01910a4e1498f7c86bb08f47ae435181920d440418fca86a309846f4433f806a009c2da85c10bc50cf6b0795e285631aec71f40a382ae028a0f0c1e12365084634a903f1d49031e82c80c723d1023601a86bf0d720cfa034c2b122f60d4411c901f04220094089823b25ae08bc8a8803523960cf4942825d211a15b402c878d0f221dfc3cd808d00d24aec42383ef1d124ac41ae864b223a14721aec08d00d2399495d42b18472407c108823b25ae08bc8a880350562472a1a8c21104764b5c11791510472407c01a91cb018a423412e917b05633d1c3e987950d7d084611c901f239643f410880bd018a00448464211a1fa0d44aeb92cd0472407c11d92d7045e45442e0803523960cf4108908d04ba00448bd95890256282a108d01f25ae170401a91cb01065afc131878d04224d1c99782c12a99084690f92d7203e00d4b5f878d268e3e1c13287910fd21dfc01192bd04224ac403492bb1eda0ff409582b086a343f411c901f045e45448e580c904764b5c96d84dd0022423406280350d725afc19fc82717610cf612d833d0472407a19ec33d045e454219ec261211a08ec8e592d7006a008c8bd80c50a023d1a182c0c5019a428a107c6fd041d0ac688e828a84db) (ReplayFast.packedGroup 6 0x1c0a1dad70d1086225c1b9ce8b04c223fa0a9c029129206ac0d7801102a6037c22841ab928e254c9a583e312b500a601481ab128d0c5e082963c83570f9c9a5895a80531fac1f3934b0b3e123413687eb0b6e15c42b78f5700523d7c1b986552e1a21143c29355062e10e41fe8f510fe2394c0d58f1112ce3a142fb85a10b7e08cc7b541ab8b3e3d5c18b826d0fd600a421c83fd07fe100424683e91ec615cc2b78513076a06ac2a984d11a3106ae1f48f630ae615bc0d5855509a234d459f860d011234c40888a1a89a35b5450e81ec83573d7cb86884526aa3d443f88e530f0a19541b985b70ae615bc2b589571a32349c6fa86fd0c123cac2d0825b035616f413b85c2862f1fac246802907d23d8c2cf8f5709a20c9418b44d1891a15c466887eb0052167c7ab860707d23d8c2c584b90ab61b9409743178aea15cc2a6855109a210c42198317058e022459944d19a022cac306808919fe044450243178a2216241ff83fd1a2231a2014c7eb00520fa47b140678aea15bc681845719f900a62cf8f570ae215bc2858ce50b3e3d5c4448e8500ce1fac2fb850b0f7e181c246826d0b6e16242c585cd07164fe470c8029062e0ff47a887ed1ed61ab41198edb0ffe394a18bc3170d6213440f6459f87aa1faa246c26d08ea12342cf849107023d8a2cfc4750fd609b42cf8491101251041ea8f572e3e16a4af68f30901311d424884950fe70e0470c459f8b3e12443e547f18aea15cc4ea47ef87aa0f9c7ab448d891a09b23f6c5730ade1ae46dc8e508fd71fac9a58f708fd709b401584910fba0f3c7e68f9b0fda3e143f597171f651fb613687dd1f9a12442b9856f1e82206c410877f10a2121c2788da10d7a08fe11f8f208fd715d42b885cb07fa0e74662845719811f86248826c8fbb12443e147d99d0a0ec47ab47cf8d060e3a3e1c5730ade1f0a2ddc5bb1e824e7c40e859d26b11f36b8b893e8f9711ec7af47c99e821f169b88e508f8736bc7a0426d84da3f5a254c4391092162431c426d8f8637dc25483cd04da3e7a3e1c3e709534d2c7bb44878aea15ccb68426d86fa01d449e83e31f8e09b46d280e10022025c224821b1f72121cb6e878510424efc11e8fd284db24f41f18fc70b7201d42548097017a038c3dc8f8907fa09b4a0b85a30c76004c50e83a48f73009c2ba8573006e0e3c417879700b112a61be893d030206bc224821b09523ee2096c745025a0b823dac7f91bbe2f623d9cc7517ea2fa41968c1a8f6325a4b9a87ec82cb07fc0b247ad8ef219223d4c265036905160a28bd88f430e9ca32440b9576102c59b42ef85de29f41748a6a83cb18a401041b597261e8419381b502ea2f920dac0ad040a02540f281b48f432e4c3d487a104620bca177c2f505de2f523d0c7a904621ea4119813717261ea43d08111045e1b5c26587ad04ba0984947867717791eb60568d1d0cce198cb0095351942283caa082628f531e845c987a9015a4d34a95825d1d791ea6909823d047259823d0cb9315c207bc05687a105fe0e0468e85a90f5208c49a688e704b648fa3d4c3810ff64fc413092e3247d1e86137821f242612643a684dd2abe402a3cdcc191a5634a2186c23d01ad04569c3830d02ce2cd2042c0850229030e04280c288e3021423844b5810a12d2108c0850421086e042821a8e9f02143a74799810a2e9a3c8c0852d751e3e042888c8f1b021470442d9810a0b621d6c08507591e1e0428baa8f07021468d4077810a01da3b3c0851b95137604284dc8ecb02145e840d7810a035a0d6c08503591d6e04289ec8eaf02144144755810a4dca3a9c0851fdd1d4604292ec8e970214a6e4743810a2c423a0c0851df106d604281b48e7302146204731810a41f20cfc085033d1cbe04287ac8e4302146da446b810a11aa384c08520cd1c1e04294068e0b021470d4701810a422237fc08518d505fe042817e8c03021430046e7810a531a372c085276518a604286288da30214a1646cf810a3b5a361c0851d5d1ace04293428d630214a6c469d810a514234dc08526f119be042945e82470214091465d810a509a32bc0851de9194e0428e128ca302147694645810a3cea31fc0851e9907c604281f08c7702147934639810a3ad2319c0851d49183e0428c90871702141c54013810a004a2f7c08512f117ae04289608bc702143f945dd810a1f2a2e6c0850f91171604287a88b8702143cc45b3810a1d5a2c7c0850ea5001e04280068afb0214328457b810a22ea2bbc0850b9915b60428ba28a8302142bb4453810a114a228c08508a10fd604283f4875f02141d741ed810a07b2297d55308ae32da1f8c3f1274e14bc69085411a3d11a600d94f50d2a11a41e1455d82165052295c1ff05061854050889512d114768dd904d07ce46b228bccf928ad02ee042962501762232283c65316a1015e0ac80568a0b0d1ca724503868202d217dc2fb2c8d14065eb943289ff08bc1a844f9868605d2265c6890bc113066c8961a84df544410f826f242512b6103855b280a5354010449f941e098a24cc01b2b3911fe6a08f3683d715040f5446188c6508222dc61f2b890f7e14a8990878f0214a3040cb810a17ac3b8857d01950dbe04287530af60902149c0af2fa50a4613196170f010a2e248849308910a261278020809b470c026823b223a0a2a026d251009a))) (q (ReplayFast.packedGroup 6 0x3d7c28583f888ab15c42a8855b154e334408f8c0887f31fbc7b843d1a6960f421bac765094e1a020e2c48f00d9067ead9936319b501ce4ad819f00e6254a0cfc15307d2251a011c00f06ea054c0118113001e15c42b9856f07f212c40e283fd080a072c6728cdd07320e5c0bd8105099e067c09a41cb8962162c3c741c5801e19d439985750ae2072c0e2872d0ade33146638cc10aa2153c58d8ccd2dca0ce463e43f9801e0e141e8c153076b3d8c1f48f708047003c01183b1870a3d421bac38512b5008e0118374872b1fc42438e53046e3612011c1ab004608f46c240238356008c01b8487105e1e5cb188eac86eb06ac107cf6b0b7e39443bf887b11023dc20d5c385001d069e72884871b39054e00781531b56069c1c28dce834f083c0d583751baa054c6d58949001e15d42b8856f096204dc09981a707ea101467e855119f506ae0a98dab0356003a1bac1531b56003c1ba81ab891611e46f28de10cca5c7c0d58dda86eb0dd43bf881b10561e140a98dab001e15c42b995d71bc211342278599000a0dfa1bac7f1090e39446d88d5b046e37aa1b9c5970a2a2132186c65f01fa11520a9d34b1b9e083c9a58dcf005a054c23a800f09463784b6e8785104237c42dc837e84db16d41bf415382a637944a48575091e0e046e7826d1bd6086c6ea8cc107960ff46ed426d847a054c6f2848f1b16356a0a9c00f02a639146e74153892601cc6e781531be1086e3e293be82a70f346ed89490aea15c42b78cc119a2334c28585130b16538c623867680e73914007d34b001d01b62b9856f02b236a42434029976a3dfa007c26d001e00a4ba987e1005301b4007802904360044007802900e609b41da8e2d07c638da014c06d001e00a413685710ade373c7b88f630df60f447ab807502a6216c18641538052373c1368f71001e3d8c1e88f5700ea1bec03685710ade054c186c54b0302025a0a9c0291b9e01b442e889b002209b43bf81531ee2003c7b183d11eae1bec03985750ae215bc70c830d1ea20ff425e8cfd19f60c94680430d8aea15cc01b8e89072a3dac2ce90a1056e08ec77e407380da003c0a9802904da15c42b780731b9e3dc47b18d850df60c341e88f5700ea4edc46e8f510302152c42d877f0fe208c4729430d80e6003c1b9407384da1244039806d001e0c346cc8375002238b21bac00f1f82054c136802d079a3e4403a93b71efe1f247df82371cc21fc43bf881b171d0c3618683e31b420dd411e8fcc86eb09b401687dc861b01b403983e3002238da15cc0111c6501ce007821a80db003c0368073061a0dd415c815286eb00a41f18df0861b054c0148de501c23662036c06d001e054c0148051061a373c70c80e301b65f4c2284373aea609b2186c37304da1244013826d093a1f0c0ae83e31e2e0c347df4373804e09b47e08497093a1f0c0ae8fcd04763c8215cc0e10365086e014820f9be20f8c6f2406d8226003c0a985750ade366c25e806d19a506ce6cc83e31b4101ce0a980291b9e03846c2406d88663302007c15304da15c42b9856f06e611ec107821b1c32125400780e11b0a05640368abb159a115c562406d8aea15c42198ab50a9a2ac2007c26d08f6086c70c8495041e06cc7b8837304ba098404b8e851e56019403a8073001e20cc76d87df00d901ce03a80730fb1086e1078bb506e5083e1b9847b041e38641fc8152841f09b423d87cb1ebe5c3442188971ee23a2c795826106e506ce23d826d1ee216dc1b98571035e06cc70c8f2b092a1bf415c820f1ebe0dd4244420f88f609b41b981b31e5606bc70c8f710572060412e8e85041e3b6c0498095034206a40a9821b021e3d5c01083b1008a004c4188e531ea24d543f844a1822206d41328d22891b38dc1e68e2088f711ec1b98153091a0fe4250826d0b3e13446c683b51c41167e013802d1abd134613684910ae615bc7a0882110a213c435e84d1076a035c708448d88f60dcc250848d1b1a237c268c4d11abd14461fe88fb282e10e42c5801289a309b4248802d0f8636740a985730ade2e3cb8b881b1042364c3bf88510a1613c49d786bd07fa35e46c487f1046a3592246c15304da009c84e83b510365c5c3bf8487091a1344710891b1c51134646f9788894309b42508027076a0f34b8b973e89430f346d0449d892215cc2b7964d213912367bd88df1c3912162ba85730ade13cc42688510efe20843e7447b82a612d41b9c02904da373c1b98dab005a12743e18deb076a08f46ad43b5893a15cc2b7909d02b259321b9c02904da0dcc6f084852e1a1e1441083b5213a356a1dac02904da08f4ba88dea86e700a42528317076a0dcc6ed43b58052372425281530ae215bc28588891eea5c7c3df8db70cda37042e683030b1231c21b9c02903570f346f8415384da054c24a8361005225240a981ab04da11ec5da893e82a706ac0148949128e09b40a9895b076a24fcb868843112e0e04257837306c10ed60d581530942256a0a9c1ab005225244a3826d02a6256401387cd12b20ed42b8856f079a09744a280750a16393404b82170bf60444a2b8bbb1a7a257413f8cac876b16dc0c081af03660d8447f82b90c15054e0148949035609b44a3815306c20ed449f848d030206a40d081b30aee23fc37e886b12a2043c78683cd128912361e6894500ea237406c80df0afa) (q (ReplayFast.packedGroup 6 0x2b8202cc037000a38741b080090aea15c40a98cc508ae330424b858b0b12183a01bc0051c3a0d842ba857301e6330a011c023006e01b402c80051c3a0d8400785750ae215bc6638ce507fa100c71080c30c650166011803700da003c36680051c3a0d840048445002615d42b88573033e336c66188c507fa3ac47108d63079601620cfc023006e01b400786cd000a38741b080090aea15c40a98cc508ae330424b858b0c1d054e0028e1d06c203ce1fe848c8187002428683cb1c5901b67198d5f0ae615bc708815d0d822a9455492ff155900de0118d5f000a38741b0800f0aea15c42b785cb047638440ae8aa715522a847718403086215040204023800a561470e4009800a002470e80232b0a0024714859f1abe01b4719803702ba08ec708406d8012357c2cf8e2908f200dc036815d1c2101b600785710ae622bc40d93471086113c18680f31c164cb416082d30395008e0048e2908f2001470e8361002615cc2b7811101c2167c6af8e07006e008c0ae84f11c221adc0208e33098608bc6fe40418b9617c201bc5730ade11e427980238ae215cc426885110862084226859906fd002600982610022097404a80ed26ee2f9447f40058ae6001400480370046069c3bf881b0082364c7d885e7115d01060048023034e1dfc40d80370026003c020895512b201b44578361091604145b08952808301b4061819f02a6010401b406d804600dc004849300da086c6ce4153804600dc2cf8009034e1dfc40d81530b6a125c1bf4153804600240a9419f804600dc2cf8009034e1dfc40d800f08ea128c1bf85b502a738cc6ce81c51f7d030eaeb800e8047002400980230186255407082b88047030c002800f004624fcaeb83608047004c07080371ca21dfc43d85bf018608e401193f31c21030e01b80090aea15cc2b78493043608e478e815b09e60dcc242403780124d2c10740098012251c004803726963dc400980bd01c21ee46d0403780124d2c7b885730ade00dc6d082371cda1fc44158851004638dc24984f302b608fa01bd34b00123dc40118e37092601b2011c0110025002611e934b000a003c011800908ea00dc7af8d85095601b470c40378b720f8c23a8005001e00dc2cf837f10361dfc2438d930946366202cc037001e38a42518e2c806f003c25884ab1f5d008e9a58005001e256c49f89590b720f343328487128a1dfc40d8f6107c60d84b8f895280130014009800f00460f341f185b9006e121c3bf881b00123ebc7b080c31c5100260028037004e121c3bf881b06fe20bc3cb8009001e3d840208e2d1cc23f0c1f583f8806f004c6c98d9908e23632004c027090e00dc4178797001202f402c4009890e1dfc40d8005002600247c78faf1ec2237c7144009890e1dfc40d80131ec201047c88e2d00ea0022020c01308e22ed42464009820a002404b4023a6963614243882f0f2e00dc0028f5f0d7e575470c4005800a004c007804108ea11dc23e87f3033e0c34011838501863d8a020c0050026054c42293550fe2067c9a5895b1c32394c0368d8501c201020cfc84526aa001400783851ca20e547b54153800a15c42b996dd061a113c0798153033e0db69a58e18839739046fe419f801e12cc76d932f033e59c20a9c1330fe500162ba85710ae611e40a9844f089a00141e741538aea15cc422878526aa20841c6838f0b2e1a0a011c013001e25441b689528027072c009845502a6008c01585750ae215cc23c8375089e11341e7c00d0b325f1c1c743758046004c22a81cb08f2054c01585750ae621143c293551042565c1c641cb8026003c1e883cf07ca12242c584a90396008c1ba8e2880270f441e783e50912162c2c483fd282e212400944a98a16181c3ab44558046072c70e8375892612241e883e50b12054c2b8837519a24e0422a437589120f941e7800f0ae615342a7850b06ea333a24bc493091638b2244c5710ade33941e884390ae615bc1e78cdd07ca0f4428583b307fa1d920e5c1cb079f008c0a983cf07ce3e6a23dd24d289204da1fcc48b1e2d0ed6402873d0769072e1f281cb02a60f9c01141cb801e0f440e583ff091216242e28f3f096211ec1fc8496891315cc2b78cdd07a2072c1fe800f1e7e12c4011815326021cf43a283e707a20ffc01185710ade3ecc23c8c690766347a0e5c00f1e7e12c424484a9039615bc2ba8ab719f9072e0078f3f09520f4424484d503c6072a254c4a908720f42254c3d1093b505c424858b0b12004e0098638892f054c011802b1f663bbc7e6830d08f2508c13644898aea15cc661447b801e4cbcb38819f29f50f96011815307ce0f947e0419f801e15c42b984b10956067a1fcc6970d2a0d5c3a843d182a6008c1f38946876b1cec297418784724f32039c3fd008612a2011c0730046054c2ba85710ae615bc0c38cdb19ba330c21989f901122c7c2a88173040e06da0c3d34b02a60ed41e880232696386403981530aea061c2c4845507f25a7c6608b1b023a2a821fcc57108f6022459083f9163911ee2b889fb07f227da22ac5750ae215345908cc5086602244fd418787a2008c9a58e190ae215cc2b78b2319ca061c23a84571ebe5b74422884f09e613c408d9666830f15bc007934b004638640a98b23030e54f479543d180464d2c70c81530ae215bc1e8845519ca155466983f988fa) (ReplayFast.packedGroup 6 0x11613080448097129c33296b4808b357400f845b087234345eb804b0eea0444ae287470c361874ae3852508c64d2c0228b691932199433388bf038f46d48d684792b6901160229764838b1fd45a691db0a4e14f44b74045808a56a4af441bfa97e123c85c404b97ae1dd40258e230c91012e08887750096011caf4870528921a820dec5d30736416c01041b387fa0edcacd419f9732067c4fe403797ae044401b8578834b21e48fe41538ef2153435840c7860a031a085cba11f5503be0d3866701de07440e9810b0dda0a8c1e9801b0c5e530c0a9863b04c5054e08586670dda0a7c9c580ef0412069c011811104760bf49b18a4102a61324a3b833516122b4c2778a468247046c19a835c8217048c077820903a2069c333823901d60974085832305fa4e2c50f412381de07540e981d10cce18ec32e8123036606940de82ff05ae0ebc5be8ebc837b048c0d981a501de074c10486670d1e1b4410881c701f506963b7873f0e7a03bc0e881d30cba08240ea823b05fe0a5498f86670512069412885af0736561a0d9c12301de07440e9863b083608240d3802305ce199cb38938b05460a7c1e9801b002e0b5c3178d6104b2585c78783af0b46540438a81b32d160e8a0d9c1111bea23d40de412381de07440e9863b034e098a077c667037e069c011934b038a534431486ff062a0b5c16a86ed03da058418c817d1cee54d40778083025e2f6417e86950366072c95481231c0610e20e5c66705fa1a5420d81a700460444173897b0332148c25193631482054c264876b118253bc5a541c583c202bc9a58667037e069c00f9104837f18bc0568314837b2edc1bd818b169506ce3b98b84834f1c6c38881b302da0e0413086670e2e06f43be8b7d0686069c2e841bd8686397a0d9d34b0cce1a541a196711499069e38d87170cce0a8caf981a681e33fcc8d190b501e246720d5c1892179069e00d8d8f08d106966ab85d904ae16ba0cfc09f02c9066e201839c82a7297c54a84e509de32aa002c0050d2103ce00287c681970014aa740c3800a073a059c0050f11023638b8711075d022e2a08706804702c404589c900460d14a2a808d0abe1c54387822f01662da434a86c70186104c00f40c38b5e21e493240b3845e022c04680230e2a198434485c503321264065408d845e02341a3897b04ea09e412e9320811b0d1c9a5808b018627244bd8fd900460d140468263002202cc3b7868f075a4e6c75b85a30782359a059c023068e4d2ca6980c301960bfc05986948197199c3448f0a811b4d2c1a38023011a030e049933b0ba102ce011934b068e0d14a69900b011a098c9ef80112f8902361a3934b04ba17440de86032bae06fa045c08b016227249a5834700460234059809304ba08bc9ef80c312f6534c06586eb2be618cc78540cb84724e541de8b4307de1dbc17f94f5058211d406583fd019f033c8f483d723ed033e06791c307ba471a067c3d91329032e06582cf07c60b12065d12b019e46fa061c5570abe1c549ca86e70d8e53d2059c08b068e34bc0de408d8046022c1a383450022575c1318e691e21022e4e4834528aa022c3b8837881170d14a2a844300db4d2c6b84067a9ea4e5202cd0b921760f34861402fac3639f4017404f9bfe264201bc0430481008e01180b0805f032c6894023804608ec1a38d12804751541a28443004500a62e0802e804708bc11d823900460d14a2a93110052479c8f590bd225e02347fd4029845e4d2ca2a808b093259d41a383c92c364002011c3471392539401186590579008e4e78e7c80274e2c9ff400f809e0042004c4792369001e45f8b0b20d900162b9856f000e008c0168493005200dc00280091b3a056411784f31cce214c01a83aa801308ec002c0070052008c249802d002609840028d791ade35fc0ad82b306b62a4c0048d932dba1e9c6a140098052008c00784a3036500160038023092600b42b9856f02b213cc428882106fe16e47648009000900de01480070046124c016826d006e206c0ac815b1af2004c117825d1aca35bc6b5800b1b4100a6003823d0052255411c803702b6253a01bc0070046124c01685730ade593413640298026232c002c005006e36240038023092600b42b9856f04723c0c0ad8028806f00140038023092600b42b9856f02b200a6279885110420dfc2dc8f8480470014011934b1ea1008e9a58ead0013004c00f825d251d001e003836d000e002400981a50046003a004c0070026101c007800900470e144ad80ed002500260048013001e15d42b781af0e72575c3c781ab1ebe256c7b1840508ee11ec67e4009800a0ec40074007801e002400384ab004600a401b800f09560414b128020806f004c00784ab0cca4fbc00280750bba133c5da8f7f07963dea014c207287d008e009800f095604140148023034a04d2014c013001e04147c5800500de02cc0108067008e122c01440238026003c255866527de008c01b80710336025a01bc013001e12ac33293ef03da4d4450e4023820a50fc0cd81a5282634cc0a481ec800f00240028013001e0d8470e802301c6036c2be8007006e11d424b8d632b06143c267863a806f15c42b9856f19ba103467240078026036c07180e10aea15c42b987fb198633140488457000e33042878496804700242b8856f004600dc02c8ce508ae))))) (q (q (q (ReplayFast.packedGroup 6 0x42608483dc824f1bd4093419b8b9e066a203c1a707e50c5e252831687bf006c1ef42fb83f60bea02dc11100b50b6616c898483fb0444aa841f7830207f20afc1f702bd0fe619392a687eb14cc33f42ab802a0aaa0e0c2f503810fae13f916687cb19a43c143dd899e3c4ca1543d7a7d6296a1e9c53d2f810f4635490508763110c000437b87fa127421c437781be0ec219fd589003d0b0e2da83d08387070c8f68479238d0ac615889c2858330ec63f82e918090ac638e89e2855b04fc9e242a79f2e5f7a136c6030791091e555821589d633b20f0cbf91802286457641ab9b6643f424a92da824f094418f40f5826e008c2fc40e78bda1c02051cae1146203ea032c6ab1cdd016e310861f2d91015e29195a8809f0fd41bb870301cd00e63b0893b2fd100a654384ef18c9003e0b39538800b59844664001a696000411e80048003001400090bd238600b461291e70b6a08e48d083d1046244ba002c001184a001401491e6800b470c2f48ffb000242f4130823b236646841598005231e03e45a385b923d1001611d91a1000242f400791eb04c246cc159808302b2199c12e91e90466015c2dc8039178607cc5a38183149603d4002400fa696000485e8495238600b4007823d23ce1ae4136881d10fa0f741178bb1225d003e8e18001217a12540278ffa80034d2c00791eb00023fec8e19215009f4274014882523ce1e5c11d91a107d608cc897400f870a033caf785e8800308f48f382392342013c118912f00b6470c9dc887b268e003c00091d105820b0c997918e801f08e48d08231225e08f48f3805b23864ee4441882323d20f9c136905308ea0044130800f03c1016e1c2804f847208f48f383e523d500a67fd91c30bb622bc40d87d700b642f4014918f0206028c8d0887f225e049c8f58667265e59c419f81f11272089402783010542458c03285f3048d049e457887f225e207443e882110a216d415886bb239e0574a3684bf09e9028e08191c3004e08bc89785c1042a0b0499683d323d500a68e18ffb115e16d405191a1045e00a489740a380b642f48e18ffb115e206c42185b5004e21fc89780a3180a0f5c8f584ab23c6120caed91cf097e51b2051c2a707f1016e08982ad0226470c7fd88af104a1e5c3d785b5004e101c8d0815710fe2eb402d912f239e0034093946d01461f6c15991eb2366199c13081a703560dec34b91e509460912203d1c3115e20943cb822f2dc644ba156d0bd1ff6056485e918f01f2470c2da9409055a0fe68d982610bd10f968d086750bb61b5c0d143dda34219d42ed896a87af1aec2dd43d38cea470c90a826d0d7259da10ac215115d0f46392950904d90f3e09b82b9079b083ca3843cba78e007a1dbca0119e60a0c64443b5826e311415c43b18e06036431443ad856a0acc224439d873a2af413f8a92873b06d4a47439b9bf231141418f52872b46c48d683cd23750e3eb1683ba871b15341da41ab8356414a1bdd0bd056e0aa48f583f3231d0dd62d1831486e704dc1ae43718b1e0c521b6c0892b910d8663e842113c50d1651682c70c1a518a18cc3190a66106218cc8ef19d5050e0a18c92862b2f5c2f8430d885a107c4cd43059c72377a16bc68708710b56539860d14ed0b4e26b84d302923eda15ec2bd098d0b3e81e90f507ce443a15ec6b90092564215cc2d321be0f9c81a82b900ea0af215cc2bd07ce40d416b82d52a063f9486e82b9103e222c40e887d059e435c2dc90b5048218dc6398f990bca434c2cd86b707fa30dc91a8611275e287437c8d7508ca19ec1f9844885af08cc1e690d507ce40d485a807506e10b561f39035059e435c25a90db269643441f190de859f0b3c169d34b21a10b3e1ec90de858b1264b3a42bd879a435215cc5b906fe11d41c090d107ce0f341f183d9206a435486d90d708e223a2151c67d08910846363808d0d1233e2107c20f042228f214ad49514c109e63878715075d09a65eb867084af2f5c325423fa5424f3211bc7fb18f5086e8e58dd92381084608e812114cd083e08e811f15dd04a62df812882f7325c50682831a2902be057817a83db3114177827f260902be07880af03ab188c21c40af82221d1c39f971301e2171c3a68463003216bc33280af03c207540e78ede83c304dc102878e815f044405780ad08a507562e3823d02225c4c07881e101b65f4c2e3823d02225c4c2d7866501e2075413481e12106146400c846304ba199c1f881ed22fe224c1ae9281241e49141548e6283db0444b89823d0b8e03c413081e18b5e1994231873f2c02450c07d41d581e204440bd82690872188c0ea40f181e205ee39f874d047a0444b8980d70da903c610484330afe171c39f823d022209a4b89859103c205ec6cf84b1094618940f696010466371c07841ed81b61ed4078417b8b8e10cc104873f0b2207842bf821101b605ec00b81ed04ba09ea0f6c23d02225c4c134873f0b8e10cc104859103c207b42bf821101b605ec00b8d630f6a1e1c078417b822209a411e873f2e26171c10887b50f0e02543a6820f00361acc2be817b0ad2132c078c01f17a603c2108c5c7047a044461a862d2e5e17f4a2d8262841f2f6469980e683db017c0a2d601029205120f0c73f07420e745ad80170946183cac141d58b8e1cfcb898d9f0701073e1ff843883971b0c1db87770871) (q (ReplayFast.packedGroup 6 0x38426e86d72696013c0d193da809f03740278231269a007a027c005047a013c26e86d6809f4d2c039800500c2038406e80e5047a01dc027845100fe093c2e881b1047241e415e844c80ef01ec039800500c2038406e80e500fa131c765849502de01dc010857d0dca052c2b68b5e80ef006c03b824b030e12e4a1584cf0b4a461cac341878222120c3cd8baf2cb505be03d800500c2037407281090496007a084c0210afa1b946de407d800a038442387192e5901ee002806101c20374072934b0f02211c03f8f112f5e013c9c18ae080e70374072802308a20014030807304ca092c010857d269612e426a407380fa0374072802308a20014088961702de15f4381807b00ee4d2c039810907ca061c47b8773099901ceb5c84bd0aa601cc47b818784b6586a0b7c07d2c2e0374072802301c21144002934b0297044425c8cbb19aa06d476589bb0f0101f603080dd01ca2f7424b824f03c901cea1584cf24d500161188073000a065c9a580e1047214247704073832e001434986610cc601f41f982310472038434c84b1269614240a5816f0e1a41a4ac380732601052e1a48bdd141d01f60cb800526960384131823104720fcc284904720d1001606e80e5000a065c6aa807d00c208f4088818705fa1fe4b308d4f0e0601fc03b814b074623da0c3c0dd01ca53440cb80050bf21e3c6aa807d26960184070823d047208c434b825b2cc2484c332931316e22f7c2b485d0800b08f40028777030e3a0c11c86d8830f037400286192b5601f40cb823d0da209446a781798692020644981de800b1a2c03e823d0472598400293fd08c6018408888f704a6114c7244005847a08e49e696610d1601f403080e101ba03942d1808102f212d49ba8231000a096c0c3878d049e1bfc1534187882200820bcc23d2c0a08c44664081847a08e4b30807d022258dc381807f0102175c47b4081847a089a03ec081032e01f42fc80dd01ca1e3c6aa934b047a044411c82310d2e59847418a570cca17144748bf70eee312c3068dd6810301f40cb841b022206d466a8c0519b22a8c63f833705ea19dc1f5407d847a05e4b1b86a90e06020403e81cb0cba118c0a581872b5608c4113c6270871061e0cb80e1047a098c3458349030e227a040d34b01c2020426b84a30ba105e63458517269603840bc816f0cba089c832823917a641a2113c16f0cba018407080dd01ca08f4687828908c6089c2f5814d1d9e0f02113c2fd044e0012144c16f0cba168c2ff85fb0c660a240a686ab03950a260b7865d01ba03947238a25269603840888bd306b105e6345819700c2038406e80e5047a0a2417e87f90d5659849e6870305220d245ee81792062197416c8d0f0bb2072c2d7429181c2098a144c239032e038406e80e5047a4f341c194a0832f065c34783810d1208c431782890e36007c070904e8513038406e80e5032e1a3c1c082310d1218bc203806104c60a44144824f17ba0944208c6292f0d0a46070819704c61a24118862f0d1e0e0406e80e50046114408896171d9631147a9843b04fe0a42203c70f0dda1c442e8898f04c5065e11c85270d1a0374072806101c204449a58d1d080e08c429582632626174438787150ab210e45be8411032e0eba295c71b1dc2298423882de880f101c37f86290512098a293c01d29ea0e0403080e101ca2b845af84331a1638d435693a10776298417f906884fb09f45ba95bb04fa3162292c23306b33f6c1ac93da8a332c944cc828316190a8e08f82a28a2b092481d4513875e18f428f428b85164b1c24a90f48a130fccb1685088a1f17b4365823b0c02367a286d75f023a047c57b437586ea1ba42a04411a08e23dc2084509aa2e298227dcc87084e278a27ad24d0ea90f6e1e293af07b513ce814902c89e3342cb5a44dfa8161b5226accbb0369134e5498a89065628fa05fc0bf031d134609b8f5305710b460b382f503ea0cd409d828f059a0d9c394872b05a2003a266c799075d13269599439229912d6111952a895f58048b444a98ede3c8cbdd44a5826e37e415c449d868622a224bc34327d9123e2c08e3c891b510c5c943f987f241b4954820c8917412453041bfa97e06fc8e341df97a6077a244d37b271642546e6421b89f64af2106c4df041a086a243c775157d121610281dd015202ac75481b6889f113c7e7427da62e2dfc13e89de890704443d48b5c88fb007c0004009801246b21c1cbdd0706194a0d2d5110496069223dc54d0ff60ef221ace4b14b1065e238873d117a10d423d8e7d064e11c439e88bd086a157c22e85232b0e1334232974108fa044c25797a10ed65cc440a87bd032e020c993837b1fb511f69a584b888f7157c22e846509625d0415c97a1023641dc554443588e21cf421a8111218e0ff49a58a7a886b11c49a5843488ef185c7ac44718e7a22f4234d5870d6a2982232c1112cf10d96370836488b715248474457982a2bcc60b8c1b0dbe1d7c2844203840618c222ad57328e910ee9828b92878b227421d9297078a4a12229d6370041113eb47946a84d7196ca85826a889b303c5d98c0f137232fa209c9d70825111604a8010883326a40004045808a192a209cbfd065a2fb2178c2f110ce0ba417b8c4c801f0cbc007440d8dea378a19dc33b1205042e251810a87eb107c29543dd88420fd2101c3ad0405) (ReplayFast.packedGroup 6 0x68c0a382e7030e5b1c0094187828e0b9c530876f214e05be00c8e9a8027051c173801302de12a4530416f8026008c00c8c1f002639f40a38023026e0b9c9a5800503de050c1708cbb271611bc5d081cb1f59004e0a38023026e0b9c9a58005068605bc53081ef0286004ca0597490901004e0a3816f14c20b9c1378005028607bc1a18023026e4d2c00c80130d6a2b22009c65105c20664009416f82de1c4c0a382e70032031478786510d523a6a0b7c76f028e0b9c26f4147800a106c0b781470046061c19380d7032d061e01181470032525c3b78ae0828f141400c819b028e061cbd04147833605bc20d8111038e2c346278c8717ca1b6c29f8146838f2fc40cdc16f03360c9c13985230032061420d81c7116e1db42c3886d102e077cb98845c83bf0064ba041cb9bba4c6c9b441c7864e12a20cdc16f2696106cb5785232909065e1da96af0a4654bcaba41478ed240ba0a1c147028505be0b780230032267a0b7c16f0032008c45b934b0222061415c93b101da41a477085230aa60ef41fe8c0b19da32145918ce507962b7419a905c83174d2c02c4187868655120c2c00501ad05be0118019000a035c0a6c1370572052e286840a82930244b004109921a30f2078c52304190396315947c81c3081400c8fa681bb081400c80051f4d03160578fa881032abc51e8a8f03d62aa203ed62d286e0eec80a94f080ab0814be9809503ba06da025c6a90095013e00c92ad0032061420d927f022222dc986804f0a920ce41eb8cec809f006420d81110c1a07ac6764019809e007c02a8019086600149a5807d0b12020475e93db0f0207a43558bd281034d2c027801f00aa00640408a6127b5020603e934b009e007c02a80190866001471c8f191d7a1e04054847b16bd01f69a5804f003e006482740558866013c00280d7003e006403e8e45041201543c0808129ea1a6468583ba81033e842a6838e80ab10cc027800501ae015400f801900fa39142c4820905fa1b1c3c086b10d860efc0a6857a80fb035c1049563169e513439d86992c5a3af4a9a9367090a147c00f83192d19015602a800501ae10cc17f93a101de0fca02ac00501ae013c00c8209086604443bb86c72ac601541d7807d09462d6c253407d8d3a24dc27883c680ab035c08887770412558c11d9467095e128c1e3404f803208240028c348033036c1048433000a044404a80910032035c11d934b009e0974acf826100aa1ddc36382fd0d36164434e875300fa0f1c482870f0aba18cc49b8ae7003e2f940e3407d84121ddc2c88005017a11d47d084a3291201f40cd801f07f2559203ec01f20da56d202ac20902220bfc27a8a251f420a5a027c22f0033024404a80db041210cc002934b0032090412e82612d52114402a8d4f0eee4f34b308bd303b22f94027405584825aa410484510222068c02a804f17ca41b427c87731f421d52027c111177a10d4923804f23310156b548109060a088411481df151641b200cc23301e2001404880db08660984909825d00aa005c18280192bf24ebc206807d08125e4c0ed831d06461cec6ca407da7a2287439084890e760c7a00cc0050866036c13080f12426025412e8055060a0204104801701e2342c7d080190c8a17b40a48b5e80ab02541048bd90c52528c6bd8be503bd006618a87770c8e0dd400c404d8ff22f6201ad34b009a015402682e70466038401a952b093221e41a891fd00fa4a3c717825d04b6411c1e4407d806a21e424c80e1009a172c483825d264900d6026803500ab08ec92840358002013411e9019258a08cc8a6803500fa052c93e815d04c2096c84293b522ee031457f965100a901f60268bd701ba1062026c64b0002447403e804d01ca0f2411782c481cb0134070928f04b64944000927d06b6052c5fe407d84ba0384947804c80170a1c00587e4809b000488e92c5258603744d4804d24fa098412d908522ee01f492880e5203203144f782f51ad101f611c822f203201f48a6404d800203744d492c3258a16c488e814b24a208e41179019229a013487a802502de09748bb800b0bee099c4438b8b066e18420b7d01925864b142d8911d210a03146e9404da032000488e92c301ba00440269085276a4b1c06293d882970ad415992c7009a43d2072c001046208f4130825b229a4b149619085043245da070c47d0002099407092c5047608e411792c3223a40648a685b10e4d0386928952904ca4abc00080e1046608f48a68879034a406401a93230fa61f443ca93450fd2039412e92e30991039606e8001210a4ed40628055050a0bd44de40e1a4a20004070825d04ae4474a888c4a81c34abc13292c30b7e000484280e104624534991934710f63e6496240e1a4a2037400090190482031410f82b081bb0384075826124fa0254a7f97270222000406e822f0466494488e85f52ad62c1cb8582251a0a1aaca8283df0541037607080eb04c249f412e91772e4e406496280bd00024534ac48b1304ce4b0c11d925106b60be45278b570b2a0372070c111000208e4118823d24a2453488e80e104ba09848bb958924fa099c1ad8b8a81c3000411e911d258608c48a6823924a24b148429725043245dc1368a790be903761758b6a80fb0314589407b9ed220f49e24077884253aa039cb190316087457d404f8c6e2aaa002c005047a))) (q (ReplayFast.packedGroup 6 0x15aa027d06d133e514c08c404180e62b1cb0e813709624ec40518a230ce600640098567025e416c21c80410766013c1738d370dad013e09b812f00e6416c00c84390a46004c054801f009d02a6009801908360394a2182430d0a0c3a051c073158e006402680132696159c9739491267901fe026934b0f0101ce026934b0ba2031402680052a6a5804009801900e60814be98791036e103c2d980a9090a0f0c01095d50dde374457080130d2e34dca45407380e6028c03f8f11015e16940098693018a001402695352c02178407780b0815f028c788807f00e616940628005009a54d4b0080130bc202bc058c25918661bdc50789aa814701cc2d2804d04c6004c1a480a3207630cc002960101621a4c077c2fd2ba102c600280af81ae5742051c0730b4a145c0268263018a004c9a5801907824ec405187d5000a035c1939535002617b40968e1f141d028e06283c12762006c00980730b4a006434b80af08e6028c1cb8438815f4d2c25b4073818a01340029535002616bc039866529e23c449e5826280e7031402685af000a54d4009934b00e64e4c788826306924b74b80961d097501ce062804d026e0e9c002953500264d2c00c841b030a01cc131827106924b74b808a2909020fc422b81b504ca03bc0a191a480e716bc0c28137000a54d4009934b0032096c039810f2c2e224c132835d016202bc0da814b0a7214ec80d8a48821f04dc009934b00321bc412483212e0228a4240831301dd02c609b80130032106c058835c818b00140268013003204440628aeb0d861dec36680d6818b01349a585d1009a03140029535144205141dc95b31866043c12f4145809a16a42f080c5000a54d45109505064e0d04b298013269604b42fc84b718b658640d98d82825b4d2c096904e828747e415b90c0825b4d2c25e80ef80264d2c00c8111174212040da8cd50942596c13f8c45161e057c64d40c5809a0014a9a960100264d2c062826306920814be98791036e02a424295d51e510316026934b0c061742026c261009a031400c8095002603bc2b3934b272a08344498175003d031606d809501c611441ae804d00264d2c00c841b018a46b48dd839507c646dc09680fa818b0064009809501b6038c228835d0836031417380fb933e0c1cb578118818b036c04a80e308a20d7406280fb03460f3430c801e825b038c00292e30e5e050c5e940fb812a004c00c8005083610d404040c5809a036c04a80e308a2004c9a58019030a031407d812d000a10d407180db028a080c12e86292bf22f646ee8742828b02540098019083604445388a6514ee0b5451b8a7304fe0ccc525817514c504b61ae8013000a044458c8ff5237646640ab82d481f7159c9ca8446818b061406d809501c61144009934b0032106c088933112be03bc2b39395018a359a077c09500262ba444940c5a66222dc2b388d3272a161c53d820d10c20eb41ad8855188a5bfc0f040b188aa0512026c0db012a038c22880132696006400285a9009a15ac22a86970162035c05740b18b521a5c1388251112502be9a5800502220d748db9011180e49140ab839c809b004c062962d0b52036c02684750b460254071934b000a02f4057823b0e960bf44c2812711260cfcab240af80260314b16804d0b52036c04a80e301224d2c00c80051cde09044c2850f0d9602bc09386c3112602c2062c04d0b46001406b8241062a001406b80c50b52036c0268019012a038c228809100264d2c00280d71cde09744c2812711265044058c605088e1bcc2b3404d816216a42d180db012a038c22880910026006400281110466035c68e8e4703b601343bd80ef033250a2077c6c30b460ebc20686f3025a05fc116404d81b616a468e800501ae08cc0718fa9009a0052058c5a901c6036c00980192c5a08bc68e804d03aa0052026c225009900562d485a3012a038c06d80192bfa2614116812702fe10e41d981fc80270054058822f002502c600a80b101cf0bfc35a80408027005405882ff002603bc00280e68163004c26580130162052438d814702920d0c00980150d8e023438d871100461a3c09b876f016203bc9a5801902221b0c1ff8731037e31fc58e8c051546317c07d82d1200630ea0a4c01500261b1c3b78149030e1c8c37586ed0e123a820c3c35704f1052600980230d1e04dc00a80b105ce006420d81490a46062c0a588c1188905260588147a69608320a2c14b2d5e3112058c0b1003d039e0a182e48163004c2658013002a03bc00282ff0162030410f8143212d02c600980b1002a0bfc07780050332051407396012f350516a7a873d0ecd039e0488013002a03bc117900a8163005417f801301de001405881432f3502c600a80130d1a178417f80190222503a020c0192b0d0056009801500821dbc34786d9015e039a020c015003204440a280412b1e02c4ac34145802a0014009934b00320904ac380b101460e4cb548403072e35441d7871509ae19942d782e30ba102c600281448147001426c81492b35005600a81a3002a051c00980b105721cf4002874506de19843a680190836044421c83152b0e090435a85e10b5e57f447b83b3003e267c3268118802b1cf400287450026006434786ab09961b14354824128da57ac00a80a2828f004c058813722ae06b4258868f269611c47704013828e) (q (ReplayFast.packedGroup 6 0x21e9c7805501020ca414181ff006a04ac13294431a96332461f80a105d20a3c0548b25004633d437095cd0282204440a84370ffa20fc39a801905925b0c21083fa80ab0a0c01a938f025609240438d4b00a900d609580350146087c05c8249010e4d3413a832703ba52a205cc0350256028c10f8283076e00642738c2719bd028e01a828303fe4e3c1db82f70256099461f80b901020ca414782ed2c8e33d4408880d004602bc3fe88030a32570cbb3830901465b0c121928f240902e601a8283271e04ac0438055816a0cdc67a4035a71e0edc17b97970256015401a80b514060cdc05c85030a2a14644fd81952e6102e6095803509fe0edc02a938f025600d405a8a0313fe0fccaac8341114e146205aca6d06861bb40e881dd016a52b4a68871e806b0edc02a938f05ee00d4055c023015501569c7812b00aa01ca051c28d05062dec61f9797076e04ac9c7937b066a5cc4043881101020a7c14e87fd02ce5d9c2d285a9002e041c0518cdf0742136a043c28303fe04ac124928f0182146405c8d4b187e021c673817d0a2a29b49c7937b051a33d4174876106ce20443fe94d7094e337a043c0c10a320a0c0958169010e030c05a4087818214640b48283010e030e1a1938f19ea14d49cc8018810f13dc141812b2a1a3324124825501860c8c0ee82771c56021a061d4ad04921d1c18d827504460b72060c283025654346648341144e3b0412a86f50786339c043c43d010e5b8205cc283181a5e5c1db812b04924a3c14182f72e62204440787fd113202e4a888c3f018233d450386ed06861cfc24e90130e3d030617b867911f2339c28a828d0d5a535c66f40b989fe04aa02ac01f13c6015427f89da8163280c011899880ab0b9c0958329043e0bf41db801905f6204440687f7100602c402a81671332008cb148a0281630a3480184e713f10156ad38055140502be0118029003e13fc17380ab8a3202a60488018814b107c1fd40a3aa56510c10982432e960b2a048c07f0102010409d93bd18610206627828318c501fe4e889e305a2276a02ac0230052007c02a822f2696126443c952b012e10f499240558052007c02a81a300464d2c03f8eb104c2130423f407f80fe3b82039c21f03490156014801f070201542458a61087a544412e8e7280ab0e04014935b0046007c039805500ff3f6c834843d08860dec2a793c680e73b8402aceb1026a083c15c4029803e2f5c2d5864b029e00a482484388053007c3108bd71fb216ac0a795b7297a192c20d801f194e561c02a807300523bc2039caad1dd2299a02ad47b049207740f1928f28f100a65309587194e22fc014804f2d5e13bc291852915c214bc674404f97e230c41768c88809b059c061404182360cbc065403593a228044e189db05da280a00cca8f15560a0c4bf4015800a006402880eb0032014412e82612696001400094ff0122025400f945706aa1d1c00a83c48033001401a801904620df4026804f012259d4020404f81220ddc0028001012a018411e81110462098412e8239082a0f14ac48d7b174a3894583910d112629840f6868f095101361be800504620f244738041800a11f200cc00501d6001404a809104c2097480794ff124613cc511801586462f92009c0eb000b004c9a58019083604440208015000a176c02686c5009e020c04a80ed116e12e465d8cd5036a0c4c3218c9d161e2a4c651891317e9013e0208005009a1b243a6934b02221494020804d0d561aa40b7404d80821cf4002874506e1001602087450e7a0064002804d01ae075c1b7804f040a0254be982f32a6a02ac2e19141266d013e04080050082013406b934b009e015403982b900fe496c92b920324464022040c00500821d1439e804d01ae0dbc0eb866b05b607c42f0961e80ff001402087450e7a013406b836f0e9a004c03f832711260b7418f825d2a6901fe020804d000a035c027805500e60ae403f82612496401c052920080ff01043a28013000a54d4507924907ce418a039c041009a00143a2873d01ae0dbc027805500264d2cb0e812f020203fc31d8a0f1c1a224c9d24055803211a2027c00501460136020874d0e7a004c00c80050836198431f804d0bc21aac3538241045a007c05597d317a60204a938a74802b01043a6805504ba515c3348261002a013c06d80e30afa024404a87450e7a00141b781f104820c7c72385af021a181200ac01500e5013e00a80e7008100560208005002a1b1c3648c9e802b01043a6805501b6038c2be847f0e7a1aa41c586690d9e1aac04a84510e8a4d2c002826104ba3a0c302804f002a090202ac0410cd21d3402a80ad04ee484c12685d50b5d015602a80050152035c03f9535008219a43a2873d003209041b785af266e004c00c841b26f6170c51082051fc102a603f8055000a028e06b86d680ff010403986ab26f61b2400295350cd2004c69b8a2101ba05e2039c0410b920c5202ac0050026010433486970956128c02a8aeb2a6a4d2c026874d0e8a1cf41b7863f0d564ff462d849e809b1b1c3494041800a01340708040809f15049c14041803201cc03f81cf0082148c02680132696106c051801f009e4362051c01320da006420d947d014603ec0608bd281470d24449835c80ff01fc00f80a3009a0014b008019015a347495b80b905ad028e03980130032) (ReplayFast.packedGroup 6 0x320cb8c8759189d02ae5eb86d2808b2f5c0888775008a0de2054c79f02425ada052c137079a0d72022cbd72b8a509430d84612b8a2f5c022958d0eea00641c080a5026e0f3486c40a580322314670878081032aac054808f0eee015c0408cd5181a047c64382f509c2134415c8cdf2bda1aa4ad488c50dce06bc19e405780ae023e040824719a9015e6438aab0032023c17380a900ae2c943bb808119aa30341b184e119ce337c35480a519ea0c942a786eb1a1608440e881d30a262d9202bc08119aa51541a08aab19ea321c6318c0d0dc219f402b9530815302045c3408f811e2c94606808119aa2aac0548c87015a33d41518445015502b60408cd528aa0852055c1fb0102335433e833709d633b40408cd500323f24a2a8ce719ea14b401c40a9810233546068aab023e023c5928019004633d4643833706ba11141c2851c811f30340478335190d023e0408cd5181a04840c0837281030064047808101474c441d84081990e0184002937d155602040518b25011e41ac6768e3d1819028e00a8061011e081404a80e881430014221408f814233d42ac80a119ea1dcc2c6808f190e020467380a3164a14cc6798019014233d40d18117102a1e8c3de8169083600144ff95c101120cac7d092eb18c607445368b9a8143321c0518b250102339c00c85350141028e6438aab0102339ca2a8cf50dbe023c6798531181a19e4a98408f8102339c00c95ab164a023c291855919ea321c050c1f512e2113c19c83d52949023ead58aab190e023c0528cf4811f1a3c3bb944d13fe321cb87841b2b562c940408ce7003214cc044808f05ce1abc193939d102a1902047c68f2b62429c9a586a5073d0206040854d011e33d4375816d01022aac1c680a319bd023e5558081071a337c04795ab0145023e55580a5190d02060478ced085602f4040408f93fe0014643808f19ea164c054408f93fe2aac00a80a102e60014b9b8205155600540308ced0a0e03a43c8808f093502a65558ced08ca13941e88cde814b006459280a103f61d8437c8d4906d2205400a845b13fd02860fd876100321be46a48369102a1ef459280a1015233540528ced091e3032054c5472d9d029600c80a10df2160c20d838d0a9a337cb8780a389ce33ca050c08308362c9404489ff00c203aa009c01300c3018400a8019269608e4582800500c25c945e985a70345018600c800501be0364030934b047208c45ec94a317a6119a048c0192371021e33c8364806f2f5c048811117ae56dc9b28087046200dcbd34091890e021e5eb864b2696021c5eb95b727f6068a043c23d08621de4324861b0032466c8d483e720964b8c4d0408180320ec203bc08900ed01fe0fa832b06d101565eb9138808331f400c8361267e511c03b403babda02ea014c1f303fe2c3200fc0172c6e0e8a00cc019000a007c056803501d6548c118952b005100d612e8019003e0014a2b94430e7e512c014c507002900660148035010230c401d83b700aa007c00c979f271e13b49ad8041010200ec00c938f14c2007c01180b501221462020c76319163dcc1768c4f04924a3c2738c811a8a320c35681f70a062c3201dc03b045e00d403f8c4f010230c44f180190276021c28c938f17a60102043c0350046322c0438c852b564d6c040803b00fe313c2a182070eee0064618938f117e2f4c0c8828f023e34b490481b10571021e01a807f189e008c64586e113c600640fc8055085e1a8c1e9407f803e00ec1118081006a092403f82352542289c5e98119057204bc0818edc80ff01fc00f950d010201545e9843d24d101fe117803b803e021c27f8055006a020403f938f010e02bc645875d00320b9c00f952b18fa185427d8c31189e024414786e1161a20046408e2f007656ac220922d245d00ee040801f2a5600d404382e7189e01549c780af19161d746188c7d0c2a1b844008c811c5e00640488b0d051e22fc9ad867d023e13ac01d8737190a1b344628c82810f01fc9c78035003e54ac63e84fb010230c41208351189e0a3c043844117a65a4c14e9206810f01fc00f88791d065be203fc01f006a54ac0408c31271e01fc1a88c4f2a6e0a3c11d8bd3006a31f427d843d240d01fe11d8081006a01fc5e98119057101fe00f88791a6e00d4a958055004601fc6458c4f0eba1b849c78055006a31f430a8081186200645e982b91002047c640891726b5020600f821f10f2020435582fd2fbe3774a8e85791a6e199c1af4081806a007c10f808100fe00641db84e7184e3202040c01f043e412401a89e30a320204627801917ca04640d180cb027a320480183ed2c3a4a3c12d835c8103007c12484ff2a2101fe1249493144d0156643803580324e3c02a8081006a04ac03f82491a960ac405a8a032b9a20543de88110ffa2744043828d0a06145428c833b13f5021e94794d7059227e4109934d03c6017a03fc055010227fc01a938f025609944ed832900fe510c6a589f513a20ac430a828f2e7a204440a87fd107e5d9c00c813b05920b34b6181c9014902060fd801880ff01549c78243010200644e889db03f601fc05080b0810304ac125824d015200d202ac035271e04ac0ff828300aa02040438243049a092c05180a9843e0bf4355951d05be08ac2bc8df306bd028e61f82e9014202ac67a40a1851e0ba4194830b2b99)))) (q (q (ReplayFast.packedGroup 6 0x15642a783cd1c8a085c02c413d98be31fc58e8b7919ad04c6622930b06b904b600c800481470464a90963501aa0bb406d4005800a028a095c00511710466002827c822f00142524113800a0c32088c005260d043e002839a821b00141a24109800a05ea083c005058d0416002834a819300140644103800a284a008c005002103ee00288ce81f30014ade40ef800a1d02076c005026103ae002931081d300147bc40e7800a32a2072c0051751038e00290c881c300143db40df800a5c6a06ec0051bf1036e002897481b3001448a40d7800a57a206ac005145d03460028eb0812f001404b40cb800a082a062c0051305030e002898a818300144e240bd800a26fa05dc005139902e600289c0816b00144e340b1800a25da057c00513b102b600289e0815700144d740a9800a279204ec00513ed026e0028a02813300144bf4095800a2812047c0051339021e00289d280fb00144f34065800a2772031c00513dd0186002899280bf00144c4405b800a268a02bc00512e50156002897c809f00144f4404d800a10f2022c005087d010e00289f2802b00144f540138d564782002c0050222015c0094005802a18340024015809a011400a80610ff60152002c04f000a01140219737123a105c291801500c2044402d8339046d016e00c801305ce2b74407889900c21c2c33a80d680870054026804300aa1834027801305ce107c5508cc503f614c436f93f51805015620f8ccc8087010c022404f808a0054030841f0ff631f2026c00529ee011600a8507000a01840758013002a5e0c17380190f164b2440a87bd0ed610a40228111002a35643c581fb01060134630832b02ce013a026c111002a35643c5808300aa0d0c0264055822200546ac878b04ba4ddc0918c0a809f267c0c7404580c20a4a009c045002a04440099785009e0444022808f0ed6005404a8d590f16020c2148c0b133e5dec49082b902d2059c291812f19ca318408295b2809f005408897850f16023c17a88c8809b0c1c4908c0a808b4d2c00296f5034600640028466808701843fd403f869e013201ec0612bed00de00c8061047200dc051805500c208e49b28231008a019400c8063007a010c01f805f17a6013cad58207070258942bb874902e61f9c2f192ce809f08c4030823926ca01140328bd300c6010c11e8019234e3eec35b804f26962074b39919a80ab018411c936504620114032823d00462f4ca1e83ce808b018411c803700320114051404f80c208e400c823d234e5a4c09783cf26960ae423a93bf233501169a580610472068c1188063008608f400c91a71f7646748938045006e4d948cd843d07de0e443bf887b27ba383c0278023079e025c2ac8ee0809f5d6c34c83f3234611d49789188808b006411c823d000200e402781a30089013e030823d00720064000823926ca08c40328bd3008b469c31a91a880770c0c8c6403980060202017c0191fe900a60448b1c800700a4022802f0d3200bc001877917ae2da433280292b1a56dc02293810076054c03e402f80522f5c001934b2b1a1de4adb802f270200e425e815300774d2c00c906d0f0209841ca403980061de4017938117ae192c9a587ad290a4ec409795270b16016c6d1402f97ae000c325934b2b6e52f44b2958d022200640178bb91366162c01d402f97ae000c3d6861b0c3a011400c8cd71546383c273822f05fe5b7c667402997ae192c001934b0f5a0064014802f0dc609841ab87808053000c3bc8bd716d21eb44c6861d2b1a56dc02286652e0e2d7a001cbd70c96106c02280290346006400188c10a4600e4134957480730064014804503462f5c325841b00062304adb94bd0a46329c57095870a5214bc34f8aa6800700a402281a3003204444fe81ff19de2f5c02a802319e2000c291808718160cdc33c95ad00721a4c34c909919c9000e6788055005201142d681a3003204444fe81ff06d620543d188110fee33bc60583370cf20afc15d811301f2000c0418281009e230c06a404f805201142d681a3003204444fe81ff06d620443fe8cef039a027c5cc935712da084cac98c3c800700a402285ad0346006408889fd03fe0dac40a87a319de250c4a0804f01a2520c0018099013602749ab896d02120fda02acb2301520c1c0548523005201142d681a3003204444fe81ff06d620443fb8bd700aa013c0c681891fb2302cb9d86e2815300a402285ad0346006408889fd03fe0dac40a8c0b066a423a043c3270032514c4038cef06820d1c630808719e1013e00c819e805304444f18029008307e4547402984ae011401480ad0d3231fc5eb80ab2b1a31f47b98bf1191604444f180190a860104641804f161a41b404480a900ed013e2a891f8808300a4055841b0ef214045c18bd72b1a31f40278c8b0222278c00c90930752010458694350106090c62440ad805202ac3bc850117062f5cac68c7d008a32246458257083602b4641909312022c32056c38d098a2a3a055c0452f41013e022802917e2322c644811113c62f5c62788bf0dc2013c64284e9040231fc32594bd08363ed42718b0d19023a445c48425295d013e0148bd72b1a01143d68a8f1916313c0278c8909ce320478c93a127162d6a014c05517ae044400c8b8313c6008c7ec8bf1161a00a430f8c7d0156263463f8077011215143cf80412746) (q (ReplayFast.packedGroup 6 0x288c01181a123760c8c03e81e7018655c4214805e801b430c0ac91cb0926009c20d8099008200341bf83ab104900368e5849302b23b14006803100661f6c0c0808903e6416407980df04c2060c1ca404180064dbc8fd823b2352472c86181590926009c03e841b010208cc02691352a56177c5288a8f00821e4c04f86170ed611dc3d587a50566049203ec0030002031c14d842d0856037c66a957115a101de2e28707002a1a5a032c1672569018e1ec914480c300dc02dc0191fe5015e311860480ab027c0b3816304d5013e03a80788093003c3b78cbb0b0a0a2cb1c846b02ee49d40504015801e39f47918658801f1a3c1c0868f004604dc00a800f003206fa00ac0150e361a3c01180a4802b003c00a8049009e13ac605404f802a1a2403e8b7d178e01242118cf90e36148c00780230162238447197ad14e629c452593c5027e053c0a24049802a1a2403e8bc719f22df4011854f009228dc05897ad14e629a40878a6e80930054344807d178e33e45be80232c6a01240308af915e2109c0a14049801e1384024868900fa2f1c00a8cf92c6a153c3a6871b0d1e04741958057009e02d402a80bc80af1a245be874d0e361a3c6098be700ab5ad4085903f048a049a027c07707ba1e7460e8c23106e2a7cb5a40498a9e0054344807d16fa1a3c0118c4517f22fcc57683dd01710056344807d178e33e45be86130e9a003c01180c900920cd4090832f00ae153c02a84e100b602ac00a80a9009e02bc1a981690752029c08584d70272018c20f84fc80b7003c09083350d1201f45be874d0e36019403f810b00b6323a03fc00f02420cd4344807d16fa1d3438d83dd00ca3294085805b89ae0914aff4055952201541ee8a9680af0124197833500460324344807d178e33e438d85232f0a016c02b8a9a80b7012419a800f09d6321202bca9900aa293c47588ed150a1da408a404980461a2403e8bc719f22df438d8523001e5edc02492d500b601fc51d88d911b6015c5218a35055a053a03fc4eb1645016e52284eb16910126011800f0d1201f45be8bc70d1e04dc67c97b70e9a1adc2a78ce100fe2c1c5a28a4516622b9402d890b1ea6242408583a909c210848819109286a1f8c5a0844b05a601242d885f71e9d01fe011868900fa33e45e397b716fa044c0a1407d8e1e1dbc38d80e500462f92032c32f18aa0f74628400f8d1e008c3b7800f00fe0194047871b010e01f4072930a810f023c2918087001e1dbc032868f0a8218cc3be802305820ed40a681172d5e4a4c20d864f19a9023e007876f00ca1a3c3be82c10d1e003c032876f0e46008c04383af0d5218cc3be807f064e04dc1da814d24e60ae440c811b02be204455c87fd2ece0d0c0ab40878d1e003c032876f0c661df406080870e460bbc13083811dc1021e060868f001e01943b786330efa01fc011871b00fa0bbc0438381026a48fa043d34b274901f6072815280cb1a3c63f868f004601f429180d301921a245be800f0ede1c8c0d3832719f22f1c06c8cd517261d3403f876b06d220349d480dd011e0254062942f298a084c121859103a2074cb2482e500ca0b4404340dd8d1e01f42918689001e1dbc3918327178e335467c8b93013e0374216836c81bb1a245be800f0ede01f42918723064e1a3c5e38cd500462cac07683e91c01034e3448b7d001e1dbc03e85230e460c9c3478cf9178e33545c98023116e107466980c10a7e11dc047809f07d25722060c68f18fd01f6347868919f22f1c06c8cd517262df4060813100fa1074669891f020501f609880c10d1e1a2467c8bc701b233545c98b7d01ba01f464681f3013e109c08880d30f761e740b38169106e314c64d8f690a9e1e82088c68f01ba01f4044813081bb04c4060868f0d1233e45e380d919aa2e4c5be802303ea517440a880d0f7a4ea40888095298a090c09b80dd06ba064ca0d81a702c259240324111826203043478689178e335467c80d928ba20543b58b7d00fe02249ce8921022104c6060868f0d1233e45e380d919aa2df4011808f161e2cac07681ff0ed60da47008815107e0f547b440c18d1e1a245e38cd516fa01fc01180c1011e2c3c59583f505ea28fa08ac13f0b0d0306193868f0d1233e45e380d919aa2e4c5be807f00460cd4498930b126601f46468427022a0304669411580fa241464d810f967601da072c77d075e07641288e82818304fc848407f8d1e3012007c68f00461bb4375800f15e603045f48bf500063354072876b00fe20543de8f930656059cae0400f801e200c40686ed0e221a3c0118003026e03240988cd502a61dac1ae810f06d1003e37586ed0e221b743478023026e04c40a9835d02ae003c08a82a90006057c09b835d021e0bf48cc415f95fa29f2098c1370261055e544811b1605054e19483351605003e007953b1669053e01184eb029e054c29b945282a70ca419a8a38829f008c2758a3714c614ecb05407f95e601fc5f4407783e601da0a5c6b9176101060ff8040802f005c13d4007864e001a00dc01b08b1052630795830afa1014bb49425009905165428a3b065e299206ad6352a4219e406a4143809a00020a0c6631db104d6a2a80df80ea025a01ec03d04c251542ac80d10a9e1dcc188961b0bde09841c080d1026a32ec0528b1d180a0cbc62f403da8aa00f400c945501be) (ReplayFast.packedGroup 6 0xa5a009c22f0012003c009868d002e347400d8b7d2a4e4ec4b0e812f08a2040424b801d1566032c17f87732d161d6a00ec5a30ba60964046826280370024a9380130012006c1d093b10379006e007822f00120e942e98ada802f003c117800903c6011cb0e812f05fe5a2cad180b71a8d004e09b8009801212c42598445001700648274009888a008caf686990d9a1b1c00c80092b52154437383850f01002600b819d0362008c34c80090d8e3554173822f2bae002c00994f106821f9a00bc0090032008c34c86c70d9a03d46aa9625088a08bcaeb948d00ee002c0998e5904c6006c3d98a9d2b69002601186990d8e0024005d5d715c5002600c80170362002c0d8962b00460074a208008803b1fd427582ae802f58ac00c83850385002e011948d1cb1001e00180e8800b00d40028023000e037c0058559028d002e01a8030800b00149a5800708ea0984008802106ba002c20d8017003a068ca58401d847608bc11c8091262a00bc0158063004a03342d88dd2802f000c9a5802104c2002c20d83c501be001cad580ea8017000c130801100420d74002934b000e11d412e802d002e58d4a90801d047608bc11c8091005e5f64015811b0c1a5edcad59771271a002c735401780424d2c003825d2886005c01d80d12a9624e48f982330d16571a01dc003000e098404995ab275a3ae4022805907b500760018011000e0984010835d000a4d2c12e96352fb2046c01d97b701b603ec049923f2962269c511801d2ad234b408c403b80060984002825d1a9658d4355801106ba046cbdb924f046210d2016c021000a4d2c003825d04c20044016804100e6000cb1a80d501f248fc01d924b2c5a4e52020c00306ba08bc11c8299005e0564bec402d85fe00b2005c4c3001645ca016c003005a0084002934b04ba098402080430c1a2a0491f89a700ea037c03c8a232ad2028a021ca6124910106010934b000e0984530803a805b00849a5800704c200b417f82f1007748fc4d3855501bd00b601d822f005900ee0018021000a4d2c130952105e2013c91f402d804200149a5826105fe00b4178923e805b000c03a96752a4100ae03484c322950086001802d01260014003825d04c2004401d802b2886005c25680211d721fd45a8804500b20714021841300822fc419682830179010e001810900ae010c1ad83292eae0a0c05d4043800632f40218cb3075201ea02cc55508be146a02bc00318ba02b41418c788083000c4eb83370a7a0cc43068c51015e4bdc03d855507523152015c0032c6a00aca90403b805a001c130801102e200cc2ad81b88067000c096402d80060014130809711260954070400580064d2c0038261002200b41ca800501bd00b69a5803301be0834018809700e201bc06b802d2696001c12e82610022162c2c4889301de37bc12a8323261e24a43a78747091208fc31f84b88067000c9a5800700220016002855b2b565d72018c003000900b6001806d01be001cab8800480570cc408c4027806e3f8a00ec0751446037cab485550352181c9ca86290e0a16a451282a4800f006413080270056005401180070d2a007433280310ac600b2018c0230556025a015c00704ba0984016802b0076000401885652bf204aa018c031004e00b400380328077009c0168031000e097402080338342158434b8d550cca1482015c027005a3914015826100220d7424991ac805b00ac008802c806300ac0038011070e06fc2b0850b217e4db2015c03301be000c0138057291a0e040188cd5000e003412e826101062c2c015860d07c631bc01d915e80af00cc01180de806700cc1c08007001a0974041802301e200aa019c0330702001c013825d041a0106001856b0ac60174387804501a2035ca8080571ac619945be865680670e046b840318702098412e8007235a0034041839507c6037c011802a800f001c130802704ba020c0188023002a24140198b1d027a14cc6684033802a53a2018c003000e19dc00640078022001c016c381037d001e0138e4504c2097401e8697291a001c33280088057000c66a8107021a18340008d27008a23c42464027870200640088bb9000600640068027004619da013c381004e098412e8019005600b410e8ac1167a00446518123183500b6130825d0032009c01580df0ad232e41ca402b802209ccb0d83810006005466a808301a2037c06b91f31ce228cc1ca80591726134c1a9802b0a9e032463680e30ec6027c0ad815102ca03cc0328b0e8057000c2918cd517d623c407140278702004400c8bb8801b00347ff8231226a00347ff934b004e004482c91cb005608e48d48031058600b2018d34b2396009c23c849123e2575c8ff4027804e3ffc006d34b0019009e9a590c32396124c013402d847a47ea013d0c3005a08e48d48231047a44d416191fa801b472c00680110bd21e048278031004e47fc84e881b104220743bf885110fa00cc8f88889062e098a019c03323f608ec28891a923ae057435e93d68067000c35c814b141244d48eb8c3707fa12fc70b8044804f00c400880271e7e2a0c25891f1232a03f432f803323f604a48eb83fd1cca098c38d81b10f8100ce79f91f10476144411991a923ae44d40ae821a8063124423c91ff1e7e47c2006c0032186472c2498159001a00042f4829b019e097403a80df04c2))) (q (ReplayFast.packedGroup 5 0x51541e68011000e00f4009854f0b1600143b994550006005c765800b06ae1004224866f283e006472a800920ad000e00a8327000e00444b1800f2e86004ca5b8523000a515400c8003154630140048c7f020a2c72001c011000e001420d83810005006e00294550799004600880050ee600546e1401184c2004200bc381000b00142ac80118032006a003d34b2be251540088005026e001c69d81ab0516124424a83e120710046ba7800b000a0f22004c0290139001e00e8137079a004404e4001955e007c000802118cd0006004801705fa310c09d809b0072322c4b4880d03f20d340008b9f013e02cc608800719e21ddc168816b165223146754021800e33c418080210072026c6458001173e4d04004801705fa310c09d8969101a07e41a6809f016601ac30b8c1127521dac4a6894b003207040b1805304d617dc7b740018012005c17e8c431822322c0038cf1013600e40008b2907ea0b44666950d18cd005e0048cf705fe139c671800719e213b466c838d19d6026c01c8c8b12d220349d488150f460d340fc80190d6a3c6482d83890f6233348248feb173e027c07b8213184e005c0aa80b302c205a459482070ab64eb41a081ba802f026c00b88588013026c01c8c8b12d2204c448880d27521dac1a681f9129a252c00c802300b6014c0ac81550012009459483f5199a54345cf8617013e4d04059806b00aa17dc8654025800e00046784009813600e46458969102a001c6788c67117e0024010402380a20182010c001165100263de8167017e00fa003c57f00650006011800919ee008400c8023000213b42738cd919c6156c9c0801b0e7a024cacd905b07324eb2000c0230032001c00980008043008c5574009ab5600640118cd9004a4d2c0158027006e3fdc004802100b500ae0118aaf2b56336408f8c10804b008c55795ab19b21ddc00c820709c2338c3548591118a0094a39838127762ee485f814900950096aea8ae28043008c557801f99160bd4608401ba696413a005c01f0016006400d8000803f153c2ac800f00ce153c38d8d168007000c024401d8006335200dc00301d5005e00180e68027000c0264011885a0b3a005c02301be1c6c13183570e2a1c6c788855300ed002600880092d96004c00780170d2a12cc00540178012004c34681368027004c00481370966006425884752bae08bc00b88932ce20d24ada4017801208ec009801920da575c11781c32a4e58740978d812b6a03fc50782970e8e23340a04013800604b400495d7026e04bc08084b127623d547948009026e12c40098017286e5c3c7aa83fd0ba1005e0048137025e03fc009822f003e) (q (ReplayFast.packedGroup 2 0xc002800f0e1e0dc2002c0130036002c15c80090022001c9a580050ee632ec36a80851d9600442a7800528aa0344188829508d9004e004801b0022000c003934b0a9e162c002877328aa1d143a6808b197619bc2f7860701a23b2a004c009001708ec00140098036001415c81ef0582003cad74003800a) (ReplayFast.packedGroup 0 0x19007200c400680030c1a0002001c0070022162c58a80110ee6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38457 : (runProg 6 (evenMask 217) (s38457,get4 s38457 0) p38457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h84 h86 h88 h90 h96 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,(R Z6805 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R (R Z4866 u36 36) u100 100),Z7567,(R u15 Z767 15)⟩,⟨Z2007,(R (R Z5541 u90 90) u96 96),Z2007,Z2007⟩,⟨(R u113 Z2744 113),Z6110,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3797,Z6992,Z244⟩,⟨Z1192,(R Z4988 u76 76),Z7693,Z1192⟩,⟨Z2142,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2142,Z2142⟩,⟨Z2987,Z6308,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z437 65),(R Z4120 u76 76),Z7144,(R u65 Z437 65)⟩,⟨Z1447,(R (R Z5128 u36 36) u100 100),Z7839,Z1447⟩,⟨Z2313,Z5822,Z2313,Z2313⟩,⟨Z3197,Z6458,Z3197,Z3197⟩⟩,⟨⟨Z671,(R Z4743 u76 76),Z7465,Z671⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5453,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u44 Z2465 44),Z5988,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3319,Z6588,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3637,Z6847,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u84 Z949 84),Z4893,Z7596,(R u84 Z949 84)⟩,⟨(R u38 Z2034 38),(R Z5577 u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2841 127),Z6139,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,Z7018,(R u15 Z309 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z7721 u118 118),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2167,(R Z5736 u96 96),Z2167,Z2167⟩,⟨(R u63 Z3031 63),(R Z6352 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z478,Z4456,(R Z7172 u118 118),Z478⟩,⟨Z1496,(R (R Z5152 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2347,Z5846,Z2347,Z2347⟩,⟨Z3226,(R Z6487 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z706,Z4764,(R Z7505 u88 88),Z706⟩,⟨(R Z1814 u100 100),Z5483,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2524 49),(R Z6023 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,Z6628,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R Z6899 u118 118),(R u65 Z117 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4915 u76 76),Z7636,(R (R u84 Z1021 84) u88 88)⟩,⟨(R Z2081 u100 100),(R (R Z5615 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2883,(R Z6238 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z356,Z3886,(R Z7091 u88 88),Z356⟩,⟨Z1341,(R Z5041 u76 76),Z7750,Z1341⟩,⟨(R u44 Z2191 44),(R (R Z5761 u36 36) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3091 44),(R Z6388 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4573 u36 36) u100 100),Z7334,(R u15 Z531 15)⟩,⟨(R u86 Z1534 86),Z5180,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2364,Z5865,Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z6520,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4815 u90 90) u96 96),(R Z7523 u88 88),(R u15 Z726 15)⟩,⟨(R Z1922 u102 102),Z5502,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2598 49),Z6051,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z6695 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3758,Z6970,(R u84 Z173 84)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z4966 u76 76) u90 90),Z7663,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2119,(R (R Z5668 u36 36) u100 100),Z2119,Z2119⟩,⟨(R u113 Z2940 113),Z6279,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z392,(R (R Z4065 u76 76) u90 90),Z7117,Z392⟩,⟨Z1390,Z5096,Z7800,Z1390⟩,⟨(R u44 Z2246 44),(R (R Z5777 u36 36) u100 100),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3128 63),Z6416,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4685,(R Z7402 u88 88),Z618⟩,⟨Z1621,(R Z5426 u90 90),Z1621,Z1621⟩,⟨(R Z2395 u102 102),Z5960,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3268 63),Z6548,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4848,(R Z7545 u88 88),(R u79 Z750 79)⟩,⟨(R u38 Z1940 38),(R Z5520 u90 90),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6079,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3536,(R Z6729 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3598,Z6819,(R u1 Z7 1)⟩,⟨(R u79 Z793 79),Z4878,Z7574,(R u79 Z793 79)⟩,⟨Z2015,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2015,Z2015⟩,⟨(R u38 Z2761 38),(R Z6116 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3811,Z6997,(R u38 Z262 38)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z4995 u76 76),Z7697,(R (R Z1205 u20 20) u22 22)⟩,⟨Z2146,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2146,Z2146⟩,⟨Z2992,Z6314,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z4177,(R Z7150 u118 118),(R u65 Z447 65)⟩,⟨Z1468,Z5136,Z1468,Z1468⟩,⟨Z2319,Z5827,Z2319,Z2319⟩,⟨Z3201,Z6464,Z3201,Z3201⟩⟩,⟨⟨Z689,(R Z4747 u76 76),(R Z7489 u88 88),Z689⟩,⟨Z1765,(R Z5460 u96 96),Z1765,Z1765⟩,⟨Z2494,Z5995,Z2494,Z2494⟩,⟨Z3327,Z6599,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z6865,(R u1 Z40 1)⟩,⟨(R u84 Z953 84),Z4898,Z7611,(R u84 Z953 84)⟩,⟨(R u38 Z2044 38),(R Z5583 u90 90),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2850 127),Z6147,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R Z7032 u118 118),(R u79 Z328 79)⟩,⟨Z1291,(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z7730 u118 118),Z1291⟩,⟨Z2171,(R Z5740 u96 96),Z2171,Z2171⟩,⟨(R u127 Z3050 127),(R Z6360 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z484,Z4500,(R Z7309 u88 88),Z484⟩,⟨Z1501,(R (R Z5156 u36 36) u100 100),Z1501,Z1501⟩,⟨Z2351,Z5850,Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z6494,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z712,(R Z4799 u90 90),(R (R Z7510 u88 88) u118 118),Z712⟩,⟨(R u38 Z1873 38),Z5487,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2534 113),Z6030,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z6643,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R Z6946 u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1051 86),(R Z4920 u76 76),(R Z7641 u118 118),(R u86 Z1051 86)⟩,⟨Z2086,Z5640,Z2086,Z2086⟩,⟨(R (R Z2907 u88 88) u118 118),Z6246,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z369,(R Z4005 u96 96),Z7096,Z369⟩,⟨Z1362,(R Z5045 u76 76),Z7755,Z1362⟩,⟨Z2203,(R (R Z5765 u36 36) u100 100),Z2203,Z2203⟩,⟨Z3106,(R (R Z6395 u88 88) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4584 u36 36) u100 100),Z7349,(R u79 Z556 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5187,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u38 Z2368 38),Z5870,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3255 127),(R Z6528 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4822 u90 90),(R Z7528 u88 88),(R u15 Z732 15)⟩,⟨(R u38 Z1928 38),Z5506,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2622 113),Z6059,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z6700,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3762,Z6974,(R u1 Z201 1)⟩,⟨Z1142,(R (R Z4971 u76 76) u90 90),Z7670,Z1142⟩,⟨Z2128,Z5682,Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6284,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z401,(R Z4076 u76 76),Z7121,Z401⟩,⟨Z1395,Z5101,Z7812,Z1395⟩,⟨(R u44 Z2254 44),(R (R Z5781 u36 36) u100 100),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3152 127),Z6436,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4696,Z7413,(R u15 Z622 15)⟩,⟨Z1630,Z5431,Z1630,Z1630⟩,⟨(R Z2399 u102 102),Z5970,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3272 63),Z6558,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4853 u96 96),(R (R Z7550 u88 88) u118 118),(R u79 Z754 79)⟩,⟨(R u38 Z1944 38),(R Z5525 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2678,Z6090,Z2678,Z2678⟩,⟨Z3547,Z6747,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,Z6835,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4884,Z7587,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2024,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2024,Z2024⟩,⟨(R Z2775 u22 22),Z6123,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z276 86),Z3829,Z7001,(R u86 Z276 86)⟩,⟨Z1254,(R (R Z5004 u76 76) u96 96),Z7706,Z1254⟩,⟨(R u44 Z2150 44),(R Z5727 u96 96),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3012 u114 114),Z6336,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z455,Z4348,Z7157,Z455⟩,⟨Z1478,(R Z5143 u96 96),Z1478,Z1478⟩,⟨Z2329,Z5833,Z2329,Z2329⟩,⟨Z3210,Z6470,Z3210,Z3210⟩⟩,⟨⟨Z693,Z4753,(R Z7495 u88 88),Z693⟩,⟨(R Z1788 u36 36),(R (R Z5465 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2503 u108 108),Z6003,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3353,Z6615,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R Z6881 u118 118),(R u1 Z89 1)⟩,⟨(R u84 (R u82 Z999 82) 84),Z4902,Z7617,(R u84 (R u82 Z999 82) 84)⟩,⟨Z2064,(R (R (R Z5598 u36 36) u96 96) u100 100),Z2064,Z2064⟩,⟨Z2866,Z6158,Z2866,Z2866⟩⟩,⟨⟨(R u79 Z340 79),Z3876,Z7071,(R u79 Z340 79)⟩,⟨Z1298,(R Z5029 u76 76),(R Z7739 u118 118),Z1298⟩,⟨Z2181,(R Z5745 u96 96),Z2181,Z2181⟩,⟨(R u127 Z3061 127),(R Z6366 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4525 u96 96),(R Z7316 u88 88),(R (R Z507 u66 66) u76 76)⟩,⟨Z1507,Z5169,Z1507,Z1507⟩,⟨(R u38 Z2356 38),Z5857,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3238 63),Z6500,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R (R Z4803 u36 36) u100 100),(R Z7514 u88 88),Z716⟩,⟨Z1897,Z5493,Z1897,Z1897⟩,⟨(R u49 Z2542 49),Z6039,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z6663,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3729,(R Z6951 u88 88),Z141⟩,⟨(R u86 Z1058 86),(R (R (R Z4956 u36 36) u76 76) u100 100),Z7645,(R u86 Z1058 86)⟩,⟨Z2107,(R Z5655 u96 96),Z2107,Z2107⟩,⟨(R (R Z2911 u88 88) u118 118),Z6254,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z376,Z4024,Z7108,Z376⟩,⟨Z1367,(R Z5051 u76 76),Z7763,Z1367⟩,⟨Z2231,(R (R Z5769 u36 36) u100 100),Z2231,Z2231⟩,⟨(R Z3118 u108 108),Z6402,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u44 Z569 44),Z4636,(R Z7360 u118 118),(R u44 Z569 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5191,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2378,Z5890,Z2378,Z2378⟩,⟨(R u127 Z3259 127),Z6535,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4828 u36 36) u100 100),(R Z7533 u88 88),(R u79 Z742 79)⟩,⟨(R u38 Z1932 38),(R (R Z5510 u90 90) u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2633 113),Z6064,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,Z6706,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3767,(R Z6980 u118 118),(R u65 Z225 65)⟩,⟨Z1174,(R (R Z4975 u76 76) u90 90),(R Z7683 u118 118),Z1174⟩,⟨Z2134,Z5698,Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6290,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4081 u36 36) u76 76) u100 100),Z7127,(R Z405 u88 88)⟩,⟨Z1401,(R Z5107 u90 90),(R Z7817 u118 118),Z1401⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5785 u36 36) u100 100),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3163 127),(R Z6444 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4732,(R Z7432 u118 118),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5440,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5976 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6563 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4857 u96 96),(R (R Z7555 u88 88) u118 118),(R u15 Z759 15)⟩,⟨Z1983,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),Z1983,Z1983⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6095 u118 118),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3561,(R Z6793 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,Z6841,(R u65 Z27 65)⟩,⟨(R Z939 u20 20),Z4889,Z7591,(R Z939 u20 20)⟩,⟨Z2029,(R Z5569 u90 90),Z2029,Z2029⟩,⟨(R u63 Z2826 63),Z6131,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3847,Z7012,Z300⟩,⟨Z1277,(R (R Z5008 u76 76) u96 96),Z7714,Z1277⟩,⟨Z2154,(R Z5732 u96 96),Z2154,Z2154⟩,⟨(R (R Z3017 u90 90) u114 114),Z6346,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨Z465,(R Z4408 u90 90),(R Z7168 u118 118),Z465⟩,⟨Z1490,(R Z5147 u96 96),Z1490,Z1490⟩,⟨Z2342,Z5839,Z2342,Z2342⟩,⟨Z3219,Z6480,Z3219,Z3219⟩⟩,⟨⟨Z697,(R (R Z4758 u36 36) u100 100),(R Z7501 u88 88),Z697⟩,⟨Z1809,(R (R Z5469 u36 36) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2511 49),Z6015,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,(R Z6622 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,Z6891,(R u1 Z103 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z4909 u76 76),(R Z7632 u118 118),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5607 u96 96),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2875,(R Z6164 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R Z7085 u88 88),(R u79 Z346 79)⟩,⟨Z1307,(R Z5036 u76 76),Z7745,Z1307⟩,⟨(R Z2186 u108 108),(R Z5749 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3085 44),(R Z6375 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z512,(R (R Z4564 u36 36) u100 100),Z7322,Z512⟩,⟨Z1516,Z5175,Z1516,Z1516⟩,⟨Z2360,Z5861,Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z6510,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,Z4811,(R Z7519 u88 88),Z720⟩,⟨Z1917,Z5498,Z1917,Z1917⟩,⟨(R u49 Z2547 49),Z6044,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z6671,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3739,(R (R Z6957 u88 88) u118 118),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1075 u81 81),(R Z4961 u76 76),(R Z7650 u118 118),(R Z1075 u81 81)⟩,⟨Z2112,(R Z5660 u96 96),Z2112,Z2112⟩,⟨(R u49 Z2926 49),Z6264,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z380,(R Z4049 u76 76),Z7112,Z380⟩,⟨Z1381,(R Z5088 u90 90),Z7767,Z1381⟩,⟨(R Z2240 u108 108),(R (R Z5773 u36 36) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),Z6410,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u44 Z580 44),Z4660,(R Z7395 u118 118),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2386,Z5954,Z2386,Z2386⟩,⟨(R u127 Z3263 127),Z6540,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4838 u96 96),(R Z7539 u88 88),(R u79 Z746 79)⟩,⟨(R u38 Z1936 38),(R Z5516 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2645,Z6070,Z2645,Z2645⟩,⟨Z3519,(R Z6712 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3774,Z6984,(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),(R (R Z4980 u76 76) u96 96),Z7688,(R Z1180 u88 88)⟩,⟨(R u44 Z2138 44),Z5706,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2978,Z6298,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R Z4100 u76 76),Z7133,(R u1 Z414 1)⟩,⟨Z1410,(R Z5112 u90 90),Z7829,Z1410⟩,⟨Z2300,Z5817,Z2300,Z2300⟩,⟨Z3177,Z6452,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R Z4738 u76 76),Z7450,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5447,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5983,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z6568,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4862 u36 36) u100 100),(R Z7563 u88 88),(R u15 Z763 15)⟩,⟨Z2001,(R (R Z5537 u90 90) u96 96),Z2001,Z2001⟩,⟨(R u49 Z2719 49),Z6100,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z6797 u88 88),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z6808,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R (R Z4867 u36 36) u100 100),Z7568,(R u15 Z768 15)⟩,⟨Z2009,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2009,Z2009⟩,⟨(R u113 Z2745 113),Z6112,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3799,Z6993,Z247⟩,⟨Z1202,(R Z4989 u76 76),Z7694,Z1202⟩,⟨Z2143,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2143,Z2143⟩,⟨Z2989,Z6310,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4152 u36 36) u100 100),Z7146,(R u65 Z440 65)⟩,⟨Z1452,Z5131,(R Z7852 u118 118),Z1452⟩,⟨Z2316,Z5824,Z2316,Z2316⟩,⟨Z3198,Z6459,Z3198,Z3198⟩⟩,⟨⟨Z677,(R Z4744 u76 76),Z7467,Z677⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R Z5454 u36 36) u96 96) u100 100),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u44 Z2466 44),Z5990,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3320,(R Z6594 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z6856,(R u1 Z36 1)⟩,⟨(R u84 Z950 84),Z4895,Z7608,(R u84 Z950 84)⟩,⟨Z2038,(R Z5578 u90 90),Z2038,Z2038⟩,⟨(R u127 Z2846 127),Z6140,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R Z7020 u118 118),(R u15 Z315 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5014 u36 36) u76 76) u100 100),Z7727,(R (R Z1286 u81 81) u90 90)⟩,⟨Z2168,(R Z5737 u96 96),Z2168,Z2168⟩,⟨(R u63 Z3037 63),(R Z6354 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z481,Z4464,(R Z7293 u88 88),Z481⟩,⟨Z1497,(R (R Z5153 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2348,Z5847,Z2348,Z2348⟩,⟨(R Z3227 u118 118),(R Z6488 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z707,Z4765,(R Z7506 u88 88),Z707⟩,⟨(R Z1815 u100 100),Z5484,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2530 113),Z6026,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z6631,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,Z6900,(R u65 Z118 65)⟩,⟨Z1023,(R Z4917 u76 76),Z7637,Z1023⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5616 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2884,(R Z6240 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z359,(R Z3993 u90 90),(R (R Z7093 u88 88) u118 118),Z359⟩,⟨Z1343,(R Z5042 u76 76),Z7751,Z1343⟩,⟨(R u44 Z2193 44),(R (R Z5762 u36 36) u100 100),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3093,(R Z6390 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4575 u36 36) u100 100),(R Z7341 u118 118),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),Z5183,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u38 Z2365 38),Z5867,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3252 127),Z6522,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z7524 u88 88),(R u15 Z728 15)⟩,⟨Z1923,Z5503,Z1923,Z1923⟩,⟨(R u49 Z2609 49),Z6052,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3462,(R Z6696 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z3759,Z6971,(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z4967 u76 76) u90 90),Z7664,(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2121,(R (R Z5669 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z6280,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z394,(R (R Z4067 u76 76) u90 90),Z7118,Z394⟩,⟨Z1392,Z5098,(R Z7801 u118 118),Z1392⟩,⟨(R u44 Z2248 44),(R (R Z5778 u36 36) u100 100),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3136 63),Z6423,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4688,(R Z7404 u88 88),(R u15 Z619 15)⟩,⟨Z1627,(R Z5427 u90 90),Z1627,Z1627⟩,⟨(R Z2396 u102 102),Z5966,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3269 63),Z6555,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4849 u36 36) u96 96) u100 100),(R Z7546 u88 88),(R u79 Z751 79)⟩,⟨(R u38 Z1941 38),(R (R Z5521 u90 90) u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6080,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3542,(R Z6734 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z6827 u118 118),(R u1 Z8 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4881,Z7577,(R (R Z810 u76 76) u96 96)⟩,⟨Z2016,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2016,Z2016⟩,⟨(R u38 Z2765 38),Z6119,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u38 Z265 38),Z3813,Z6998,(R u38 Z265 38)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z4996 u76 76),Z7701,(R (R Z1208 u20 20) u22 22)⟩,⟨(R u44 Z2147 44),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2994,Z6318,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z449 65),Z4179,Z7151,(R u65 Z449 65)⟩,⟨Z1469,Z5137,Z1469,Z1469⟩,⟨Z2326,Z5829,Z2326,Z2326⟩,⟨Z3202,Z6466,Z3202,Z3202⟩⟩,⟨⟨Z690,(R Z4748 u76 76),(R Z7490 u88 88),Z690⟩,⟨Z1783,(R Z5461 u96 96),Z1783,Z1783⟩,⟨Z2495,Z5996,Z2495,Z2495⟩,⟨Z3328,Z6600,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z6866,(R u1 Z42 1)⟩,⟨Z960,Z4899,Z7614,Z960⟩,⟨(R u38 Z2045 38),(R Z5585 u90 90),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2852 127),Z6148,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R Z7036 u118 118),(R u79 Z331 79)⟩,⟨Z1292,(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z7732 u118 118),Z1292⟩,⟨Z2172,(R Z5741 u96 96),Z2172,Z2172⟩,⟨(R u127 Z3051 127),(R Z6362 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z485,Z4508,(R Z7310 u88 88),Z485⟩,⟨Z1503,Z5165,Z1503,Z1503⟩,⟨Z2352,Z5851,Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z6495,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z713,Z4800,(R Z7511 u88 88),Z713⟩,⟨(R u38 Z1874 38),Z5490,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2535 113),Z6031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R Z6647 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z6947 u88 88),(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),(R (R Z4952 u76 76) u90 90),Z7642,(R u86 Z1052 86)⟩,⟨Z2089,Z5650,Z2089,Z2089⟩,⟨(R (R Z2908 u88 88) u118 118),Z6248,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z370,(R Z4008 u96 96),Z7097,Z370⟩,⟨Z1363,(R Z5046 u76 76),Z7756,Z1363⟩,⟨Z2204,(R (R Z5766 u36 36) u100 100),Z2204,Z2204⟩,⟨Z3108,(R (R Z6396 u88 88) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4585 u36 36) u100 100),(R Z7351 u118 118),(R u79 Z557 79)⟩,⟨Z1553,Z5188,Z1553,Z1553⟩,⟨Z2371,Z5874,Z2371,Z2371⟩,⟨(R u127 Z3256 127),Z6530,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4823 u90 90),(R (R Z7529 u88 88) u118 118),(R u15 Z734 15)⟩,⟨(R u38 Z1929 38),Z5507,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2623 113),Z6060,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z6702 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3763,Z6975,(R u1 Z211 1)⟩,⟨Z1153,(R (R Z4972 u76 76) u90 90),(R Z7671 u118 118),Z1153⟩,⟨Z2130,Z5689,Z2130,Z2130⟩,⟨(R u113 Z2953 113),(R Z6286 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4077 u76 76) u96 96),Z7124,(R Z402 u88 88)⟩,⟨Z1397,(R Z5103 u90 90),(R Z7813 u118 118),Z1397⟩,⟨(R u44 Z2255 44),(R (R Z5782 u36 36) u100 100),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3153 127),Z6438,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4704,Z7422,(R u15 Z634 15)⟩,⟨Z1631,(R Z5432 u96 96),Z1631,Z1631⟩,⟨(R Z2400 u102 102),Z5971,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3273 63),Z6559,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4854 u96 96),(R Z7551 u88 88),(R u79 Z755 79)⟩,⟨(R u38 Z1946 38),(R Z5528 u90 90),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u84 Z2680 84),Z6091,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3551,Z6768,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,Z6836,(R u1 Z18 1)⟩,⟨Z917,Z4885,Z7588,Z917⟩,⟨Z2025,(R Z5560 u90 90),Z2025,Z2025⟩,⟨Z2806,Z6124,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),Z3830,(R Z7007 u118 118),(R u86 Z281 86)⟩,⟨Z1260,(R (R Z5005 u76 76) u96 96),Z7708,Z1260⟩,⟨(R u44 Z2151 44),(R Z5729 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3013 u90 90) u114 114),Z6338,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z459,Z4356,Z7159,Z459⟩,⟨Z1479,(R Z5144 u96 96),Z1479,Z1479⟩,⟨Z2330,Z5835,Z2330,Z2330⟩,⟨Z3213,Z6472,Z3213,Z3213⟩⟩,⟨⟨Z694,(R Z4754 u90 90),(R Z7497 u88 88),Z694⟩,⟨(R Z1789 u36 36),(R (R Z5466 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2504,Z6007,Z2504,Z2504⟩,⟨Z3355,Z6616,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R Z6887 u88 88),(R u1 Z90 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z4903,Z7629,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2065,(R Z5604 u96 96),Z2065,Z2065⟩,⟨Z2870,Z6159,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z341 79),Z3877,Z7081,(R u79 Z341 79)⟩,⟨Z1300,(R Z5030 u76 76),Z7741,Z1300⟩,⟨Z2182,(R Z5746 u96 96),Z2182,Z2182⟩,⟨(R u127 Z3062 127),(R Z6370 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z4527 u96 96),(R Z7317 u88 88),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1510,Z5172,Z1510,Z1510⟩,⟨(R u38 Z2357 38),Z5858,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3239 63),Z6502,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z717,Z4806,(R Z7515 u88 88),Z717⟩,⟨Z1911,Z5495,Z1911,Z1911⟩,⟨(R u49 Z2543 49),Z6040,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R Z6667 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3732,(R Z6952 u88 88),Z152⟩,⟨(R u86 Z1059 86),(R Z4958 u76 76),Z7646,(R u86 Z1059 86)⟩,⟨Z2108,(R Z5656 u96 96),Z2108,Z2108⟩,⟨Z2912,Z6255,Z2912,Z2912⟩⟩,⟨⟨Z377,Z4036,Z7109,Z377⟩,⟨Z1369,(R Z5052 u76 76),(R Z7764 u118 118),Z1369⟩,⟨(R Z2236 u108 108),(R (R Z5770 u36 36) u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,Z6404,Z3119,Z3119⟩⟩,⟨⟨Z573,Z4644,Z7374,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5418 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2380,(R Z5899 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3260 127),Z6536,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4831,(R Z7535 u88 88),(R u79 Z743 79)⟩,⟨(R u38 Z1933 38),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2634 113),Z6066,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z6707,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3769,Z6981,(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),(R (R Z4976 u76 76) u90 90),Z7684,(R Z1176 u88 88)⟩,⟨Z2135,Z5700,Z2135,Z2135⟩,⟨Z2961,Z6292,Z2961,Z2961⟩⟩,⟨⟨Z406,(R (R (R Z4084 u36 36) u76 76) u100 100),Z7129,Z406⟩,⟨Z1404,(R Z5108 u90 90),Z7819,Z1404⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z5786 u36 36) u100 100),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3164 127),Z6446,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4733 u76 76),Z7434,(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5978,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6564 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4858 u96 96),(R Z7556 u88 88),(R u15 Z760 15)⟩,⟨Z1989,(R (R Z5534 u90 90) u96 96),Z1989,Z1989⟩,⟨Z2700,(R Z6096 u118 118),Z2700,Z2700⟩,⟨Z3563,(R Z6794 u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,Z6844,(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z4890,Z7593,(R Z940 u20 20)⟩,⟨Z2030,(R Z5571 u90 90),Z2030,Z2030⟩,⟨(R u127 Z2834 127),Z6132,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3848,Z7013,(R u15 Z302 15)⟩,⟨Z1280,(R (R Z5009 u76 76) u96 96),Z7715,Z1280⟩,⟨Z2155,(R Z5733 u96 96),Z2155,Z2155⟩,⟨Z3018,Z6348,Z3018,Z3018⟩⟩,⟨⟨Z471,(R Z4419 u90 90),Z7169,Z471⟩,⟨Z1492,(R (R Z5149 u36 36) u100 100),Z1492,Z1492⟩,⟨Z2343,Z5840,Z2343,Z2343⟩,⟨Z3222,Z6482,Z3222,Z3222⟩⟩,⟨⟨Z702,Z4760,(R Z7502 u88 88),Z702⟩,⟨Z1811,(R (R Z5470 u36 36) u100 100),Z1811,Z1811⟩,⟨(R u49 Z2514 49),Z6016,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R Z6623 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,Z6893,(R u1 Z104 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z4910 u76 76) u96 96),Z7633,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5610 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2877,Z6166,Z2877,Z2877⟩⟩,⟨⟨Z349,Z3881,(R Z7087 u88 88),Z349⟩,⟨(R Z1310 u18 18),(R Z5038 u76 76),(R Z7746 u118 118),(R Z1310 u18 18)⟩,⟨Z2187,(R Z5750 u96 96),Z2187,Z2187⟩,⟨Z3086,(R Z6378 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4565 u36 36) u100 100),Z7331,(R u15 Z518 15)⟩,⟨Z1519,Z5176,Z1519,Z1519⟩,⟨Z2361,Z5862,Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z6512,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,Z4812,(R (R Z7520 u88 88) u118 118),Z721⟩,⟨(R Z1918 u102 102),Z5499,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2549 49),(R Z6046 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,Z6672,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3742,(R Z6958 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4962 u76 76),Z7651,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2113,(R Z5661 u96 96),Z2113,Z2113⟩,⟨(R u49 Z2927 49),Z6268,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z383,(R Z4051 u76 76),Z7114,Z383⟩,⟨Z1382,Z5090,(R Z7768 u118 118),Z1382⟩,⟨Z2241,(R (R Z5774 u36 36) u100 100),Z2241,Z2241⟩,⟨(R Z3123 u108 108),Z6411,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u44 Z581 44),Z4668,(R Z7399 u88 88),(R u44 Z581 44)⟩,⟨Z1617,(R Z5423 u90 90),Z1617,Z1617⟩,⟨Z2387,Z5955,Z2387,Z2387⟩,⟨(R u63 Z3265 63),Z6542,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4839 u36 36) u100 100),(R Z7542 u88 88),(R u79 Z747 79)⟩,⟨(R u38 Z1937 38),(R Z5517 u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2647,Z6071,Z2647,Z2647⟩,⟨Z3521,Z6719,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3793,Z6985,(R u65 Z237 65)⟩,⟨Z1181,(R (R (R Z4981 u36 36) u76 76) u100 100),Z7689,Z1181⟩,⟨(R u44 Z2139 44),Z5707,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2981,Z6302,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z415 1),(R Z4104 u76 76),Z7134,(R u1 Z415 1)⟩,⟨Z1413,(R Z5114 u90 90),(R Z7830 u118 118),Z1413⟩,⟨Z2303,Z5818,Z2303,Z2303⟩,⟨Z3194,Z6454,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R Z4739 u76 76),(R Z7451 u118 118),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5449,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5984,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u96 96),Z6571,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4863 u36 36) u100 100),(R (R Z7564 u88 88) u118 118),(R u15 Z764 15)⟩,⟨Z2002,(R (R Z5538 u90 90) u96 96),Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z6106,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3574,(R Z6799 u88 88),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z6817,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4876,Z7569,(R u79 Z786 79)⟩,⟨Z2010,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2010,Z2010⟩,⟨(R Z2750 u118 118),(R Z6114 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u38 Z251 38),Z3800,Z6994,(R u38 Z251 38)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z4991 u76 76) u96 96),(R Z7695 u118 118),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2144,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2144,Z2144⟩,⟨Z2990,Z6311,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4168,Z7148,(R u65 Z441 65)⟩,⟨Z1454,Z5134,Z1454,Z1454⟩,⟨Z2317,Z5825,Z2317,Z2317⟩,⟨Z3199,Z6460,Z3199,Z3199⟩⟩,⟨⟨Z682,(R Z4745 u76 76),Z7470,Z682⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R Z5457 u96 96),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u44 Z2467 44),Z5991,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3324,(R Z6595 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z6860,(R u1 Z37 1)⟩,⟨(R u84 Z951 84),Z4896,Z7609,(R u84 Z951 84)⟩,⟨Z2039,(R Z5580 u90 90),Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6143,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,Z7021,(R u15 Z318 15)⟩,⟨(R Z1287 u81 81),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z7728 u118 118),(R Z1287 u81 81)⟩,⟨Z2169,(R Z5738 u96 96),Z2169,Z2169⟩,⟨(R u127 Z3045 127),(R Z6356 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z482,(R (R Z4476 u36 36) u100 100),(R Z7307 u88 88),Z482⟩,⟨Z1499,(R (R Z5154 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2349,Z5848,Z2349,Z2349⟩,⟨(R Z3228 u118 118),Z6490,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z708,Z4766,(R Z7508 u88 88),Z708⟩,⟨Z1817,Z5485,Z1817,Z1817⟩,⟨(R u113 Z2531 113),Z6027,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,Z6638,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,Z6920,(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R Z4918 u76 76),Z7639,(R Z1046 u22 22)⟩,⟨Z2083,Z5636,Z2083,Z2083⟩,⟨Z2891,Z6242,Z2891,Z2891⟩⟩,⟨⟨Z365,(R Z3996 u90 90),(R Z7094 u88 88),Z365⟩,⟨Z1345,(R Z5043 u76 76),(R Z7752 u118 118),Z1345⟩,⟨(R u44 Z2197 44),(R (R Z5763 u36 36) u100 100),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3099,(R (R Z6393 u88 88) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4576 u36 36) u100 100),Z7343,(R u79 Z551 79)⟩,⟨Z1536,Z5184,Z1536,Z1536⟩,⟨(R u38 Z2366 38),Z5868,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3253 127),(R Z6526 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4819 u90 90),(R Z7525 u88 88),(R u15 Z730 15)⟩,⟨(R u38 Z1925 38),Z5504,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2610 49),Z6054,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z6698,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z194,Z3760,Z6972,Z194⟩,⟨Z1129,(R (R (R Z4968 u76 76) u90 90) u96 96),(R Z7665 u118 118),Z1129⟩,⟨Z2122,(R (R Z5670 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u113 Z2946 113),Z6282,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z397,(R (R Z4068 u76 76) u90 90),Z7119,Z397⟩,⟨Z1393,Z5099,Z7805,Z1393⟩,⟨(R u44 Z2249 44),(R (R Z5779 u36 36) u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3140 63),Z6428,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4692,(R Z7407 u88 88),(R u15 Z620 15)⟩,⟨Z1628,(R Z5428 u90 90),Z1628,Z1628⟩,⟨Z2397,Z5967,Z2397,Z2397⟩,⟨(R u63 Z3270 63),Z6556,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4851 u96 96),(R Z7548 u88 88),(R u79 Z752 79)⟩,⟨(R u38 Z1942 38),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6087,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3545,Z6736,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z6829,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4882,Z7581,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2019,Z2019⟩,⟨(R u38 Z2767 38),Z6120,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z268 u22 22),Z3823,(R Z6999 u118 118),(R Z268 u22 22)⟩,⟨Z1235,(R Z5001 u76 76),(R Z7703 u118 118),Z1235⟩,⟨(R u44 Z2148 44),(R Z5725 u96 96),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2997,Z6326,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7155,(R u65 Z450 65)⟩,⟨Z1470,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1470,Z1470⟩,⟨Z2327,Z5830,Z2327,Z2327⟩,⟨Z3203,Z6467,Z3203,Z3203⟩⟩,⟨⟨Z691,(R Z4749 u76 76),(R Z7491 u88 88),Z691⟩,⟨(R Z1786 u36 36),(R Z5462 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2501 u108 108),Z5999,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3351,Z6603,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z6867 u118 118),(R u1 Z44 1)⟩,⟨(R Z969 u81 81),Z4900,Z7615,(R Z969 u81 81)⟩,⟨(R u38 Z2046 38),(R Z5587 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2855,Z6155,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3874,Z7057,(R u79 Z334 79)⟩,⟨Z1294,(R (R (R Z5019 u36 36) u76 76) u100 100),Z7733,Z1294⟩,⟨Z2179,(R Z5743 u96 96),Z2179,Z2179⟩,⟨(R u127 Z3056 127),(R Z6363 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,(R (R (R Z4513 u36 36) u96 96) u100 100),(R Z7312 u88 88),Z492⟩,⟨Z1504,Z5166,Z1504,Z1504⟩,⟨Z2354,Z5853,Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z6496,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,Z4801,(R Z7512 u88 88),Z714⟩,⟨(R u38 Z1875 38),Z5491,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2537 113),Z6032,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,Z6651,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,(R Z6948 u88 88),(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),(R Z4954 u76 76),Z7643,(R u86 Z1053 86)⟩,⟨Z2104,Z5652,Z2104,Z2104⟩,⟨(R (R Z2909 u88 88) u118 118),Z6250,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z372,(R (R Z4012 u36 36) u100 100),Z7106,Z372⟩,⟨Z1364,(R Z5047 u76 76),(R Z7757 u118 118),Z1364⟩,⟨Z2229,(R (R Z5767 u36 36) u100 100),Z2229,Z2229⟩,⟨Z3110,(R Z6398 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4587 u36 36) u100 100),Z7355,(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5189,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2375,Z5878,Z2375,Z2375⟩,⟨(R u127 Z3257 127),Z6532,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4825 u90 90),(R Z7530 u88 88),(R u15 Z735 15)⟩,⟨(R u38 Z1930 38),Z5508,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2624 113),Z6062,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z6703 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3764,Z6978,(R u1 Z213 1)⟩,⟨Z1154,(R (R Z4973 u76 76) u90 90),Z7672,Z1154⟩,⟨Z2131,Z5691,Z2131,Z2131⟩,⟨(R u113 Z2955 113),(R Z6287 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4079 u76 76) u96 96),Z7125,(R Z403 u88 88)⟩,⟨Z1398,(R (R Z5104 u90 90) u96 96),(R Z7815 u118 118),Z1398⟩,⟨(R u44 Z2258 44),(R (R Z5783 u36 36) u100 100),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3154 127),(R Z6442 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4716,Z7423,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5433 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2401,(R Z5974 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z6560,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4855 u96 96),(R Z7553 u88 88),(R u79 Z757 79)⟩,⟨(R u38 Z1948 38),(R Z5529 u90 90),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u84 Z2682 84),Z6092,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3553,(R Z6779 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R Z6837 u118 118),(R u65 Z24 65)⟩,⟨Z935,Z4886,Z7589,Z935⟩,⟨Z2027,(R Z5567 u90 90),Z2027,Z2027⟩,⟨(R u63 Z2814 63),Z6126,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3832,Z7009,(R u86 Z287 86)⟩,⟨Z1273,(R (R Z5006 u76 76) u96 96),Z7709,Z1273⟩,⟨(R u44 Z2152 44),(R Z5730 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6342 u118 118),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨Z460,Z4364,(R Z7161 u118 118),Z460⟩,⟨Z1480,(R Z5145 u96 96),Z1480,Z1480⟩,⟨Z2338,Z5836,Z2338,Z2338⟩,⟨Z3215,Z6478,Z3215,Z3215⟩⟩,⟨⟨Z695,Z4756,(R (R Z7499 u88 88) u118 118),Z695⟩,⟨Z1791,(R (R Z5467 u36 36) u100 100),Z1791,Z1791⟩,⟨(R Z2505 u108 108),Z6008,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3357,Z6618,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z6889,(R u1 Z91 1)⟩,⟨(R u84 Z1005 84),(R Z4906 u76 76),(R Z7630 u118 118),(R u84 Z1005 84)⟩,⟨Z2066,(R Z5605 u96 96),Z2066,Z2066⟩,⟨Z2871,(R Z6162 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z3878,(R Z7083 u88 88),(R u79 Z343 79)⟩,⟨Z1301,(R Z5031 u76 76),Z7742,Z1301⟩,⟨(R Z2183 u108 108),(R Z5747 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6372 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4548 u96 96),(R (R Z7318 u88 88) u118 118),(R (R Z510 u66 66) u90 90)⟩,⟨Z1512,Z5173,Z1512,Z1512⟩,⟨Z2358,Z5859,Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z6504,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z718,Z4807,(R Z7516 u88 88),Z718⟩,⟨Z1912,Z5496,Z1912,Z1912⟩,⟨(R u49 Z2544 49),Z6042,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z6668 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3733,(R Z6955 u88 88),(R Z162 u20 20)⟩,⟨Z1063,(R Z4959 u76 76),Z7648,Z1063⟩,⟨Z2109,(R Z5658 u96 96),Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6256,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z378,Z4044,Z7110,Z378⟩,⟨Z1370,(R Z5053 u76 76),Z7765,Z1370⟩,⟨(R Z2237 u108 108),(R (R Z5771 u36 36) u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),Z6406,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z574 44),Z4652,Z7380,(R u44 Z574 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2381,Z5911,Z2381,Z2381⟩,⟨(R u127 Z3261 127),Z6538,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4835,(R Z7536 u88 88),(R u79 Z744 79)⟩,⟨(R u38 Z1934 38),(R Z5514 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2635 113),Z6067,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R Z6710 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3771,Z6982,(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R (R Z4977 u76 76) u90 90),(R Z7685 u118 118),(R Z1177 u88 88)⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨Z2965,(R Z6294 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),(R Z4092 u76 76),Z7130,(R u1 Z408 1)⟩,⟨Z1406,(R Z5110 u90 90),Z7820,Z1406⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z5787 u36 36) u100 100),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3165 127),Z6448,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4736 u76 76),Z7440,(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5443 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5980,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z6566,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4860 u36 36) u100 100),(R Z7561 u88 88),(R u15 Z761 15)⟩,⟨Z1990,(R (R Z5535 u90 90) u96 96),Z1990,Z1990⟩,⟨(R u49 Z2706 49),Z6098,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3564,(R Z6795 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3633,Z6845,(R u65 Z30 65)⟩,⟨(R Z941 u20 20),Z4891,Z7594,(R Z941 u20 20)⟩,⟨(R u38 Z2032 38),(R Z5572 u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2837 127),Z6135,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3849,(R Z7014 u118 118),(R u15 Z305 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5010 u76 76) u96 96),(R Z7716 u118 118),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2156,(R Z5734 u96 96),Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z6350 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z472,(R Z4428 u96 96),(R Z7170 u118 118),Z472⟩,⟨Z1494,(R (R Z5150 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2344,Z5841,Z2344,Z2344⟩,⟨(R Z3224 u118 118),Z6483,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z703,Z4761,(R Z7503 u88 88),Z703⟩,⟨(R Z1812 u100 100),(R (R Z5471 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2515 49),Z6019,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R Z6624 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z6894,(R u65 Z115 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R (R Z4911 u36 36) u76 76) u100 100),Z7634,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5613 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2878,Z6168,Z2878,Z2878⟩⟩,⟨⟨Z353,Z3882,(R Z7088 u88 88),Z353⟩,⟨Z1311,(R Z5039 u76 76),Z7747,Z1311⟩,⟨(R Z2188 u108 108),(R Z5751 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3087 44),(R Z6380 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4568 u36 36) u100 100),Z7332,(R u15 Z519 15)⟩,⟨(R Z1522 u22 22),Z5177,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u38 Z2362 38),Z5863,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3249 127),Z6518,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,(R Z4813 u90 90),(R Z7521 u88 88),Z722⟩,⟨(R Z1919 u102 102),Z5500,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2594,(R Z6048 u88 88),Z2594,Z2594⟩,⟨Z3456,Z6690,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3747,Z6968,(R (R Z166 u20 20) u36 36)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4964 u76 76),(R Z7658 u118 118),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2115,(R Z5662 u96 96),Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z6272,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z386,(R Z4052 u76 76),Z7115,Z386⟩,⟨Z1388,(R Z5091 u96 96),(R Z7774 u118 118),Z1388⟩,⟨(R u44 Z2243 44),(R (R Z5775 u36 36) u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3124,Z6412,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z585 44),Z4676,(R Z7400 u88 88),(R u44 Z585 44)⟩,⟨Z1619,(R Z5424 u90 90),Z1619,Z1619⟩,⟨Z2390,Z5956,Z2390,Z2390⟩,⟨(R u63 Z3266 63),Z6543,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4842,(R Z7543 u88 88),(R u79 Z748 79)⟩,⟨(R u38 Z1938 38),(R Z5518 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2668 u36 36),Z6072,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3524,Z6721,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3794,Z6986,(R u65 Z238 65)⟩,⟨Z1190,(R Z4984 u76 76),Z7690,Z1190⟩,⟨(R u44 Z2140 44),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2984,Z6304,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z426 1),(R Z4108 u76 76),(R Z7135 u118 118),(R u1 Z426 1)⟩,⟨(R u84 Z1429 84),Z5120,Z7831,(R u84 Z1429 84)⟩,⟨Z2304,Z5819,Z2304,Z2304⟩,⟨Z3195,Z6455,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4740 u76 76) u96 96),Z7462,(R u79 Z660 79)⟩,⟨Z1712,Z5450,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5986,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z6580,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4864 u36 36) u100 100),(R Z7565 u88 88),(R u15 Z765 15)⟩,⟨Z2004,(R (R Z5539 u90 90) u96 96),Z2004,Z2004⟩,⟨(R u113 Z2739 113),Z6107,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z6802 u88 88),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z6818,(R u1 Z6 1)⟩,⟨(R u79 Z788 79),Z4877,Z7571,(R u79 Z788 79)⟩,⟨Z2013,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2013,Z2013⟩,⟨Z2755,(R Z6115 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u38 Z256 38),Z3810,Z6995,(R u38 Z256 38)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R (R Z4992 u36 36) u76 76) u100 100),Z7696,(R (R Z1204 u20 20) u22 22)⟩,⟨Z2145,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2145,Z2145⟩,⟨Z2991,Z6312,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),Z4176,Z7149,(R u65 Z446 65)⟩,⟨Z1455,Z5135,Z1455,Z1455⟩,⟨Z2318,Z5826,Z2318,Z2318⟩,⟨Z3200,Z6462,Z3200,Z3200⟩⟩,⟨⟨Z688,(R Z4746 u76 76),Z7471,Z688⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z5458 u96 96),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨Z2478,Z5992,Z2478,Z2478⟩,⟨Z3325,(R Z6596 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z6861 u118 118),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z4897,(R Z7610 u118 118),(R u84 Z952 84)⟩,⟨Z2040,(R Z5581 u90 90),Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6146,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R Z7025 u118 118),(R u15 Z320 15)⟩,⟨Z1289,(R (R (R Z5016 u36 36) u76 76) u100 100),Z7729,Z1289⟩,⟨Z2170,(R Z5739 u96 96),Z2170,Z2170⟩,⟨(R u127 Z3049 127),(R Z6358 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z483,Z4492,(R Z7308 u88 88),Z483⟩,⟨Z1500,(R (R Z5155 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u38 Z2350 38),Z5849,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3229 u118 118),Z6492,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z710,Z4767,(R Z7509 u88 88),Z710⟩,⟨Z1871,Z5486,Z1871,Z1871⟩,⟨(R u113 Z2532 113),Z6028,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z6639,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,Z6934,(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R Z4919 u76 76),Z7640,(R Z1048 u22 22)⟩,⟨Z2084,Z5639,Z2084,Z2084⟩,⟨Z2902,Z6244,Z2902,Z2902⟩⟩,⟨⟨Z366,Z3997,Z7095,Z366⟩,⟨Z1356,(R Z5044 u76 76),Z7753,Z1356⟩,⟨(R u44 Z2198 44),(R (R Z5764 u36 36) u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3101,(R (R Z6394 u88 88) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4580 u36 36) u100 100),Z7346,(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),Z5186,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2367,Z5869,Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z6527 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4820 u90 90),(R Z7527 u88 88),(R u15 Z731 15)⟩,⟨(R u38 Z1927 38),Z5505,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2621 113),Z6056,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,Z6699,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3761,Z6973,(R u1 Z200 1)⟩,⟨Z1130,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z7669,Z1130⟩,⟨Z2125,(R (R Z5671 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6283,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4072 u76 76),Z7120,(R Z400 u88 88)⟩,⟨Z1394,Z5100,(R Z7806 u118 118),Z1394⟩,⟨(R u44 Z2252 44),(R (R Z5780 u36 36) u100 100),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),Z6434,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4693,(R Z7410 u88 88),(R u15 Z621 15)⟩,⟨Z1629,(R Z5430 u90 90),Z1629,Z1629⟩,⟨(R Z2398 u102 102),Z5968,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3271 63),Z6557,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4852 u96 96),(R Z7549 u88 88),(R u79 Z753 79)⟩,⟨(R u38 Z1943 38),(R Z5524 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6088,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3546,Z6737,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z6832,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4883,Z7584,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2022,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2022,Z2022⟩,⟨(R u38 Z2770 38),Z6122,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z275,Z3826,Z7000,Z275⟩,⟨Z1236,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z7705,Z1236⟩,⟨(R u44 Z2149 44),(R Z5726 u96 96),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3003,Z6334,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4332 u36 36) u100 100),(R Z7156 u118 118),(R u65 Z452 65)⟩,⟨Z1471,(R Z5141 u96 96),Z1471,Z1471⟩,⟨Z2328,Z5831,Z2328,Z2328⟩,⟨Z3209,Z6468,Z3209,Z3209⟩⟩,⟨⟨Z692,(R Z4750 u76 76),(R Z7494 u88 88),Z692⟩,⟨(R Z1787 u36 36),(R Z5463 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2502 u108 108),Z6000,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3352,Z6607,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z6880,Z88⟩,⟨(R u84 (R u82 Z998 82) 84),Z4901,(R Z7616 u118 118),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2050,Z5597,Z2050,Z2050⟩,⟨Z2859,Z6156,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3875,Z7067,(R u79 Z335 79)⟩,⟨Z1295,(R (R (R Z5020 u36 36) u76 76) u100 100),Z7734,Z1295⟩,⟨Z2180,(R Z5744 u96 96),Z2180,Z2180⟩,⟨(R u127 Z3057 127),(R Z6364 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7313 u88 88),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z1506,Z5167,Z1506,Z1506⟩,⟨Z2355,Z5855,Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6498,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R Z4802 u96 96),(R Z7513 u88 88),Z715⟩,⟨Z1886,Z5492,Z1886,Z1886⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6038,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3420,Z6659,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3726,(R Z6949 u88 88),Z139⟩,⟨(R u86 Z1057 86),(R (R Z4955 u76 76) u96 96),Z7644,(R u86 Z1057 86)⟩,⟨Z2105,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2105,Z2105⟩,⟨(R Z2910 u88 88),Z6252,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z375,Z4020,Z7107,Z375⟩,⟨Z1366,(R Z5049 u76 76),Z7758,Z1366⟩,⟨Z2230,(R (R Z5768 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3112,(R Z6400 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z567,(R (R Z4588 u36 36) u100 100),Z7359,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5190,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2377,Z5883,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z6534,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4827 u96 96),(R Z7532 u88 88),(R u15 Z741 15)⟩,⟨(R u38 Z1931 38),(R Z5509 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2632 113),Z6063,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z6704 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3765,Z6979,(R u65 Z221 65)⟩,⟨Z1168,(R (R Z4974 u76 76) u90 90),Z7677,Z1168⟩,⟨Z2133,Z5692,Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R Z6288 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4080 u76 76) u96 96),(R Z7126 u118 118),(R Z404 u88 88)⟩,⟨Z1400,(R (R (R Z5105 u36 36) u90 90) u100 100),Z7816,Z1400⟩,⟨(R u44 Z2261 44),(R (R Z5784 u36 36) u100 100),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3162 127),(R Z6443 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4720,Z7424,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5439,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6562 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z758,(R Z4856 u96 96),(R Z7554 u88 88),Z758⟩,⟨Z1977,(R Z5531 u90 90),Z1977,Z1977⟩,⟨(R u84 Z2691 84),(R Z6094 u118 118),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3557,Z6782,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z6840,(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z4888,Z7590,(R Z938 u20 20)⟩,⟨Z2028,(R Z5568 u90 90),Z2028,Z2028⟩,⟨(R u63 Z2815 63),Z6128,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3842,Z7010,(R (R Z295 u66 66) u102 102)⟩,⟨Z1274,(R (R Z5007 u76 76) u96 96),(R Z7710 u118 118),Z1274⟩,⟨Z2153,(R Z5731 u96 96),Z2153,Z2153⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6344 u118 118),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z462,(R Z4400 u90 90),Z7162,Z462⟩,⟨Z1483,(R Z5146 u96 96),Z1483,Z1483⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨Z3216,Z6479,Z3216,Z3216⟩⟩,⟨⟨Z696,(R Z4757 u96 96),(R Z7500 u88 88),Z696⟩,⟨Z1808,(R (R Z5468 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2509 49),Z6014,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,Z6890,(R u1 Z92 1)⟩,⟨(R u84 Z1006 84),(R (R Z4907 u76 76) u90 90),Z7631,(R u84 Z1006 84)⟩,⟨Z2076,(R Z5606 u96 96),Z2076,Z2076⟩,⟨Z2872,(R Z6163 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z344 79),Z3879,(R Z7084 u88 88),(R u79 Z344 79)⟩,⟨Z1304,(R Z5032 u76 76),Z7744,Z1304⟩,⟨(R Z2184 u108 108),(R Z5748 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3071,(R Z6374 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u90 90),(R (R Z4560 u36 36) u100 100),(R Z7319 u88 88),(R (R (R Z511 u66 66) u76 76) u90 90)⟩,⟨Z1513,Z5174,Z1513,Z1513⟩,⟨(R u38 Z2359 38),Z5860,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3242 63),Z6507,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z719,Z4809,(R Z7518 u88 88),Z719⟩,⟨Z1913,Z5497,Z1913,Z1913⟩,⟨(R u49 Z2546 49),Z6043,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z6670,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3735,(R Z6956 u88 88),(R Z163 u36 36)⟩,⟨Z1069,(R Z4960 u76 76),Z7649,Z1069⟩,⟨Z2110,(R Z5659 u96 96),Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z6260,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z379,Z4048,Z7111,Z379⟩,⟨Z1371,(R Z5054 u76 76),(R Z7766 u118 118),Z1371⟩,⟨(R Z2238 u108 108),(R (R Z5772 u36 36) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),Z6408,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z579,Z4657,(R Z7381 u118 118),Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5420 u90 90) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2384,Z5930,Z2384,Z2384⟩,⟨(R u127 Z3262 127),Z6539,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4836,(R (R Z7537 u88 88) u118 118),(R u79 Z745 79)⟩,⟨(R u38 Z1935 38),(R Z5515 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2636 113),Z6068,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z6711 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3773,Z6983,(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R (R Z4978 u76 76) u90 90),(R Z7687 u118 118),(R Z1179 u88 88)⟩,⟨(R u44 Z2137 44),Z5704,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2977,(R Z6296 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z411 1),(R Z4096 u76 76),Z7131,(R u1 Z411 1)⟩,⟨Z1407,(R Z5111 u90 90),(R Z7828 u118 118),Z1407⟩,⟨Z2295,(R (R Z5788 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6450,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4737 u76 76) u90 90),Z7446,(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5444 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5982,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z6567,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4861 u36 36) u100 100),(R (R Z7562 u88 88) u118 118),(R u15 Z762 15)⟩,⟨Z1998,(R (R Z5536 u90 90) u96 96),Z1998,Z1998⟩,⟨(R u49 Z2707 49),Z6099,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R Z6796 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R Z6846 u118 118),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),Z4892,(R Z7595 u118 118),(R u84 Z948 84)⟩,⟨(R u38 Z2033 38),(R Z5573 u90 90),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2840 127),Z6136,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,Z7015,(R u15 Z308 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5011 u76 76) u96 96),Z7717,(R (R Z1283 u81 81) u90 90)⟩,⟨Z2161,(R Z5735 u96 96),Z2161,Z2161⟩,⟨(R u63 Z3025 63),(R Z6351 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z475,(R (R Z4432 u36 36) u100 100),Z7171,Z475⟩,⟨Z1495,(R (R Z5151 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2345,Z5843,Z2345,Z2345⟩,⟨(R Z3225 u118 118),(R Z6486 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z704,Z4762,(R Z7504 u88 88),Z704⟩,⟨(R Z1813 u100 100),(R (R Z5472 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2518 49),(R Z6022 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,Z6627,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,Z6897,(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),(R Z4914 u76 76),Z7635,(R u84 Z1016 84)⟩,⟨(R Z2080 u102 102),(R (R Z5614 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2880,Z6234,Z2880,Z2880⟩⟩,⟨⟨Z354,Z3885,(R Z7089 u88 88),Z354⟩,⟨(R Z1314 u18 18),(R Z5040 u76 76),Z7748,(R Z1314 u18 18)⟩,⟨Z2189,(R Z5752 u96 96),Z2189,Z2189⟩,⟨(R u44 Z3088 44),(R Z6386 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4572 u36 36) u100 100),Z7333,(R u15 Z524 15)⟩,⟨(R Z1525 u22 22),Z5179,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u38 Z2363 38),Z5864,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3250 127),Z6519,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R Z4814 u90 90),(R Z7522 u88 88),Z723⟩,⟨(R Z1920 u102 102),Z5501,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2597 49),Z6050,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z6691,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3756,(R Z6969 u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1110 86),(R Z4965 u76 76),Z7660,(R u86 Z1110 86)⟩,⟨Z2116,(R (R Z5665 u36 36) u100 100),Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z6278,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,(R Z4064 u76 76),(R Z7116 u118 118),Z390⟩,⟨Z1389,(R (R Z5092 u36 36) u100 100),Z7799,Z1389⟩,⟨(R u44 Z2245 44),(R (R Z5776 u36 36) u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3127 63),Z6414,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,Z4680,(R Z7401 u88 88),Z586⟩,⟨Z1620,(R Z5425 u90 90),Z1620,Z1620⟩,⟨Z2393,Z5959,Z2393,Z2393⟩,⟨(R u63 Z3267 63),Z6547,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4846,(R (R Z7544 u88 88) u118 118),(R u79 Z749 79)⟩,⟨(R u38 Z1939 38),(R Z5519 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2669 u20 20),Z6075,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3525,Z6723,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3795,(R Z6990 u118 118),(R u65 Z239 65)⟩,⟨Z1191,(R Z4987 u76 76),Z7691,Z1191⟩,⟨Z2141,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2141,Z2141⟩,⟨Z2986,Z6306,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z434 65),(R Z4116 u76 76),Z7136,(R u65 Z434 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5127 u96 96),(R Z7832 u118 118),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2312,Z5820,Z2312,Z2312⟩,⟨Z3196,Z6456,Z3196,Z3196⟩⟩,⟨⟨Z669,(R (R (R Z4741 u36 36) u76 76) u100 100),Z7464,Z669⟩,⟨(R Z1736 u36 36),Z5451,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2454,Z5987,Z2454,Z2454⟩,⟨Z3318,Z6587,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4865 u36 36) u100 100),(R (R Z7566 u88 88) u118 118),(R u15 Z766 15)⟩,⟨Z2006,(R (R Z5540 u90 90) u96 96),Z2006,Z2006⟩,⟨(R u113 Z2743 113),Z6108,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,(R (R Z6804 u88 88) u118 118),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38457 ok38457)
