import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s35175 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260771) (lf 1098987168514752548) (lf 90117)) (node (lf 101716168335497) (lf 702640714760290320) (lf 101716168335497) (lf 101716168335497)) (node (lf 1941707) (lf 7600923345159537033262) (lf 1941707) (lf 1941707)) (node (lf 16040943823) (lf 1099000916571226162) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187979) (lf 1135014318145765392) (lf 990910676686569514) (lf 1187979)) (node (lf 133603213631667) (lf 79172891050000) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206032956583854226) (lf 981886981401952314) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1693423836756607032) (lf 6567707497755597504520) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1237015) (lf 878307492130979886) (lf 9002893911361545863218) (lf 1237015)) (node (lf 8120639529) (lf 1080980466318344216) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 1135039055815114848) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056415) (lf 765693303735009300) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 954876383787122766) (lf 990910678565617734) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 963856088607408156) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 111063492804644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326257) (lf 118758396182564) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597587) (lf 3408249) (lf 6936741474914936373286) (lf 1597587)) (node (lf 4094042155) (lf 7084333429808762830864) (lf 4094042155) (lf 4094042155)) (node (lf 100949364644900102929432590) (lf 8855392014166615818286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952557) (lf 1004411581708681284) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706443) (lf 10939531288) (lf 909828284765110320) (lf 13892706443)) (node (lf 7852154917) (lf 783718697226534936) (lf 7852154917) (lf 7852154917)) (node (lf 119311307530437) (lf 8855401031261475225664) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727732084845) (lf 972868788104249352) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598996) (lf 1135014320159031342) (lf 972891881070002232) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 7084306414808068325404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 122610043125768) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 118757188304916) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 1135023667417153620) (lf 1099008065946943596) (lf 1318945)) (node (lf 1153027620231151776) (lf 783718702192640040) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2023655) (lf 134148203995172) (lf 2023655) (lf 2023655)) (node (lf 3506491) (lf 101158828245028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 882798990016774186) (lf 11208302727)) (node (lf 25841409253391) (lf 7822257235954015617040) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 837769592691966006) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 1098987168514957382) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715081) (lf 878307490923020316) (lf 945863679390810160) (lf 10805715081)) (node (lf 31339772796967) (lf 981880382318559256) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206549) (lf 9298122896727891165262) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067180221) (lf 9002812823478508863496) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111115) (lf 1135014320695902262) (lf 9002947960054632546364) (lf 14698111115)) (node (lf 4362575931) (lf 6863008536317934354460) (lf 4362575931) (lf 4362575931)) (node (lf 139103053717661) (lf 1004406080929234964) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522833) (lf 7748461254658811691028) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 13087211616) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8043708250025619996712) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 122610043404330) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 118759201587236) (lf 3162443) (lf 3162443)))) (node (node (node (lf 756683911430455428) (lf 878304191582781456) (lf 9002839863767970807850) (lf 756683911430455428)) (node (lf 35737416622097) (lf 927820694518611984) (lf 35737416622097) (lf 35737416622097)) (node (lf 50033618231379) (lf 9298140897932261146678) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 1062964968028889170) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 878297596123529256) (lf 1098993765584617520) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 927847081589604376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 1135023662652194900) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056891) (lf 801722100888141844) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682645) (lf 1135009371618508858) (lf 972891881875308612) (lf 121506840682645)) (node (lf 1024061) (lf 7822284264148849655836) (lf 1024061) (lf 1024061)) (node (lf 106994141370981130044981282) (lf 105014500835364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 9002902902068126203924) (lf 3473695) (lf 3473695))) (node (node (lf 100616656707719) (lf 954842291477086224) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519691862294538) (lf 1134999473396383784) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 860288695843356722) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359067) (lf 936852081955274788) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 1062963868517138468) (lf 1138821)) (node (lf 101166412513416) (lf 6862945479326081286160) (lf 101166412513416) (lf 101166412513416)) (node (lf 1810641) (lf 864786792409727022) (lf 1810641) (lf 1810641)) (node (lf 16040714415) (lf 122610043519032) (lf 16040714415) (lf 16040714415))) (node (node (lf 1286289) (lf 95668450738200) (lf 9003001993354556440618) (lf 1286289)) (node (lf 1089973376620322978) (lf 1134986279257047056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 8043708263219759530048) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255135803) (lf 74770012209160) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659603) (lf 954858784151855150) (lf 8117477217419641045042) (lf 5838659603)) (node (lf 66524279021593) (lf 119853210615832) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733439131) (lf 134153237332063) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 7674611227969055965204) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 113262784675918) (lf 9002947967751213940810) (lf 1564833)) (node (lf 1581121) (lf 9298140883638609985564) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 115461539381284) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 828755793682972708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 1098969576328527910) (lf 2483200005)) (node (lf 7315365931) (lf 783705506442493968) (lf 7315365931) (lf 7315365931)) (node (lf 114912858267791) (lf 8855401021365870575662) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 122610043617348) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 10939727896) (lf 990893079265738800) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 954855485616750616) (lf 7852236857) (lf 7852236857)) (node (lf 121510330785941) (lf 9298140903429819285568) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329366109) (lf 7674611221371986198536) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 878307492667850806) (lf 1062968271664152632) (lf 1269787)) (node (lf 103916399583387) (lf 8855193845887406506012) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 1098953083654496264) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 6789203541226405904404) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 1080981571400237142) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 9297978760649094119464) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 860288695038050342) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 111055640854564) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 10939531331) (lf 990885382684278826) (lf 11208417415)) (node (lf 96218744414351) (lf 837748703581650960) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 8855301946572114755638) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599349) (lf 118760812568650) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 1098986069003108400) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 1135002771930857496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 113257751511118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224719037) (lf 8707709954294892953608) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569877) (lf 927848738104918074) (lf 1062968271932588092) (lf 51131384569877)) (node (lf 4094124061) (lf 8043600157037493141532) (lf 4094124061) (lf 4094124061)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 9002839851673342902292) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 131954482544752) (lf 1400995) (lf 1400995)) (node (lf 1035945575865442498) (lf 954855486422417448) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 1099000916034355242) (lf 16846266603) (lf 16846266603)) (node (lf 3457359) (lf 882806686598234148) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92368641532038) (lf 927848735286345744) (lf 8117414162626811232298) (lf 92368641532038)) (node (lf 3288670225) (lf 8043735258429244735504) (lf 3288670225) (lf 3288670225)) (node (lf 102158438020456222074355730) (lf 1080963974181027894) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 120960775348316) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893637) (lf 954870334661230632) (lf 1062970465587003440) (lf 1677893637)) (node (lf 1515577) (lf 105559559241752) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 981902372954128470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007735) (lf 891794094777729044) (lf 1007735) (lf 1007735))) (node (node (lf 14832345237) (lf 954870336271843392) (lf 8117513256112264724548) (lf 14832345237)) (node (lf 139101174472891) (lf 9298023790048298139676) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 105015306240036) (lf 1876163) (lf 1876163)) (node (lf 3375405) (lf 9002947938064399990804) (lf 3375405) (lf 3375405))) (node (node (lf 8486322024707295297670) (lf 79172890460176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 7084369475098456277038) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 882803389875388466) (lf 16175177957) (lf 16175177957)) (node (lf 3277149) (lf 1062952873400696868) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1062964968028782628) (lf 1138823)) (node (lf 129205167055019) (lf 7895963147455695224848) (lf 129205167055019) (lf 129205167055019)) (node (lf 1941701) (lf 7822347324439237607470) (lf 1941701) (lf 1941701)) (node (lf 13577380161132323242064) (lf 1004413780195098684) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154255887) (lf 105564055535640) (lf 882803388063301680) (lf 3154255887)) (node (lf 4094107699) (lf 864776894657298456) (lf 4094107699) (lf 4094107699)) (node (lf 64327135158293) (lf 9298086860234290741312) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 909801896485879816) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 981891932828155950) (lf 9003074055346641010738) (lf 14429642899)) (node (lf 105565532897448) (lf 131948912312344) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956933029609626) (lf 747672311309844488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 801722100888240148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 1135020366734786638) (lf 9003074068540780544074) (lf 1564827)) (node (lf 96718788228421268288176160) (lf 9298239962830412316700) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1941733) (lf 14496292900) (lf 1941733) (lf 1941733)) (node (lf 3424567) (lf 909820588183601188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 7305757421183091310630) (lf 10000343173)) (node (lf 7315365925) (lf 7084369458605781860368) (lf 7315365925) (lf 7315365925)) (node (lf 131405532684431) (lf 9298140893534214635566) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035244966473436872712) (lf 756694358065217564) (lf 891816085010481200) (lf 10035244966473436872712)) (node (lf 4093943829) (lf 92367030124568) (lf 4093943829) (lf 4093943829)) (node (lf 121510599237829) (lf 1080969471739166784) (lf 121510599237829) (lf 121510599237829)) (node (lf 114852675792889672658419804) (lf 846751500763267080) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85232590957988797898440714) (lf 963877534855512118) (lf 972885284268572732) (lf 85232590957988797898440714)) (node (lf 138001260109979) (lf 7084333436405832597532) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853205) (lf 860278798225293332) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 7674647256766074994708) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 1080983768276009050) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 837761897721184296) (lf 1630403) (lf 1630403)) (node (lf 16175112361) (lf 1099000915765919782) (lf 16175112361) (lf 16175112361)) (node (lf 3522881) (lf 120952453464100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 878287698908119056) (lf 7453286339975785627690) (lf 1122313)) (node (lf 855780147877691534) (lf 7896071233846752313360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192721) (lf 8855364996966898057270) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664461525) (lf 1099000918181838922) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 107212853477404) (lf 1098987168514752560) (lf 10403094675)) (node (lf 101717107957927) (lf 981884780365135896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 963886874932985940) (lf 1761367) (lf 1761367)) (node (lf 139104664395965) (lf 972891877848776712) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020239958042) (lf 981886984287633466) (lf 9003074060844199149628) (lf 10478164998020239958042)) (node (lf 68723570860061) (lf 9297978754052024352796) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 118760074805268) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 972880883537641492) (lf 3375389) (lf 3375389))) (node (node (lf 827429) (lf 138551552344184) (lf 827429) (lf 827429)) (node (lf 8486466157489704943750) (lf 963862685677174824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 103360468844592) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 945857082320945188) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1171595) (lf 981891930814890000) (lf 7674728333653995716650) (lf 1171595)) (node (lf 7583703057) (lf 9298113855443775946768) (lf 7583703057) (lf 7583703057)) (node (lf 133605361361107) (lf 9298023806540972556346) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781943) (lf 134154915668084) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 92369916461096) (lf 7674674294856513683506) (lf 117108525670547)) (node (lf 8120639543) (lf 954876376337989656) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 1080981566367072342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 118757188206612) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 105564055797824) (lf 1098997069488488516) (lf 270363)) (node (lf 138551351550138) (lf 8855364982673246896156) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892547) (lf 105015977410596) (lf 1892547) (lf 1892547)) (node (lf 3506477) (lf 1062968269248233492) (lf 3506477) (lf 3506477))) (node (node (lf 22542605918217) (lf 6715317483540607893520) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 819750796135940142) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1004417078058942514) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 945863679390810148) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1062970465587003428) (lf 1204363)) (node (lf 1053937981793255562) (lf 756683910288834576) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523139655) (lf 927837188803641390) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323012656) (lf 122610043551804) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9731956871) (lf 116561319460888) (lf 1098976173398310960) (lf 9731956871)) (node (lf 4094058533) (lf 85768349646872) (lf 4094058533) (lf 4094058533)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 1098953083654012936) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 1080971124630487086) (lf 8707746009480191049784) (lf 963870385950048390)) (node (lf 32439015923739) (lf 1135039055815114776) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 891787499385962504) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 891794094777827348) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826967) (lf 116559172075604) (lf 1098997070428012626) (lf 1826967)) (node (lf 141300197728417) (lf 7822203205952626606120) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443547845) (lf 129755190755364) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 990885382684229668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 8707755006783841157158) (lf 13221666949)) (node (lf 1351139265865924644) (lf 8855256889685120040976) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8781650092566125265038) (lf 1080959576134516782) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 122610043633734) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 819744752848519196) (lf 1062952873400696880) (lf 82209907429036952849072136)) (node (lf 11363716799950966112292) (lf 864786790262095896) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 119311307415701) (lf 954876377143345230) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852675792886373586534460) (lf 118756382998536) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127515) (lf 1080963977066709046) (lf 8707755018878469062716) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 783712103512260636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 860285395295158292) (lf 14832853149) (lf 14832853149)) (node (lf 3408145) (lf 6936804515414115024916) (lf 3408145) (lf 3408145))) (node (node (lf 12953329821) (lf 1135026965952036954) (lf 12953329821) (lf 12953329821)) (node (lf 11953940565910645915652) (lf 864783493874843688) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15436906664) (lf 860288695306485802) (lf 15436906664) (lf 15436906664)) (node (lf 3227973) (lf 846774590507466788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2751602697) (lf 878297594512916496) (lf 6936804527508742930474) (lf 2751602697)) (node (lf 3288719401) (lf 864770301345923088) (lf 3288719401) (lf 3288719401)) (node (lf 132505178595473) (lf 8855401025763917086774) (lf 132505178595473) (lf 132505178595473)) (node (lf 134706416615636) (lf 1062972121565462608) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14161207443) (lf 107212853674012) (lf 1062963868517138480) (lf 14161207443)) (node (lf 135802102669479) (lf 954865381221548056) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 981901275053113428) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345000124) (lf 1098997065461956616) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386186389) (lf 1080966176089964602) (lf 8117459212916736180292) (lf 103914386186389)) (node (lf 4362575901) (lf 837755299040804892) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600452128) (lf 1062972117538930708) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522845) (lf 7305793440084505690132) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120682653817520134) (lf 819734300642705424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436383241) (lf 981877085797302312) (lf 5436383241) (lf 5436383241)) (node (lf 1941613) (lf 122610311200816) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 1098979471933243428) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11476787339) (lf 1080971122617221136) (lf 9002920928561263624234) (lf 11476787339)) (node (lf 1466419) (lf 8855419019271705673744) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 8043735281518988918842) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 1099008059235991647) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558702747794) (lf 819750800632234030) (lf 7674692309255023198258) (lf 116558702747794)) (node (lf 4362543145) (lf 1135020364117164056) (lf 4362543145) (lf 4362543145)) (node (lf 1777876) (lf 1080983765390327898) (lf 1777876) (lf 1777876)) (node (lf 2105567) (lf 6567788569145960087572) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 105564055994432) (lf 972891882009526342) (lf 221207)) (node (lf 532543) (lf 954848889352650780) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 107758515421220) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 765703198936973348) (lf 3457327) (lf 3457327))) (node (node (lf 31339370061861) (lf 7822122127965194256400) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906463941) (lf 7084387489496965791790) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 1062954527366152242) (lf 16175194347) (lf 16175194347)) (node (lf 3514795) (lf 1098986069003108388) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3309923) (lf 118760812396580) (lf 155659)) (node (lf 12416524455) (lf 9297861653864642740240) (lf 12416524455) (lf 12416524455)) (node (lf 15906513093) (lf 7822284274044454305838) (lf 15906513093) (lf 15906513093)) (node (lf 16040943791) (lf 882810542673657912) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286283) (lf 89620666875928) (lf 1062968270724628522) (lf 1286283)) (node (lf 133602945163411) (lf 1134986279256850448) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206034056095482002) (lf 1080966172667281466) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 9002677715489687502856) (lf 2056315) (lf 2056315))) (node (node (lf 1677910035) (lf 927837191689322542) (lf 8117459203021131530290) (lf 1677910035)) (node (lf 8120639513) (lf 116556286296088) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 138546787582048) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056383) (lf 6567806583544469602324) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 963883583041880142) (lf 1062968272603676742) (lf 1319067)) (node (lf 1564859) (lf 8855401011470265925660) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 111057050353700) (lf 1876069) (lf 1876069)) (node (lf 3277107) (lf 1062940778772611108) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 828753594659766310) (lf 7158066364012550996100)) (node (lf 7315267627) (lf 7600842263873569800208) (lf 7315267627) (lf 7315267627)) (node (lf 114912858300615) (lf 954858786567913518) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177937) (lf 1004417079266902084) (lf 16175177937) (lf 16175177937))) (node (node (lf 11745222791) (lf 13087014936) (lf 936849882931986480) (lf 11745222791)) (node (lf 7852154901) (lf 819747494782369816) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771155) (lf 981890278326222912) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727732019293) (lf 8707610875103090622472) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330428896601853558792) (lf 837769597188259894) (lf 8707800052675719594040) (lf 10330428896601853558792)) (node (lf 103916399648939) (lf 7600815248872875294748) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 990866691188293640) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969249) (lf 990873288056373268) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 981902379597906006) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 9297942731852075089960) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892551) (lf 134155384815652) (lf 1892551) (lf 1892551)) (node (lf 3522875) (lf 103358119936036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 891806189405732906) (lf 13355786375)) (node (lf 61026049810471) (lf 8043618164838932889616) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465169) (lf 7600923349557583544374) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 1099000917913403462) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026940553) (lf 927831143905607708) (lf 118760409694256) (lf 14026940553)) (node (lf 30239992635415) (lf 95663954444312) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 981897974907617358) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067049149) (lf 972878683709046792) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 972892980850081852) (lf 14698373275)) (node (lf 35738222026781) (lf 7600878299267658596380) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 882786897200971796) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 972878684514353172) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 138549404860512) (lf 319523) (lf 319523)) (node (lf 5839118407) (lf 927833888658145320) (lf 5839118407) (lf 5839118407)) (node (lf 7315742763) (lf 1004423674591936554) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 1062947375842476068) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79174032212100) (lf 864780748316999696) (lf 7231970447087142141994) (lf 79174032212100)) (node (lf 62126769446959) (lf 8855364976076177129488) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020456222141603906) (lf 1080963973644025910) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147495) (lf 1062972121699680338) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 837761900606865448) (lf 120960775323696) (lf 1220629)) (node (lf 9076653869361651925142) (lf 954868679756480536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1080980466855444564) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056887) (lf 828743699055018004) (lf 1056887) (lf 1056887))) (node (node (lf 12684894365) (lf 1135014320964337722) (lf 8707800059272789360708) (lf 12684894365)) (node (lf 8389107741) (lf 8043645193033766928412) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 105014769303588) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 972888580119150612) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707362447522) (lf 981863889643962384) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 1080956277599633448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 860290894866645042) (lf 16175177963) (lf 16175177963)) (node (lf 3391835) (lf 945859281344233508) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1098992666072973348) (lf 1204357)) (node (lf 1400875) (lf 7084306408210998558736) (lf 1400875) (lf 1400875)) (node (lf 1941713) (lf 8855301942174068244526) (lf 1941713) (lf 1941713)) (node (lf 8855513644349823500462) (lf 1098979471933562936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286277) (lf 107214061027352) (lf 9003074050948594499626) (lf 1286277)) (node (lf 1089971177395601554) (lf 756690501989793816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 927847082797678656) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 801715503818375176) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659591) (lf 954870335063883822) (lf 9002947954557074407474) (lf 5838659591)) (node (lf 106115288719529) (lf 1080983764853276696) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675210) (lf 666607518017028104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 972870987932844052) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 1080977171206242382) (lf 8117513259410799607882) (lf 1826977)) (node (lf 35738222010417) (lf 1080949679992864796) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 115455096930340) (lf 7852564549) (lf 7852564549)) (node (lf 3506485) (lf 846770192460890148) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 6936804525309719674918) (lf 4630683653)) (node (lf 4094042149) (lf 8855220860888101011472) (lf 4094042149) (lf 4094042149)) (node (lf 131405666967695) (lf 963865985822670894) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986913395) (lf 1004423676336767044) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187857) (lf 13087211544) (lf 1062950674377408560) (lf 1187857)) (node (lf 3825508373) (lf 981877083783626776) (lf 3825508373) (lf 3825508373)) (node (lf 134704470319301) (lf 1080969471202164800) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329366077) (lf 8707628889501600137224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 927841589735833654) (lf 1098997068683182136) (lf 3959660571)) (node (lf 138001394393259) (lf 756690507358601244) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861204) (lf 105013292859412) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050817) (lf 6936777493816350752788) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214797329) (lf 1135024766928781398) (lf 2214797329) (lf 2214797329)) (node (lf 614467) (lf 7822257249148155150376) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 122610043371558) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 114354578391076) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 89619861536784) (lf 1062942977795948586) (lf 13355901063)) (node (lf 131403384971431) (lf 9297996761853464100880) (lf 131403384971431) (lf 131403384971431)) (node (lf 7584096337) (lf 864791192066850870) (lf 7584096337) (lf 7584096337)) (node (lf 8121131093) (lf 122610043666506) (lf 8121131093) (lf 8121131093))) (node (node (lf 5570207763) (lf 981874339434151964) (lf 936857579513495600) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 864791188308672536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1135020364117311566) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224653501) (lf 9002857859474782650376) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478020867438799962132) (lf 954865386523361338) (lf 1098997068951617596) (lf 10478020867438799962132)) (node (lf 8389107771) (lf 819740900531290140) (lf 8389107771) (lf 8389107771)) (node (lf 778331) (lf 1004413777510744084) (lf 778331) (lf 778331)) (node (lf 3473689) (lf 7453331363877431509012) (lf 3473689) (lf 3473689))) (node (node (lf 1466531) (lf 1135039058432458864) (lf 1466531) (lf 1466531)) (node (lf 963883583311200390) (lf 8855392010868080934952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 105015306240048) (lf 15906726059) (lf 15906726059)) (node (lf 3490127) (lf 891813885987192868) (lf 3490127) (lf 3490127)))) (node (node (node (lf 92368641532036) (lf 954870333050617872) (lf 8707709972986590625834) (lf 92368641532036)) (node (lf 7583703081) (lf 954842292282884112) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 7600923351756606799930) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 129756869156972) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704458261) (lf 981891932425502760) (lf 1098999263142838320) (lf 5704458261)) (node (lf 4362543159) (lf 1080969471201902616) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 9298140915524447191126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007727) (lf 909808493555646484) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 963877535526600768) (lf 9002956971651933814852) (lf 121508719730837)) (node (lf 139100906021021) (lf 7822347314543632957468) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 122607492284452) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 972892978165727252) (lf 3391789) (lf 3391789))) (node (node (lf 1384489) (lf 1134986279256260624) (lf 1384489) (lf 1384489)) (node (lf 15772377291) (lf 7600878309163263246382) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 1004410480989077554) (lf 16980517101) (lf 16980517101)) (node (lf 3293533) (lf 1098981670956531748) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 120960775323684) (lf 1204359)) (node (lf 129205167022219) (lf 8043537100045640073232) (lf 129205167022219) (lf 129205167022219)) (node (lf 1941725) (lf 8043708253324154880046) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242032) (lf 1004417078730031164) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5301739535) (lf 107215269134360) (lf 936846584397054000) (lf 5301739535)) (node (lf 3825623077) (lf 927827290380009496) (lf 3825623077) (lf 3825623077)) (node (lf 64327672045637) (lf 7896161332227578953792) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 936823494652755976) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 95668451147822) (lf 972880885953560632) (lf 12282159239)) (node (lf 12886417576) (lf 8053850136) (lf 12886417576) (lf 12886417576)) (node (lf 9224371956382669815962) (lf 765686709819359240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 828743699055116308) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 1135020368882270286) (lf 1062968273274765392) (lf 1826971)) (node (lf 96718788228421268019740704) (lf 1134992876326813724) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 2007269) (lf 14967046180) (lf 2007269) (lf 2007269)) (node (lf 3473719) (lf 936842186350477348) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 8117414160427787976742) (lf 13221568645)) (node (lf 1351112876781551652) (lf 7822239221555506102288) (lf 1351112876781551652) (lf 1351112876781551652)) (node (lf 8781650092566125297862) (lf 1080959575597514798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 945864779774967878) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512728584) (lf 878294296783290396) (lf 936852081955274800) (lf 10035389081661512728584)) (node (lf 7852236837) (lf 1134999473395925016) (lf 7852236837) (lf 7852236837)) (node (lf 134705007239381) (lf 9298239982621621616704) (lf 134705007239381) (lf 134705007239381)) (node (lf 114852675792889672658419772) (lf 882780298319101960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 981891933365026870) (lf 8707746011679214305340) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 7600842270470639566876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766869) (lf 860280997248581652) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227907) (lf 972875385979420692) (lf 3227907) (lf 3227907))) (node (node (lf 6509830161) (lf 1080983770423492698) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 7600923341861002149928) (lf 1663171) (lf 1663171)) (node (lf 16108011748) (lf 105014769352746) (lf 16108011748) (lf 16108011748)) (node (lf 3547567) (lf 129749620228132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 756694357259911184) (lf 7748434245155675324458) (lf 13745036271623)) (node (lf 1071961176664260774) (lf 8043645186436697161744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078771728) (lf 927841586850152502) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1135041812513980628) (lf 1004418179583852624) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013707411) (lf 1080953531236483100) (lf 118760812396592) (lf 12013707411)) (node (lf 101717107957911) (lf 100062001020952) (lf 101717107957911) (lf 101717107957911)) (node (lf 12617996332616565440534) (lf 9298122900026426048596) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104127525053) (lf 8707800026287440527368) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478164998020038606868) (lf 981891933633462330) (lf 7453376426261984362564) (lf 10478164998020038606868)) (node (lf 532541) (lf 7084387479601361141788) (lf 532541) (lf 532541)) (node (lf 1827031) (lf 118757188689940) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 8117414150532183326740) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 702640708586242064) (lf 1368103) (lf 1368103)) (node (lf 5436399685) (lf 8855401018067335692328) (lf 5436399685) (lf 5436399685)) (node (lf 16846250155) (lf 115455096930352) (lf 16846250155) (lf 16846250155)) (node (lf 3227987) (lf 118759604289572) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1269899) (lf 89619862126608) (lf 8707746001783609655338) (lf 1269899)) (node (lf 62125695639569) (lf 963849491537641488) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410819158163) (lf 7822347331036307374138) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577650871) (lf 134154915053663) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 107213658980392) (lf 972878686527619122) (lf 117108525670533)) (node (lf 35737953558553) (lf 113256140750872) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564376788) (lf 1080983764853325914) (lf 14564376788) (lf 14564376788)) (node (lf 2105595) (lf 990873288056274964) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 107215269396544) (lf 9003002007648207601732) (lf 270359)) (node (lf 1135012671898730652) (lf 9298086840443081441308) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 103360468844580) (lf 1892515) (lf 1892515)) (node (lf 3522861) (lf 1098997066267262996) (lf 3522861) (lf 3522861))) (node (node (lf 31339370061863) (lf 6862891436130552741904) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027415749) (lf 8855256906177794457646) (lf 14027415749) (lf 14027415749)) (node (lf 7584211023) (lf 118760075051058) (lf 7584211023) (lf 7584211023)) (node (lf 3440993) (lf 118760409694244) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1098999263142838308) (lf 1335435)) (node (lf 1053944578863022218) (lf 9297915697060171284496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028331806795) (lf 9298086850338686091310) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132188794928) (lf 1062972120223285308) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 11745239183) (lf 117658683621400) (lf 846777889042399280) (lf 11745239183)) (node (lf 4094058517) (lf 1080949679992307736) (lf 4094058517) (lf 4094058517)) (node (lf 12544308438262509879316) (lf 954868682172563520) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846119099) (lf 747672308155727880) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143619751945) (lf 95668451344430) (lf 972886383511781432) (lf 18143619751945)) (node (lf 94902964506261946789871642) (lf 138546787581976) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555816989) (lf 945830694914506760) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 909808493555744788) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 116561319559252) (lf 9003002015344788996178) (lf 1564815)) (node (lf 869299194305118368) (lf 8043564134837543878696) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798631) (lf 129749620613156) (lf 7986798631) (lf 7986798631)) (node (lf 3391803) (lf 1062942977795899428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 801734195516145706) (lf 4765048839)) (node (lf 1433647) (lf 819734305072136208) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 9298239972726016966702) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1004423676470984774) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090458612408328) (lf 878301993364799516) (lf 1098981670956531760) (lf 10035389090458612408328)) (node (lf 11363716799950966112276) (lf 927837185984806936) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 134704738771093) (lf 8855392031758801862734) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067245805) (lf 1062924286098276360) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 1080971125167358006) (lf 972888582803505212) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 8855220867485170778140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 1004400583371014164) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440913) (lf 7305739396888977145876) (lf 3440913) (lf 3440913))) (node (node (lf 12953329809) (lf 131952334995552) (lf 12953329809) (lf 12953329809)) (node (lf 15369674949) (lf 8855301938875533361192) (lf 15369674949) (lf 15369674949)) (node (lf 16108011688) (lf 1004413778987139114) (lf 16108011688) (lf 16108011688)) (node (lf 3260741) (lf 882803388063301668) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2751668233) (lf 819744752043212816) (lf 7674674290458467172394) (lf 2751668233)) (node (lf 4362477615) (lf 9298023783451228373008) (lf 4362477615) (lf 4362477615)) (node (lf 16174948497) (lf 981884780768084022) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513980628) (lf 1099000918584492112) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013756563) (lf 1134996726765027356) (lf 1098992666072973360) (lf 12013756563)) (node (lf 135801968418983) (lf 102261024309272) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 9298140914424935563348) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872513899808129212) (lf 747678904554389524) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12684861595) (lf 1080971125435793466) (lf 9002902928456405270596) (lf 12684861595)) (node (lf 8389140541) (lf 8855274910680699322396) (lf 8389140541) (lf 8389140541)) (node (lf 12987084341976450695200) (lf 1098983322371915796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359007) (lf 972885281584218132) (lf 3359007) (lf 3359007))) (node (node (lf 100617059377319) (lf 837748699420622864) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 9298140890235679752232) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 129755190755376) (lf 8389501035) (lf 8389501035)) (node (lf 3408215) (lf 882808885621522468) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476885643) (lf 89619862323216) (lf 972891880130478122) (lf 11476885643)) (node (lf 3959873587) (lf 981863891657768976) (lf 3959873587) (lf 3959873587)) (node (lf 8929206034056162730178) (lf 954865382027067450) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710259515448) (lf 1099008066416705644) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 116558232961156) (lf 878301994572759086) (lf 972880885550907442) (lf 116558232961156)) (node (lf 4362543129) (lf 963886874261880856) (lf 4362543129) (lf 4362543129)) (node (lf 51133398278219) (lf 9298239996915272777818) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 6789149498030877360148) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 107215269593152) (lf 8707800060372300988486) (lf 221199)) (node (lf 516155) (lf 8855392004271011168284) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 122608700391460) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 91262686642212) (lf 3506479) (lf 3506479))) (node (node (lf 26940786647049) (lf 8043483056850111528976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663173) (lf 837765194645454894) (lf 1663173) (lf 1663173)) (node (lf 16175194343) (lf 1062972119552196658) (lf 16175194343) (lf 16175194343)) (node (lf 3539297) (lf 936857579513495588) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 1062960569982205988) (lf 77978150488493595035746308)) (node (lf 11342766217) (lf 6420223621556246741008) (lf 11342766217) (lf 11342766217)) (node (lf 1712325) (lf 7896071250339426730030) (lf 1712325) (lf 1712325)) (node (lf 16040911055) (lf 1004418177973239864) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279621) (lf 107212852920344) (lf 1098997067743658026) (lf 10537279621)) (node (lf 133603213598867) (lf 1080943083460100112) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 1080966173204283450) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 747672307484622856) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 927848737299611694) (lf 8707755013380910923826) (lf 3691192343)) (node (lf 66524816023593) (lf 1135023662652096536) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357961242) (lf 1135039055815180400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 6789167512429386874900) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 981897981551394894) (lf 9003002008747719229510) (lf 1319063)) (node (lf 1564855) (lf 981870487116922908) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 122609103093796) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 93461709930532) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3449251) (lf 118758396264486) (lf 1089541)) (node (lf 4093992997) (lf 7822203192758487072784) (lf 4093992997) (lf 4093992997)) (node (lf 114912858300559) (lf 9298113871936450363438) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248952529) (lf 1004418178778546244) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892706439) (lf 131952334995480) (lf 945857082320945200) (lf 13892706439)) (node (lf 4094107685) (lf 864783491727163416) (lf 4094107685) (lf 4094107685)) (node (lf 119311307530389) (lf 8855419045659984740416) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727732019261) (lf 765686706665242632) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330428900450345598984) (lf 878304194132918326) (lf 972892980581646392) (lf 10330428900450345598984)) (node (lf 103916399648923) (lf 7822176177757792567324) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 1062924286098661384) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969217) (lf 1062930883168043028) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 117658683703382) (lf 2214830097) (lf 2214830097)) (node (lf 1597507) (lf 7084369471799921393704) (lf 1597507) (lf 1597507)) (node (lf 1892519) (lf 860285396503117862) (lf 1892519) (lf 1892519)) (node (lf 3350935) (lf 107756703318052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 936842186350526506) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 837748701971038224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 8043645207327418089526) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 1004417079669555274) (lf 2007157) (lf 2007157))) (node (node (lf 14027071633) (lf 927848736091652124) (lf 990899676335603760) (lf 14027071633)) (node (lf 65424633258023) (lf 1080959575597105176) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406084) (lf 9298140911126400680014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224719085) (lf 8707691939896383438856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 878307492936286266) (lf 9002956967253887303740) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 7822239228152575868956) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 1004410478975811604) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375385) (lf 8117396136133673811988) (lf 3375385) (lf 3375385))) (node (node (lf 417827) (lf 138551552344160) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 927833890268758056) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891)) (node (lf 3359055) (lf 1098976173398310948) (lf 3359055) (lf 3359055)))) (node (node (node (lf 756683911430455428) (lf 878307490117713936) (lf 7305757423382114566186) (lf 756683911430455428)) (node (lf 62125695688721) (lf 927820696129224720) (lf 62125695688721) (lf 62125695688721)) (node (lf 102157552558725185994768402) (lf 100063611977782) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 1098993765584724050) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946361877) (lf 878304193193394216) (lf 129756868476976) (lf 1946361877)) (node (lf 9076653869361651826838) (lf 963875879145439256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 9298239993616737894484) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 846758097832935444) (lf 1056879) (lf 1056879))) (node (node (lf 14832378013) (lf 927847087293972544) (lf 9002947964452679057476) (lf 14832378013)) (node (lf 8389107741) (lf 864776896805077020) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 122606955348004) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 9002920916466635718676) (lf 3162407) (lf 3162407))) (node (node (lf 8486285992611741450374) (lf 79171279847440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 9298239969427482083368) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 1004406082942500914) (lf 16980484331) (lf 16980484331)) (node (lf 3490139) (lf 118759872757796) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 118761349333028) (lf 1335429)) (node (lf 3959808043) (lf 7600815242275805528080) (lf 3959808043) (lf 3959808043)) (node (lf 15906611397) (lf 864786794020339758) (lf 15906611397) (lf 15906611397)) (node (lf 1974385) (lf 882808887433527356) (lf 1974385) (lf 1974385))) (node (node (lf 85771571773572) (lf 100066497314840) (lf 828760191729549360) (lf 85771571773572)) (node (lf 1089973376418857106) (lf 783712100156669976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 8855365002464456196160) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 828737101985251336) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 963877534318641198) (lf 1098997068280528946) (lf 5838921751)) (node (lf 12886417590) (lf 119854821228568) (lf 12886417590) (lf 12886417590)) (node (lf 8191345281055680184474) (lf 105012487553032) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 8707628896098669903892) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 1080977173353726030) (lf 9002956974950468698186) (lf 1269911)) (node (lf 96716463925156082222497824) (lf 1134992876326617116) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564517) (lf 122609640030244) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 882798990016725028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 972878685722312742) (lf 4630814725)) (node (lf 7315267621) (lf 783705508053106704) (lf 7315267621) (lf 7315267621)) (node (lf 131405532717255) (lf 981880382721572910) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1098986074036666436) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854089) (lf 138549404860440) (lf 1098979471933243440) (lf 26939175854089)) (node (lf 7852204069) (lf 92365419511832) (lf 7852204069) (lf 7852204069)) (node (lf 117112149942421) (lf 105561170116672) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329235005) (lf 801715503818473480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 927848737836482614) (lf 9003074058645175894072) (lf 6107144219)) (node (lf 138001394393243) (lf 6715398554930970476572) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492372788973043740) (lf 81370236092436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17248952513) (lf 7231925398996240449556) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346521) (lf 119857706958938) (lf 4362346521) (lf 4362346521)) (node (lf 680003) (lf 837761896110571560) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1098983323579875366) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 115454224236580) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 107212047581200) (lf 1098971775351783466) (lf 13356032135)) (node (lf 131403384971407) (lf 7600923328666862616592) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223377) (lf 9298023804341949300790) (lf 6510223377) (lf 6510223377)) (node (lf 8389566549) (lf 1062972121162809418) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 118760543928368) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 927841584031383576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1080977168320561230) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224522429) (lf 972885280778911752) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10478164982626875818004) (lf 954870335869190202) (lf 8707854098070271393852) (lf 10478164982626875818004)) (node (lf 4094124061) (lf 8855256896282189807644) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 1004417076045676564) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 7674692292762348781588) (lf 3490073) (lf 3490073))) (node (node (lf 335909) (lf 1135039060579942512) (lf 335909) (lf 335909)) (node (lf 1035941177349128326) (lf 9298113868637915480104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 105015708942384) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 909828284765110308) (lf 3539279) (lf 3539279)))) (node (node (node (lf 5033385995) (lf 963859940119330832) (lf 9002857878166480322602) (lf 5033385995)) (node (lf 4362477585) (lf 8855391997673941401616) (lf 4362477585) (lf 4362477585)) (node (lf 133605092925651) (lf 7822284280641524072506) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880247) (lf 129756868477023) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704491029) (lf 92369916264488) (lf 1099008059235991600) (lf 5704491029)) (node (lf 3825655849) (lf 105561169854488) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 1080981565830070358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974959) (lf 936830091722522644) (lf 974959) (lf 974959))) (node (node (lf 14832607389) (lf 981890282822516800) (lf 990910678431400004) (lf 14832607389)) (node (lf 139101174472861) (lf 8043708243428550230044) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 105015708942372) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 9002956945263654748180) (lf 3440941) (lf 3440941))) (node (node (lf 26940786663461) (lf 6198808649475800924176) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698504331) (lf 7822239238048180518958) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 1004411580500721714) (lf 16980484325) (lf 16980484325)) (node (lf 3318163) (lf 891820483057057828) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 129756868476964) (lf 1335431)) (node (lf 837765199679471754) (lf 756683908678221840) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062970472298791108) (lf 927837187193028654) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577312605488510795824) (lf 1004418178241675324) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5301985295) (lf 113262784528408) (lf 118759201587248) (lf 5301985295)) (node (lf 3825623061) (lf 954848888546885656) (lf 3825623061) (lf 3825623061)) (node (lf 51132995510293) (lf 8043735284817523802176) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 118756382900232) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 107214061436974) (lf 8707709980683172020280) (lf 14429642887)) (node (lf 1531963) (lf 138546787385368) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 74773166424072) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 846758097833033748) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 963886881576763476) (lf 9003074071839315427408) (lf 1237135)) (node (lf 106115557171361) (lf 7084333443002902364200) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876165) (lf 120959097602084) (lf 1876165) (lf 1876165)) (node (lf 3506487) (lf 945849385739436068) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1220741) (lf 3441021) (lf 8707709970787567370278) (lf 1220741)) (node (lf 11068532865974057386020) (lf 8043600150440423374864) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 8191291231262545068174) (lf 95665565466670) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 118760544919622) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090457605750792) (lf 783715955829489692) (lf 118759872757808) (lf 10035389090457605750792)) (node (lf 7852236821) (lf 819750793317302296) (lf 7852236821) (lf 7852236821)) (node (lf 121510599237781) (lf 1135012667536113728) (lf 121510599237781) (lf 121510599237781)) (node (lf 114852675792889672658288700) (lf 891787497708060680) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 100066497658934) (lf 9002893916859104002108) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 7822203199355556839452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 1004396185324437524) (lf 121510733455517) (lf 121510733455517)) (node (lf 3285391) (lf 8707664924895688933396) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 119859854639194) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 7822284270745919422504) (lf 1728707) (lf 1728707)) (node (lf 131956832239784) (lf 860285396771553322) (lf 131956832239784) (lf 131956832239784)) (node (lf 3178821) (lf 134148203610148) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 878294295977984016) (lf 8117369126630537445418) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 864770299735310352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948559) (lf 954863183003811894) (lf 16174948559) (lf 16174948559)) (node (lf 138554908754148) (lf 122610043715664) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 1098989367538040880) (lf 14161191059)) (node (lf 135802102669491) (lf 1080963973643681816) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672278) (lf 981901273442500692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513900345131228) (lf 990910674404868104) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164998020239958036) (lf 102265520914490) (lf 7748524331441874059332) (lf 10478164998020239958036)) (node (lf 4362575901) (lf 7600896313666168111132) (lf 4362575901) (lf 4362575901)) (node (lf 1827023) (lf 122610043224084) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 8707709960891962720276) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 756683904919994384) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294601) (lf 963862687287787560) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 14496292912) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 990893079265738788) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1400971) (lf 107212048171024) (lf 7674737340853250474026) (lf 1400971)) (node (lf 62126769446929) (lf 963849493148254224) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361377491) (lf 8043708259921224646714) (lf 133605361377491) (lf 133605361377491)) (node (lf 1112522164304265398) (lf 134155385634932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85771907383428) (lf 1134999476013858856) (lf 8707691962986127622194) (lf 85771907383428)) (node (lf 66524816023607) (lf 1080977167783411736) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564376788) (lf 119854821277786) (lf 14564376788) (lf 14564376788)) (node (lf 2105591) (lf 1062930883167944724) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 1080969474624847936) (lf 9003074065242245660740) (lf 270351)) (node (lf 138551150198940) (lf 7896161312436369653788) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990891) (lf 122608163455012) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 9003001981259928535060) (lf 3359023) (lf 3359023))) (node (node (lf 26940786663433) (lf 7084252365015470014480) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906513099) (lf 819750797746552878) (lf 15906513099) (lf 15906513099)) (node (lf 7584210991) (lf 118759201955890) (lf 7584210991) (lf 7584210991)) (node (lf 3473761) (lf 990899676335603748) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1099008059235991588) (lf 1597579)) (node (lf 8633913991695749628042) (lf 6715398548333900709904) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 8043735274921919152174) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 1099000917242314812) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892722831) (lf 117660831105048) (lf 882806686598234160) (lf 13892722831)) (node (lf 7852236851) (lf 85769960259608) (lf 7852236851) (lf 7852236851)) (node (lf 12544308438262509764628) (lf 9298113881832055013440) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9298289549712696230074) (lf 6789149491433807593480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 107214061633582) (lf 8707755016679445807160) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 6420223628153316507676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 118760074706952) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034801) (lf 936830091722620948) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 1080980471888609364) (lf 1062970472834891868) (lf 1826959)) (node (lf 1153027620231151800) (lf 783718700582027304) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 129757338239012) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 1098971775351734308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 828755793683021866) (lf 9597689991)) (node (lf 26941189349415) (lf 9297978747454954586128) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1135002771931463726) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 1062958370959122502) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956873) (lf 837759151358033948) (lf 891820483057057840) (lf 9731956873)) (node (lf 11363716799950965997588) (lf 954858784151683096) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 134705007206597) (lf 9298113889528636407886) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067245789) (lf 1098953083654111240) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 107214598504502) (lf 8707773033276978577468) (lf 14698111123)) (node (lf 1548349) (lf 783712105122873372) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 860288693830090772) (lf 16980353237) (lf 16980353237)) (node (lf 3457297) (lf 7453313349478921994260) (lf 3457297) (lf 3457297))) (node (node (lf 105563922071696) (lf 131954482479200) (lf 105563922071696) (lf 105563922071696)) (node (lf 14295801989) (lf 864783495485456424) (lf 14295801989) (lf 14295801989)) (node (lf 16107995304) (lf 118760074985514) (lf 16107995304) (lf 16107995304)) (node (lf 3293509) (lf 891810587452260388) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92918464454791) (lf 878301992559493136) (lf 972878685990748202) (lf 92918464454791)) (node (lf 3288719377) (lf 7822347307946563190800) (lf 3288719377) (lf 3288719377)) (node (lf 131955422773392) (lf 8855419040162426601526) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554908639444) (lf 118761349439570) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 118761349333040) (lf 14161240211)) (node (lf 135801968320663) (lf 1080966172666970136) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1080980466318442580) (lf 135804250415303) (lf 135804250415303)) (node (lf 9335178535360133824700) (lf 765693303332306964) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805813397) (lf 102265521111098) (lf 8117477227315245695044) (lf 10805813397)) (node (lf 68723839311901) (lf 9297996768450533867548) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095471648) (lf 1098959680724262932) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408159) (lf 9002893894868871446548) (lf 3408159) (lf 3408159))) (node (node (lf 96218610196615) (lf 864770297587499024) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081278475) (lf 1080956277062631464) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 134153237332016) (lf 8389533805) (lf 8389533805)) (node (lf 3424599) (lf 891816085010481188) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624500363) (lf 107212048367632) (lf 8707800044979138199594) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 9298140877041540218896) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8043744303020015894674) (lf 8855392020763685584954) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693419988264583224) (lf 666607514057605128) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 954848892909928580) (lf 837765199141748782) (lf 8117414167024857743410) (lf 954848892909928580)) (node (lf 8120705081) (lf 981901273039798296) (lf 8120705081) (lf 8120705081)) (node (lf 67626206978123) (lf 1135026961187274842) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056439) (lf 6936723450620822208532) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1135012670153392192) (lf 9002947965552190685254) (lf 188431)) (node (lf 516151) (lf 954848890963263516) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 108864469516324) (lf 1990819) (lf 1990819)) (node (lf 3178801) (lf 828753594659684388) (lf 3178801) (lf 3178801))) (node (node (lf 31338833158153) (lf 702640713149677584) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611403) (lf 8855274920576303972398) (lf 15906611403) (lf 15906611403)) (node (lf 16175194319) (lf 1098983324385181746) (lf 16175194319) (lf 16175194319)) (node (lf 3162467) (lf 118760543928356) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 1106053) (lf 3244397) (lf 118761215098916) (lf 1106053)) (node (lf 12416524425) (lf 6715371526736136437776) (lf 12416524425) (lf 12416524425)) (node (lf 15906611409) (lf 8043645202929371578414) (lf 15906611409) (lf 15906611409)) (node (lf 16040911023) (lf 118760075100216) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187973) (lf 107213658325016) (lf 8707854088174666743850) (lf 1187973)) (node (lf 837769598262853778) (lf 9298239956233342550032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 7822347334334842257472) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 765686706262540296) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 954858784151683107) (lf 9002902918560800620594) (lf 5838675991)) (node (lf 66524816023577) (lf 117655797940248) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357895706) (lf 14497079391) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 6936741465019331723284) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 113260637192270) (lf 9003074066341757288518) (lf 1319055)) (node (lf 1564847) (lf 8855419025868775440412) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 122609505796132) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 801734195516096548) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 1062940778772693030) (lf 4630585349)) (node (lf 7315218469) (lf 8043564121643404345360) (lf 7315218469) (lf 7315218469)) (node (lf 131405666967751) (lf 963865984212058158) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837136) (lf 118760409915460) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13892968591) (lf 131954482479128) (lf 118759604289584) (lf 13892968591)) (node (lf 4094107669) (lf 927833887449874456) (lf 4094107669) (lf 4094107669)) (node (lf 134705007206611) (lf 981890279936835648) (lf 134705007206611) (lf 134705007206611)) (node (lf 70926889558125) (lf 6936741458422261956616) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345582600) (lf 864791194952532022) (lf 990910677626093624) (lf 10330428900450345582600)) (node (lf 138001394393267) (lf 756690505747988508) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 1098983321566609416) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 1098959680723877908) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 117660831187030) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 819747499211669544) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1004400584578973734) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 108856349163556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 118758664699946) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 8855274904083629555728) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412305) (lf 864791190456238134) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 1004418179181199434) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 936836693155233928) (lf 954870333855924252) (lf 1062957271447273520) (lf 936836693155233928)) (node (lf 93694038668630720082395158) (lf 95665565057048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 1080977167783559246) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224719069) (lf 7674692286165279014920) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 927843788759089210) (lf 990910677894529084) (lf 1286173)) (node (lf 499771) (lf 7896026204447548293148) (lf 499771) (lf 499771)) (node (lf 1826911) (lf 891794096455729172) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 8707691946493453205524) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 131952335061104) (lf 1368227) (lf 1368227)) (node (lf 118211393151111) (lf 9298086847040151207976) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 1098971775352168490) (lf 16040960235) (lf 16040960235)) (node (lf 3440975) (lf 846777889042399268) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92368171745412) (lf 927831143100301328) (lf 7674692304856976687146) (lf 92368171745412)) (node (lf 4362477609) (lf 9298086833846011674640) (lf 4362477609) (lf 4362477609)) (node (lf 102158438020455122562727954) (lf 1135007169977778230) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 864783498371137576) (lf 134154915053616) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 981890277923356696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 1135023662652391508) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 882786895388770324) (lf 1056863) (lf 1056863))) (node (node (lf 12684861589) (lf 927848738507571264) (lf 972892981386952772) (lf 12684861589)) (node (lf 106115557187741) (lf 8855301932278463594524) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 12818186276) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 972891878654083092) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 1080943082922508304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772278987) (lf 1134999473396580392) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 882810542271004722) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244381) (lf 990895278289027108) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 990907372917112868) (lf 1597573)) (node (lf 102816082649227) (lf 7822176171160722800656) (lf 102816082649227) (lf 102816082649227)) (node (lf 1810629) (lf 9298023799943902789678) (lf 1810629) (lf 1810629)) (node (lf 62129722499121) (lf 1004410481660166204) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 107214597963800) (lf 846774590507466800) (lf 1171471)) (node (lf 8929061901273685835922) (lf 819740897712504856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 927847084408291392) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 846751500763168776) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 981880387217866798) (lf 9003001997752602951730) (lf 12282159251)) (node (lf 12416630952) (lf 1135026961187029016) (lf 12416630952) (lf 12416630952)) (node (lf 9224371956933029675162) (lf 74773166325768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1827007) (lf 9002776801278559600660) (lf 1827007) (lf 1827007))) (node (node (lf 1269903) (lf 113262784872526) (lf 9003002010946742485066) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1080949680529866780) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 14497079332) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 891806189405683748) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122437) (lf 3375485) (lf 7231970444888118886438) (lf 1122437)) (node (lf 7315365937) (lf 9297942718657935556624) (lf 7315365937) (lf 7315365937)) (node (lf 113813078204559) (lf 8855419035764380090414) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 1098986069003329604) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398537) (lf 138551552344088) (lf 882808885621522480) (lf 44533509398537)) (node (lf 7852204053) (lf 1080956277062172696) (lf 7852204053) (lf 7852204053)) (node (lf 134704470319253) (lf 1135012667535917120) (lf 134704470319253) (lf 134704470319253)) (node (lf 68726792364093) (lf 828737101985349640) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 954870335600754742) (lf 7674728343549600366652) (lf 6107389979)) (node (lf 102816351084699) (lf 6862972507520915324956) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441811996) (lf 122605478903828) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304157569216) (lf 7305712375291212873748) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 6509830169) (lf 119859854442586) (lf 6509830169) (lf 6509830169)) (node (lf 1614019) (lf 8855274917277769089064) (lf 1614019) (lf 1614019)) (node (lf 16175128745) (lf 1098969576328912934) (lf 16175128745) (lf 16175128745)) (node (lf 3506497) (lf 14495907876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 734172510832263184) (lf 6936777505910978658346) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 7822284257551779889168) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 927841585239539766) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 1098989367538212938) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 89620667432988) (lf 1062958370958917680) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 954863182198259736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834291348) (lf 8043744303011894837332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664527037) (lf 972886380290555912) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280084) (lf 963872585778118714) (lf 9003002003250161090620) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 819740902141902876) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 1004418175557320724) (lf 778319) (lf 778319)) (node (lf 3244315) (lf 7748479269057321205780) (lf 3244315) (lf 3244315))) (node (node (lf 303109) (lf 138549404860536) (lf 303109) (lf 303109)) (node (lf 1035945575395639430) (lf 8043744278822639026216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 105015977410608) (lf 16040943787) (lf 16040943787)) (node (lf 3211601) (lf 936849882931986468) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033517067) (lf 963877532305375248) (lf 7305793452179133595690) (lf 5033517067)) (node (lf 7583834161) (lf 954842293893496848) (lf 7583834161) (lf 7583834161)) (node (lf 118211795902611) (lf 864793389479493690) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781975) (lf 129757339123820) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 107213658783784) (lf 6936804531906789441586) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 1135012667535654936) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 1135024762163822678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974943) (lf 945837291111481364) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939732) (lf 981891934036115520) (lf 1062968272469459012) (lf 8117414157133615939732)) (node (lf 105565801365660) (lf 927827291588378652) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990887) (lf 103358321360932) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 990910675210174484) (lf 3457325) (lf 3457325))) (node (node (lf 31338833174565) (lf 6420169578360718196752) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 8043600166933097791534) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 1004413779524010034) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375457) (lf 936856480001851428) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 134154915053604) (lf 1597575)) (node (lf 1053944579064422562) (lf 8855193839290336739344) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 8855364992568851546158) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 118760075132988) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956875) (lf 116559171977240) (lf 1062947375842476080) (lf 9731956875)) (node (lf 7852204083) (lf 981870486713761816) (lf 7852204083) (lf 7852204083)) (node (lf 64327672045589) (lf 954868680561950784) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 1062924286098178056) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 1080959579020197934) (lf 9002857885863061717048) (lf 14429905047)) (node (lf 33539064487979) (lf 131949449314328) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 1004400582565707784) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 882786895388868628) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 981901280086278228) (lf 990910679370924114) (lf 1564823)) (node (lf 141300197728441) (lf 7600842277067709333544) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 122610311200804) (lf 16443613413) (lf 16443613413)) (node (lf 3522871) (lf 118758664650788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1613957) (lf 3473789) (lf 8707745999584586399782) (lf 1613957)) (node (lf 1351139265865973802) (lf 819734303461523472) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 8781650092566125297806) (lf 1135002771931267118) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 118760544133190) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090458612408334) (lf 878297595318222876) (lf 990895278289027120) (lf 10035389090458612408334)) (node (lf 7852040213) (lf 837765192095219736) (lf 7852040213) (lf 7852040213)) (node (lf 134704738771141) (lf 8043735292514105196622) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672121417788) (lf 936823494652854280) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 107214598307894) (lf 7674737350748855124028) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 8043564128240474112028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 105013292957716) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 9002812830075578630164) (lf 3375377) (lf 3375377))) (node (node (lf 10805813393) (lf 1135026963804553306) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 8043645199630836695080) (lf 1613893) (lf 1613893)) (node (lf 131956832239784) (lf 1004400584847409194) (lf 131956832239784) (lf 131956832239784)) (node (lf 3195205) (lf 828760191729549348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1677860873) (lf 783715955024183312) (lf 8707664936990316838954) (lf 1677860873)) (node (lf 1071961176664227982) (lf 8855301925681393827856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448465) (lf 8855392018564662329398) (lf 14027448465) (lf 14027448465)) (node (lf 138554908754132) (lf 1004423677142073424) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 12013723795) (lf 89620667629596) (lf 118761215098928) (lf 12013723795)) (node (lf 101717107859607) (lf 100063611633688) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 8855419056655101018196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445872513900345131196) (lf 1062968268442927112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361557) (lf 107214866743354) (lf 972886384317087812) (lf 10537361557)) (node (lf 8389140541) (lf 7822257242551085383708) (lf 8389140541) (lf 8389140541)) (node (lf 12987084341976450695248) (lf 1062954525352886292) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490077) (lf 9002857866071852417044) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 783705503086870544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436399625) (lf 8855419032465845207080) (lf 5436399625) (lf 5436399625)) (node (lf 9224444023324234301610) (lf 14967046192) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 1062950674377408548) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1663115) (lf 1080953530431176720) (lf 8707755008982864412714) (lf 1663115)) (node (lf 91882494649641645491159056) (lf 981863890047156240) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 120410953375891) (lf 927843784262795322) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756623476) (lf 1062972122370768988) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 954848892909928580) (lf 1135014319756378152) (lf 9002839868166017318962) (lf 954848892909928580)) (node (lf 66524279136281) (lf 113257751363608) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777878) (lf 1135026961187078234) (lf 1777878) (lf 1777878)) (node (lf 2105583) (lf 1098959680723779604) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 1080971125838446656) (lf 7748542346939895201862) (lf 778273)) (node (lf 138551351550108) (lf 8043735265026314502172) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925315) (lf 107764957872164) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 9003074038853966594068) (lf 3408175) (lf 3408175))) (node (node (lf 31338833174537) (lf 7600761199080276983824) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712331) (lf 9297978763947629002798) (lf 1712331) (lf 1712331)) (node (lf 7449731119) (lf 122610043469874) (lf 7449731119) (lf 7449731119)) (node (lf 3490145) (lf 1062957271447273508) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 765703199339659302) (lf 1335443)) (node (lf 3288686629) (lf 6862972500923845558288) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465358) (lf 954858784957300782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194321) (lf 891820484734795844) (lf 16175194321) (lf 16175194321))) (node (node (lf 11745222795) (lf 119859854393368) (lf 891813885987192880) (lf 11745222795)) (node (lf 3422855189) (lf 1134992876326060056) (lf 3422855189) (lf 3422855189)) (node (lf 121510599237843) (lf 963875879816708160) (lf 121510599237843) (lf 121510599237843)) (node (lf 2072701) (lf 6936723444023752441864) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 1135002774548742190) (lf 972888582535069752) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 6862945485923151052828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 118756383383560) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 945837291111579668) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 116561319755860) (lf 1098999269853921372) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 8855220874082240544808) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1958119) (lf 134153237332004) (lf 1958119) (lf 1958119)) (node (lf 3473723) (lf 97859890708516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 846770192460939306) (lf 10134560903)) (node (lf 26941189316623) (lf 7084387473004291375120) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223439) (lf 7822257256844736544822) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 1098987173548294214) (lf 16846315699) (lf 16846315699))) (node (node (lf 14026940559) (lf 864780749122306076) (lf 936856480001851440) (lf 14026940559)) (node (lf 1499191) (lf 963865983540641816) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 963883576398102606) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067245757) (lf 6789203534629336137736) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627467) (lf 1135007172595253302) (lf 8707800054874742849596) (lf 12550627467)) (node (lf 4362575931) (lf 9297942725255005323292) (lf 4362575931) (lf 4362575931)) (node (lf 14832803997) (lf 860290892853379092) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 7674674278363839266836) (lf 3490065) (lf 3490065))) (node (node (lf 1335331) (lf 10939727968) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 9298023796645367906344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 118758665084970) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 936846584397053988) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92918464454789) (lf 837759150552727568) (lf 8707691958588081111082) (lf 92918464454789)) (node (lf 7583703087) (lf 8043708236831480463376) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 981884782378696758) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 122610043732050) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 783718705078321192) (lf 990907372917112880) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 102262634922008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 116556286394452) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872510601273245884) (lf 81367081975828) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914654638229) (lf 107214866939962) (lf 9002920942854914785348) (lf 103914654638229)) (node (lf 499741) (lf 7600923335263932383260) (lf 499741) (lf 499741)) (node (lf 12987084341976450596896) (lf 1099000914557960212) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440927) (lf 7748524305053594992660) (lf 3440927) (lf 3440927))) (node (node (lf 127005338443943) (lf 927820693310210064) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 92367030583336) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 134148203995184) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490135) (lf 909830483788398628) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10537279627) (lf 1134996725959720976) (lf 9002956957358282653738) (lf 10537279627)) (node (lf 102816619585683) (lf 1080943082923098128) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929188018558074372242) (lf 981886979791339578) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693423836756623416) (lf 666607514862911496) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 116558702747780) (lf 864786796906020910) (lf 9002857882564526833714) (lf 116558702747780)) (node (lf 3825541145) (lf 116554675683352) (lf 3825541145) (lf 3825541145)) (node (lf 51133398212635) (lf 131949449314400) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056431) (lf 9002758786880050085908) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 1135014321366990912) (lf 9002956972751445442630) (lf 778263)) (node (lf 516143) (lf 9298113862040845713436) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 108858027065380) (lf 1597603) (lf 1597603)) (node (lf 3309873) (lf 846767993437601828) (lf 3309873) (lf 3309873))) (node (node (lf 31339370061833) (lf 8855139796094808195088) (lf 31339370061833) (lf 31339370061833)) (node (lf 1810635) (lf 837765196256067630) (lf 1810635) (lf 1810635)) (node (lf 16175194287) (lf 1098976173398679602) (lf 16175194287) (lf 16175194287)) (node (lf 3228003) (lf 1062958370958917668) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p35175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f61da847c879f0ec41e744f18aa613c2277c55309dd13b62a984ec85bf0e1416f42e3870a0b8a8dfc383237d0a3e0e5828e8513072c144428d83960a3210ec1c904390f461d883d0879b0ec41e643c987620f221e5c3b1079512061da848089d3154c27444eb8aa613aa1cec38107390e7e1c0839e87370e041cd51c18bfa4702289c5510a25143e2a8850e8a1b154428645118aa21442943c3b1257149e61da9278a4d70724935457f8afe4a1a927c1b9249d47f62a991fca433072c90c5209870a48228f4c1c723d14b362c98654a597031c02281e4a5930484963c7f30e9320943a452c5834a02c40bd814aa587035407e52c1833a1c423aec75d03014afe2b786548fbf1fe43ef4791904a1e4295ec1b907414aee2f085e70b01093e388824f033d4ae602685ad07a14ade051809f00454ad62b8801703c94ace2a487270ab54ac6134826b14ad459e8b38491091a3d6a8b3cf6b0932459a23fc3b508fd4abe1c3809b23d94ab638f854d201e11843f087e3107e20cc3f787db0ab605cc26a52ab8b2216e2954c71f0a4a4a64953c1a9254b1fec0a787598f661d62946c1b525194a8e136826f142d403e097868908c214127fac69106693fc68078ff11dce122c7fa455f8a92157a1dfc033077d4a862d285b8a53f17ec2fc8580a53b19dc94dc7f31047209441152998a9206a4292855aa52f16942da4f759eea45cc247919aa52b1bd437e86d488ff190423f5145876a0ebc26551359eae45142479134a5274324793848f21c111fe06f847ea52323cc455805510f94a3e394921d0b521602946c5490e4e156c945d22923794a261d985d50b014a1e2b8801703cd0cde1c18336a50b0104030528381aa1202940c00f002e018293fd00d090e3fca93ec55309e949ee02081e6a4f315442a9847a8b5316ac2d48710a4ef0ed406a847ea4eb1a4419b500fa01e3bbc2438ef2a01f1254247900ea43b1ca490e52738e560e7a938c3b508fd49be0188066a2cb0ec42d183cca2b7456c8af841922c9078e0e385a503c50ce61c18338a4db0e0c3488338a4d7175403e821aa4d31c5432486b484af0e1c12b5267870206e41cd526584a6498e30386030b0149861c186330c6e0cea92fc58707711ef63f687bca4bb165c3678654a4b71b4492cc4b30cad470e2d691c2a4af03b40a752558e561b6a929c7f5102e205430c52518bea0dfc13280910489493e1b6924d8e560e821c8c71906f206d41ad8390a49717d42ee8616a4931c6c1c752478a921c8c228855ca48b06ec1d052438b223fda8bacfa50c1e3fba2c4d2430b1a16248ba52439fee16147fc524181be120a165c37d059548961bc9224a47f0ec402380a707a148f601191cb05060b8a91dc553239a008c099819ea4731e9c3bac83f0ee948de3f8923590661d4a8efd1df0f891a2e346868b0b0148ce0dd92318136031a917c5cd0c1507960e381e4a387071c8e143a387020e8a916c5930b6910de2aa80a7086d48ae34984710a1d48a63d787f78ff21fda913c1bb018d48960da8392a44700d40678022a4431a24097831ea43f0e0c34c921d8bf21c4290dc55107061a6c38852198c82037c14552178c621962903c5ff0c4d41767e9859322561644894856b0aca089c903905ca42b00d4909c16701e948463488710a41f1ca436a520d8fb220fc3a2520b811a055c0ae819ea22700fc01e800721e6201e194819e8f731ee440e8806a1e7058c060808ca0bb08c4150905d0436444c19190f2a41319cc08b82e2a40f089c03a905c801300440048062a40b004400480c300c5480e2c5802b09320ee2900c6210c3a1c428ffc63f0d360a328fec673022e13b28fdc1a90302156c3ad883f0fdd47e633f91f78e9a1fe441351f5897603e28f9c45523e317f431351ef830e061412b870505c947b62ff8256a3d70df40828667059a19fc3c6883f103d03fe347850e81f303fc00580f880d701d4046406980d6001c03451e98b4a080c16b804903cd479e07a80cf81a2033c0cf44378c1210da8f2c3870c12095a12ac38704a91b7e2aa860908751b7636e86f30dbd46d60e591b4a3c7155421b51e18de2186441e91df907e203a3e0c82b0f814776208840520111f56046801901e91cd639a87d48f071cd43c151db8f8620743e951d98b2616547fc4251870e09428ebc4b923a91d964158764a3ab0ebc1df51d3894a03f28e8c0bb239f1fd439ec8170e79473608881150045472e089810f00450e861c083a0a3931a3c09c850ea38f024413080b8a38b164431351c3809a079a8e0c55108aa0f9421b51bf86ce06e41d051bd86f20e42625c0d30515197602e805f0045195e32e85670cad2e965d282fd05d60be45d34ba5974a312c1768bbc974b0bc41808ba4959746f48df830305e22b2a8dfd1bd18960bbc57651bd85fa0bac17d8ad6a377071c1248214a3730d1c63651b581a618dc14551b3838e15bc14081e8a35f46cc8d791b51fd60a4c87f51b3a3660aa414882a51f8946c68d882a9054a3ed28dbc6fb0de604dc19b51b5852e0ab47dc51aba35625dc4328265120146ae8d5891904c221e28d7d1af236746cc14e82b31f6d46ce7ec829921ed46c67d082b3215946be7e390ef0542445a8d6c2fb05fa22aa8d5c26304ea21628d4c0450092067a8d3c03501f94696114822f04623e128d1c1b5071d) (ReplayFast.packedGroup 6 0x1c149d753b183b6095c9d7c19505c94eb623591fca75716b402683cea5a7029c96953a98c1211729d3c2ef26914e9603e8218a6e70e0c9b953a38062492c01153a1a51e4ae29cfc18f018d4e762ea91e2a61b1a3c98652f1836a4bc29cdc0d301f54e662b285750cb14c8e10c82150baa4c8a9cbd26b08294e568de815127271d5c3d75391812602da91ec5f3012648f29c7d0b3271b43641188faaa717193c94f53898e5a49129c3c08524754d76095935c826b04cc09a8022a70b04ec0cf535d86a24d729c1c105024949360dd924ca43b016430a921d01751d6e39e875a901f203c30b5381826e49b29bfc13301e205ba963c55f258e049a9bec6f50dfa1b6a9bdc5eb0db54de6106903ea6ef19ac38853758bee107a9b9c695066e18ee31d8710a6e306e49b7c72d07414db62fb8244a6d71c8c99e53698ba608729b3c0910bea48f29b2c12b068605429b1c35d0e3646f29b0c5270e320c729afc12b26bb1a1c190535b8b96085a9acc71b26af46f435b9355901a1ea29a9c72925e94d461068320a69f1f7426b534d82724c329a5d2d70c2d4d260d98057268f157c9638124a55b1c8c9569246a68b094412b860304354c6602b931901754d0e1388091041a02dc92893418eea1cda99fc46b0ce94cf699c92fca677472c17253398f5e1fdc2af5337812a108299ac4510abd4cce29392f8a6631a6c28952f983521144138924725f21fd40bd873d016d4cbe005828aa65b0984048932ba37a4c0698080b6a64f1a5499353298132031a993c13b050a0cea992d21906754c8e0a185108ebb48d43ae483b8eb220ea990c12f0d120c8298fc72d0826481a98ec04103c9407e113901ea63717c431340b981724c6639e87f50abd4c5e956831ca62b16940f253138b4610ca988c1390a214c3e3428506a61b0f9428852f983524be2985c3e5086d4b7634388310bea083440787750f324b74122530990321862983c3e50c37050c34d85108c2b186c3728614a60b069c981c72523794c0639f87aea5ff026c12a52fd8e4e46f297dc5ed0ca21b5297cd24725ef48dc0a852f58bd647ca979c09b25a94bc639391bd25df48a418e52ed8e7a02e2975c09d23814ba696b8618a5cf164c2dc52e582560542971c7b110354b8691a8746a5af4b5c2af52df8e9a1eba96ec17b06414b6e017924b00c94b6618e92d78fee206296ac5ff04a94b4e3048254a5a316542d185b8a59f1cd43dd45058d0a1412958c80d10054ab635b928f901a1fc23afc7bd0ebd49963fe87eea4bf12d407c524b807a00fc0cf52498b2216d28e8c45123a2491a91ec0b70c2e48763a0881aa41717f421c51fb811a01860088060a3df024c05c51eb8e32471e29392b8a347123478b5113902a185a879c5ff04a5403e06f86410519211e0e3928e849f0e1c1274845806a482a421c385247921062a491fa907f0044889483d8cca4ab2419c38724c9156e38f855a90631c5c925482d85ee47aa415c267256120962a5900e903b1a3490e481786f249223fcc3a724bd1fb639686268fcb06248f747b3805e43ca1c9c379072509161bf824487c70eac1f1455d8362471a18ec5490ab90b361be82cc83b3070c0ec41d78386075a167c37d059d0b261be82c8858f0df4163427d86f60c72123c37f048d07160e2827c88c70de48d1438f86f20e3a1c6c37907190ee61d383b8875b0eb42314469875a11a2232c3ad08c9141e2a58506883f153c20f47b18f661ec23d1c7b30f451e5e3d987968ee71ecc3b947418f661d020c0c7f903011d5e3fc87568f971fe43e547a58ff21f9239fc7f90e7d1d363fc874c8f031e943c047eb8fda1faa40ac81710291f2640b87c88ef3205c3bc476f902e1dba3ebc8250fad1e2641287888fbb20943ee480d906620c23f1c8330fc51e6e419879a8f0f20cc3c3476b90661daa3fec83f0ff91cce41f87328fc320fc3f047d9907e1f623e2c83f0f891e6641f87988f1b20fc3c647e9901a1fa2098c81d02611f9e40e87e68f8720743e147cf905a1f3a3b0c82b0ec11cc641587308fa320ac3e846f1908e1bc2401c8410de1200642286f08fff210c37847fd907a1bc22b0c8010ac11d8e3ff85608ec31ff42b0475f900615820c0c76303011d6e3b081808e9f1d7c0c047338eb60602098c74f0261001639980048e631cc40024753835215242ae87f110661d4c095814f10621a1c35a87ef107e1e64151831e86370dec18d431f86f60c7a190c37b064114162a5850489ab153426a44d38a9a134a26bc54d09ad10862a7842087c30eac1f043df87560f7a233c3ad08cd4ae62a4855a8aaf15242ab45598a921562959c1b525653fd61c18ff4877f0ebc1df40ff8aa203fa939c38124e549ee0e3927aa51307249445275870649d2941c3b52505490e2ca9242a48f06cc92352258e4e4892920c6412481480e1d39202a3ff072c8ff522186f64882915c551245547b61c391eca3af16548eb51c98a764722129c38704a510ee2aa843a842b072410a42198392086210bc1c9042d142e2a8850a87e30ecc1f84c4b8396312a21ac555086910ce2aa84328873155421c42e1870a0b82172c38505c90b9e1c282e688f70ed423d433b87060cea19ac38306690cce1c1833283cf071c0f341e9838e07a210dc1c9043546ee03c91ba850f072c143428b83960a2a241c3b50905)) (q (ReplayFast.packedGroup 6 0x20a2148c703052252746b647438aea194a398c4fb08cd0a466b487311a560e0c1c082911b5235c2398c2951ad11c0e6be87028e1f1cc43a14703a9420e0c1c2838707020a1c9f38289003215d431b821d1ac6367c1b88d891aee34ac247870307061c3c37d838707020dbc0b691c91b2a133436a84011b0213ec63c820d1839367e6cf8d2b056a35c26becdb91afa0adc6e68ddd043e4d6c6e24d7d87060e141448d370aea35f410f8d329bc31644a624dcd87060e146d24db987060e149f34d7d87060e1c10b4d3d84b64bf2698c25d04da302a686cd31070a0e1c0f182031a1a34f46b694c71a5534f66868d31070a0e1c0f18203297235f469e829f1bc135f615594c89a4f164c25b91d49a3b189c2d94d0d9a3a34341c28d31070e078c10182ad1b723732686cd31070a0e1c2d281e9000e078c10294af1afa34346bb91d71b1d34761c28d31070e16940f480071a3a475c7388013000e130c07d4d1d9a3a34c41c2838703c6080c6bb8e031c5a46d41498de69a3b34c41c283870b4a07a4009800703c6081471a8d2701f612ec68e4e3f897613e271ad4af1c6a0f5471f4e35870a0e1c2d281e90026001ca5783d51c6a12ec07d54c9852652e469c4d0d87aa3432a63c295297235a2a62c6230b6536e610f8db929570e0c1c28387042e52ac10a54c38f221d3aa60c0c327f152fe0839453297b47dc09054bb8aea1952a5cc383070a0e1ca5bc289050e15bc00981e8a96b175403e821ca967153c04a8180a963276417a89dca95f0e141c394ad8b5a01340f454ab8ada00440f454a980860f3aa53c06f0b8a0f82a52c79529471d3409054a187060e1406f8641051d527e01c91d6a6b70e0c1c394949ac30e0c1c3935a9a6334c46b04da982ce0dba6d2c637051134c66988da5052636a4a4ec38507020c32a4dc59523a952662c98658a92f00c4a48549580ea085293bc4d924ed524e2d183cea923035407d4dad8b3212dc1df4d3187060e1414493e70c6e34c415b8daca91f00e48ea548d8d9e0dc2a45c595077d52268e79470a4171164905548786f61a1c3fe54858f1a1e9a13ac725036209d499544798ade0f3423c54838392071c129447988f213c231dc63f0c755206333827b05e20b22a3fc6870d6d51f6327865124c551ee0c68512a6eb02549ba53e18a321a1438c81a926c20d8c9f053ef8366024c9f7855ea8f3050c34d850ea7c71c649f14097812e026401154778ce20b9aa3ac7190a320c72a39c72728e14e460d98447272151c60d9844d0abd51be334810d05994d7e1b2820d26bd51b62938150a8d7041c33284d4a8d31e443ce48038f36200aa33d45d0f2e1feaa32c4ef28c7128c278522380ea072491154618a42147c6704ccd889633325b8c44b087e2dc2a2fc1a9025a146c97bd2f72571203e0d4880e81bb0bdc06e545d85ee041433382cca8b7177435c5459822e13c2a2bc519153d51560d78124a8a7199433d40dd820a4d1a06cc0dd01b2067aa28c03300cd513e23584e8a68f1c7c0d79346a89b1cb4a25c45b240d512610185b8a88f06b41ab871b05f60e3aa22c383026e067aa21c1370671510639691f2a87f04e41f585108d331bcc34a8699238a16029c1c057270550f658d85191619134e0c783c1085e134c22f850ca8771c8c2ee86850a321ada9cec2190c024e72a1cc4411991333621f8ccca86f50dc67f8a85088e3332a1bd43708a21124664543795021114532542181125082a1ac609014e10e2a10d421286a2a042258a84a86b113c2268cfea79f04349e75433868250c61069320a85f0c84a1691bca5fb08341a08689025e4bf4190942d8f361ea2a15c0752853172c10c5239a4720912a13c07504314e061b59380a8430224a105425995a10fc6475423836a4bf2a10c7290bd647cca0fd41d1502110c664541d889a10fc532541b8a861b6aa0cc13724e9505e31b8658a77b4f340a193230671203e09586890a360c849de81508b7b1ff440745bb8b76158c2de5415812606942239413a6c250468e780b6a47b1c8c0d9923c8eb71d6c05b40b9836602e2a07c02f0119047e23584ec815b04ac1bd81a502961d543a887490e6602b408f53fba7f604f4143540d8b2e19529e8c60927a1502e02b8124a7f748649fd8288a813174c10d54078c9a43b2a02c1790641500e07281a3029d500634286b6a7ff1d343ca53fd85423af29fdc63f0a1d4fe60188062a7ef043c16f53f584a2083c8e553f3a496018a9f8c27f256d4fbe20f87c98f921fd2099c53f026603c41b8816ea7db09ec91053eb8a4606bc9f153df821a4f7a9f4c1cd1f694f9e0698286a7cb045c27753e3a5724f8694786b4a7bf15341bd866904f60b2c9eec7970de14f6e049809118314f6675d83d5219d4c5e38c9316a7af4adc12b43ed87da11ac37e850ea7ab0ed41d9850ca7a709ec84753d1814e095a9e7c66905950fb6235850d09da0fb48e653a7820a11349d353cd87da050428853cb8062018c9e3c01301e94d3e1f293c6a5c34b840a547c7a69e1f1a9e4c13d033d4f1e37986f7278b14449e1c18f23c54f0618583a30dea1bdc9d853bf907605429dec7570f414eee3cd8776a55b1d243a751138bba09c42288719248e4ab43fa86eb22254ee601a806aa76f00d404647538a4e1d4a9dac18f0a214ece072810502414ebe0ed825304a2) (q (ReplayFast.packedGroup 6 0x17741358a1b248a2efaaccc3d51fb956462048fe6a5374a6c2af55799fd2164cabc8fd705524072abccfe90ace159437f86f70dae16ec1108f9b00ea54ac997959104de55e2997c6ff0dee0e8495e830b030606ec046932f066d56467f486f72af23fa41389590ab2f0f547ff55958cce184433f88139046204aac9c09b04a156461b08a5b06be563e0448b68ab1b1fd440a8610ab17561cac4c2fd05f62c5aac3ccb106062baaac2ccb30c9232c2ac1c361181d5606abf8cb104b630e2abfc26f04be3032abec09b036e031aabdc043079955e61b0835f06a62e4495e8cb2aaeb15942b19574aaef2efc1b28b20aaeb092c0f28011043155ce03d8218aadf40241178fe0a547022495192bd17764d9e1388a0aa58f06bc96346998dfe1a6298cc26526cd48760d5931884e709cc90e532b83624caa421c57b10851f9e24387e69b8b1c546e253ef888e4fbaa2dc71728b548f6224923ca8db06a4a3653eb8e324faa9c1c1ab27054ef634d93bca5bb0d3c96e532d83624cb29a4c44d26911d4e1a58752aaaf0974ab7553f8b3e555aa92c1a92a7d491e0d99246a483146ca92473189161cc26dac3831b69333e6679240a9670dfca5954618a36518297dc53d25f54cce1b293328ab715242ad483184be20c2ab3c2052acd553639683a28227044caa654598ce65162982c359260936e62cc8db8a4ef129493b543f8a7250fa9b1c1a726c54d860d49360a61b14dc986534d8a724d32231c72708c5482e04e920aa39315448e455718456087c83348e784b60964473556f84b2214aab6c00d001e4a7a41fc075007a010441f956ba68a0852ab4c03101f54f9633993e4aacf164c95055658b3e1684388555f8a6a557aab1c6670595558603a807104a9557e235955d8272143a52fca5f089a110c6614a5f94ee10fc52f555b8e0a1bfc321929ea2af15c42b485b2998f1a4c6634ecf80960f2a766cecd07b20f5c8ab4ecd9d9e0f4c7664cc7827211d429c850e88f3004c088847894c7298caad8443089e331aaadca6314c2110453f55598b9a0fc2aabc5c70b221602531c44d089610fc5315555840e01a2aa9c5a70799554638687050aa60454277954f808e067aaa6c1e105c9552e2218c8aaa93110c6275547aa8e3ccc14c8ef0aa8f0ac414d8fc0a20f441c14f82b72215441e7b482a11e613cbe79782a1053e3d82797cf2f056e441aaa2c63b0519550e2aa809d033d55060d68120a8b3516408b84a309dd54fe28d92b8913b226c44e85808fcf13eca71852d0fce1f4aa9ec1b5035a2c4aa9dca9d01d62df2a9cd53901da03945715539952203ac5b05537835606bc540553584f60aeaa99c6010b0154c637f91e2a48f099404884512822491aa97c5dd0e2e185a982c26f260954b604984490be61082a95c075043554a637b86ff0da94f262a893c8aa4f06e41cf5525825a547aa91c1a9029d54860d9844728e9547e0d48150a6cb069c9b2551d85ea0bcc58954538e3e514a6e4ce5129923722a8dc2b7054635aa398c0cb0e6154660b393b8aa2f18d424155158c6e1952a89c71f28bd5446a888d6b05623792a88c29f053635d2a87ccbb19ba111c536550d86460952a85c4971ce954261b586d8aa0f059c9db5505996e148c6625503897649f2257c4af1c6954060209450a9ff0b4414454fd8aa2155403b83f0a9f705ac07c51d183664742a7cc2fb25bf048496f838ea9e753cc5c854f79c9a13ec73147598eb21bc2a7ac461197153ce28d8d00a9e317ac1bb54ef81a603d2a62c16b0aa21304a6254a38b96086a23ec5530aa2128423e478ba9461e2aa76c5530aaa36ac9438e389d17154c2a88e8aa9d70a846fb526f808649baa74c55309ed539e2e585eea9cb1c8c9a554e389f618baa70c63729bf034c14654dd8cee208c3ff54dba53619faa6cc4b524f9535e08381af0e324b2495c40018b821f4c39a87c30f760f8400087f8a9ab05b436b54d38d52336aa68c5c109f60f7a23ec47d24f2002c2b391d4a99f12ac74054cd888a335aa65c4ad1c692dfe2a88b7f19b6146c67054c98aa21554a63c07d0baa0fc2a62c6d10a8952e631b828ca95f004404654a18aaa2bfc5788445160152762a985511c59515e2a985510aaa0f241e5856d00220fc29cac32306dd4db6173830ca6af2c543248b12952f2a5c9ab8b090a4e2c3a9abc51b0a422c529aac09526d94bf6929831c999f154c2a885190a46333a920c5530aa2334c28b8ceaa47302542fb9238a4231a2440193eca3af4d5435a51b58082019a745c0d5090538d62a985511c693a0631a92789c6b035423e4e2d876a4902701c7190d7137f63d58df9904619fa6f3c51916ed378e38d868526ad37162a485230c8e156c94d867a952f2a5ca2b8a989b7312ac1df4db58e5248420ebc03b03ad36a66d482a1054639f26d4ce81056e3a2a6cfc68f0a15365609c85129b130b440f34d818ce651626bed2cf077135a6016858f077134fe63c867a9a6734fc14887031a65356e39987a69a73069c9ca4d33a6b634e4699935b053e36d269ccd5b1ad234e415b8dfc9ab735a4150829f1ab535a61c183811ad2089c1b886cf1aad35a6113829f07060e04a468df88c5f033431784669a7f0a443818d691bc60a7c69f4d77a96620026b6c5970cb535a6148870305320ac469c4d638e4219ec1c98c798f62) (ReplayFast.packedGroup 6 0x2d9ca898ca4ac0301240f355d5abfa574c1ea96009d0b07fc0f98e849fdf57547f7560987a65802b03d3f12a5540061518edc9f7b400477482a31f79574eae98ff6ac033e3c1118ffeabf330ec12e8a86abaf01ccaeb55f5aa560d9c03555e1a01e0b9a9f9c009005e575c004870d0e1600bc3d993f2ab3700fc2785367abea09c412f826b140920aeacd882b04de4d9a951c70d0e161c14033830f0026492c9fa95e09fdf15942b18fef2546182c22b8b9f8b2a1594a1395fd1ff62e7c1ec95d384463e32951c3a71fde16ec10185690e1a1c2c04d80532b265804afc92a3072a067c03a95d2a5470e9c7f792a30b7558166588c491956199cadf56038a6e1b52b00c5bb0406159438292332b4d57fe74a900707b23fca5cfd2431d2e0f64804481b973e09bc12f826b17291dce3b9881aabf316542b195c72b9603141e855ef82860cea5cfd5ef1776096c5cf41e5809a0792ae8cc8d087e32aaae6c0492b993fbe1d385650ac63fbc2ca85bb0406571c3c5942727511e2e304878b07a156e637f870b0dee1c148f4824eaaa33a540fa8f80a75340541118f969fdf57447f7843d05d216ecaa88a8527520c2c4f38a39100e29fa9d4d5d11fde4ea469855518b7657447f7843d05d256e4698830b2aa157467f7826f04e2097c21e82e90b7656e45108a2d0616275c50e8807145156e69d48feea2eb027cadc4fef9fde0e548ba85650b2a16ec10195d114c61824afc91d8abfb3a5cafdc2231d0d57e637f86f709f257e497d8a850c922a1a8ecc59323b20f6474c55f984ba113461955d19ff6509cae88e92ab8736a474c55b79ff6092ca1354858e4206b4a424ffba012088c7c94fefa2ea34c4acd85950406182453195b71d2537f66fe838e9d273a4c7fd8feeab2f110c6465175ab860e542c9825f04e20ba42dd8203061645d43048a2d143a275c38e81050cce19fc40f878d2ac609ec50f8369145e1774324901ca2eb16542b285630c1657448ba860f2b2d45d68ba9008ab871654135825f04e209bc5058a21040618245268441201245d4adbd5d10f17459400395b68263192c0758f7281d357a4075878a819306bc036c6671b89014e0c795c304a1001632487150126153c0d5867b104e207c3a687cb0302521c3fe8121024a107c064806d0d0a0394074805302620012afbc14302720dd2afad5f5142e096451555f584ba09a45cf55f393ce097456255f18096137c1e753f5864a0a329f8d3f1032a4fd29f8c70d0e161c140cf93f105cd573e655825b1865201e0d78806aaa3097461c8bf3158a55446194d319a62295c12d8a2aaaa306cc403c667020a1c7cae743d1aaa2201c1e855ef84ce0964605559bab3620ac50b55cf8abe1fcc91fc7490f22208caf743d18c121c3438583d1247e0044ae755efaac60484151867aabdb09ecab155518c125542403c6090e1a1c2c26f95530022028c40355eba5f613e2af4c0eb0c960af2af3c7150c9219eaad1c1b52b4557968f4819eabc706b4ad1c43f2b455786020803f05cd577e057900aabbb1c7c0d7855eabb7056ca57c007295d043e087828cabb30c8ca9555d782b60232abcc0352af1575610385baab2f490cacb8e96aba713dc04391ccab5315942b195a8aba31c34385860922ca004405195cf8096201e9a2880704a15546aa983c90022028caa8934506520942ae4c0670e1a1c2c008924b2b92564aae6c2d703cd4a8e10182070b26021c95155cb884e01341e655c986524d12ae3ce951fe60f547fe51759d2645d47fdc3d51ff557160269164a90b5174a42838eab2b1c74aca55c3865201ec9a255c18652086aadfc71f1bf156f60d695a2ab771c34385828b05120c9406b819eab7301d412855b7830e058c0358250ab6b4b242af55b38786135aad8c369051956be09095ad82f2052aad0c1b52b454a8e2b485650dfe1c2c37b87050136569cad092a2ab571c34385816723cd56a691980c7013a182aad3c09b2b26031ca958323030a4db2ad2d2b32452118aad1c7272672118aad0c4090da9567e0dd83a2ab0b1924896557982ce1f529eec01901194cbe29e86d4a5470dc41bb807f02c651148e5830ca48b02241bb43a78aca1bfc37b9579074e08bc1118fc71f16164c03a86d71fd6086412592452b121bdc1ce9584a48b08bc1ce860f04de09c42ee92451fc2296c06182089bf3536c2af43a78b260e9a6b9c4b309f135be24284f8874f08bc1d3475f8cce19fa353c7f30cce37e2315c66727b90e9e37f86f70dae0ba42b385650ac61c343858feb0b2a3f6c1118f8b2a5601d410c8609049a0e9c103932f1d1e18ac3538cb304da0f641ea8a871fc23f7406291650096067ca22814319f61024a798fe68d4f1aa47f384090d430f647f0462b8c1e09bc13885dd1fc2296c20483f707aa02247f38caf1fca3f745b4851b079232a426c859b8286144a1d3c2231f16159403a821904963dfc37b9245074e0e8495e81bb281e3a3c0fa8be5142e1aa40578fe708123f821d3c6f7248a0e9c5f2826719650e9e37b924504463e2c2b280750432092c7bf81c30c1216547ed83a71ae635bc2c185f10bb61a9c35486a11fce0ffc7ef959f04ce4a8c59481a7071e1ebc3d387570ffa0554315859b0ebe480aacfcbbb191a07d42048e8f1fc210647ee959d80864592acdc26d04d22eea922c26f04e2)))) (q (q (ReplayFast.packedGroup 6 0x570e5bc88071689441e883900b1dda0a8c7df551fa46e547a6d4cda92b8557b6b26825d17e657b45fe564d9472291caf6c1052bd94b1e96386b2ac972f8c1348a84ac9329e412e8c2eac8329fc12e8c32ac7f27fc12e8b3aa7eb4fd40cf5625808610d2b02c25f04e228b2ae5c25f04e22872a9dc0e52a7556ee1a995e2ab5756ac57547c78f8e1082ad5c26d13cd200e401827ca41b483409255a98a4e0d74ad24fbd820e3ef2ad3c18d05cd56560829562a5cb06a41a692e4a5df1444285813d24e14b861a995a0a2c71c9c9778462a20b2c44585ca9b28be2c2a83bc10520e703943c54fbd87863cd633284d69e5f1c8c2af4ea38e46155a57acf2f1f791e2e0d192e102411df6787821f1ded109e3ca874d27050e9e1af8b66821f1644087856b0f1616ec83983a7043e08b4ad543d187a2097c1378ab887a32bac12d8ac4821f15ac1d3821f045a1e2c213809b021e06ec2b286f7074256542c98f34821f15ac2dd83a7021e109c116821f1d460ba4304822b07a22bac57a95a316210f46213856b0f160e9c2dd810f07a208b410f8ea3013608ac3be843d2c820c323bec26f0be2031c57481a12c7d0f46116821f04063a8a087c56b074e08b43c580ab0b7607ac08795a920e608ec83b838904ee1df43b2820707a13b0601683b887a3159c0dd809b06161bdc1d095bb047607ac2b185930b2a080c1e88ec103ae461c1509104a0ef41cc2b583a70b761e2c115822d021e56a41039077087a164c8b182e90dfe1bdc6558cff081206b439086d5071e34043d588230c921a028b1c20305d206bcad096412c0941de10185650b2a1c14ad396251d920f648995073ab5216ec10384278aca158c305856b074e087c11685950aca509c755916320e60f5483e842720ed56a62b5878b074e087c11685bb2b523a8cad5c2052b26164c02e809b0ad615a42b2870d0dfe1c2c06091752a56488c32e813b033e035c79a83369d4708242ca824b1d4556a62b583a7043e08b42c98565284e417c156908a9d47158c755916320e641f41ea95cb20ed043e087856b074e087c116878b0b763a8c37b81bb074215942c982072b5202fc79a9595806a56aa751cea3021e09bc12f856b074e08b411585bb0f16081c60486092c8e080c17485f12c8232b4aca8c46ac8f110464556418136564c2b585690aca1c148ba952b2c4a0314b209645810e472ab20c70d0e161c14173832f033d5896ad3913e9d4715acb2083a6821f09bc12f856b074e087c116878b0b7659040874e8384de097c604410f8dee567c2b185951d060144102810f1d461824abd8acb223244741e99624ac87199c17b867e9d471bdcacf8c08821f017c37b959f0ad61c14172818d021e3022741c6f72b3e08240e98c090c1207741258e831d45590611685f1035e58fe225958ca55b4ab4090563d81b6067ab1dc09d00e601dcaa195f1086958e627c846b09ed58de1aa95a4ac6b134427b56338e3e58c609291f70cf5589e08b82e4aad31c7441653f3aad245ee00980628f170e9c8bd85650ac64fcc115822d043e1e2c30594271d56458c83e84272c4d1e2e304845d0c124fcc3c5562f889a1c7c83a4ea39d56092c75153f38dee4fcc00492bd281d4efe1ce83a303720dd28b1c3d9277d3b4e8b18ed2ac5b1bfc37b961986d61b6a8bdc3a7045608b410f8d312c321824531917a9d0741ccaa98e82ac33087c116822b1a62182422e8d310c121e2e531878aa2f715949f9913f2c3241aa3c5c5631da644fc83e824b0b2a1e2c8b1d16307aa45ea83ac1b320e3157c77fd1cf0165075e2ce81d69d5341c483a83d51d513be677c82a11dfd58ae06d93f4ac530d541c7558d8e4656342af5627a0ee0f549dfc59520e540e609693bf280140de76b916f07aa460a760d0371d460f5481c4e8387aa41da6d4cda91d060a7c7605625a246030c762415382a605c40aa47558c921c5c3aa8757104620e4b11d269258f1ba433c47598a921d64a3641278e3e4b1a091c12702e6048ab10c0ed2551587e0bc814eac3b20bc3594f359e6a0adc14f908b2bb2444279acf771e1a0a84a9583231e69586e29393612b6f48dc0aa4fefa2a20adc7aa4b9f84d609c44f647538e321d4a41fc3cd014609421d3c3a71fde2e7cadb883eac33002422e86090431585eb0982712b0d56de37b959f27e54fc627c84f7093e13c2087c5690ace1c143f282e527e2043c1705575aaea5626ac4960eaaeb09bc138960905e228c241fd575173e3fbc1d3802f2c2e02f40608593040a20fcabf80532b6d585e1d393f3173d5826137827114b1581e1118f88aba704ec32e55c982da0ddaadbcacb0ad21594b0393aeaaeb2e7c7f783a70dee00bcb0b882b1036030c05e80c12b92165440d86090aca55d4adb95d32b3a582241fc5690aca1c343858fd71fb2088c7c4952b107e0c8c9118fb79f6e0a8c7715617805e0e8cacf80610f65585661c825d1509584eb09830305e22762b09ca3b05de27a2b08ca1904e22f8ab07ccb105e23122aeac9ef01ca275aac3d58706060bc456a558798d20bbc58b4b9f9fde15942b185bb041216545cf95cb2b0e509caea55878ac6572c2ca824b2ba92e7e2ca85652b6e2e7c12595fd07b2574a698cd3104de09c412f8a20aaff561c137825f2afd561eac3825b05fa30e2abfd57f06062ae2b06ccab2c17) (ReplayFast.packedGroup 6 0x3fee368865696472c8c7fd52a5acde09746044bb98152067a553c6490e3e4a92410c71f154e09b44109583181e1924a3887f3024e208c291851928a6300c5dc8c06954f28bc5538a2090431c7c1369583181e2cc432494710a4e049a370c27b0cce0ae4370878502f24c72370c2b90f0a1e1c3cc8821063e1b8433c480384f6200a98ec78d2ac52e865d0826904b228b25d0cba104ba2862952c557024f1fcc3f88823101a588a087c6ff0dee049c97d810e99fb547c2ac410f821e598c2ff8565177d0556076812b178d049e087812702aa17fc56482590b622aca5e3c43f0352149495245e780f20862093c10f0bfe179c0934bbf89f231822f3c5e70aca1bfc37b95eb18c1049e0938155021e17fc2d88ba99752096c12c8bbe9753303c1338ba2824f4c740878127271206ec2fe85ff0ace15942b18ba90bce16c496593a909ee31825d4d34702aa043c2fe8ba90b6209645f0843f178d3186a1390829753043c98e85e90b62055437b81272b3e4d1c67e83bb05d206ec9c485fd0bfe159c2b1967d04b22f845f38bc7035e1c7cafe8df90fde199c3e28ba918c259ec9ba4cfd821e13e42f4967c98c313dc24f830b022e4fd46c04b9399fa201c6304b519726201c5a853f18a26063427853a983761bdcacf870506d20c3c08b93f52bc213c29a3c10f0c3e1874093938902aa17f42ff85650dfe1bdc9d4934725f65a029a3c565021e17fc2fe812702aa4e2430e861f27521bfc37b92fb268d2c8e1168b22a68f158c08785ff024e06ec30f85b10c3a165437b959f05d24e240aa85fd0ace17c43828c1b187a2e8c61b967d0e3e016c0d7855f01ba4d1c3f78bf702fa04043e293f527e14ea627c967f2d020da410b9083a1064ea2b40cc1b087e30dab3fc4f92cfb464c1169006aaef06bc0829576aceb30dc61e880717ed55de0728a108cd3043433452a38d0a04b483ec6b5176b20ec0a74b23a0fa087c8044aa786b656820aac10f0b62055408785ff154e2ab412c8ac2954f043c0aa931d0bfa17fc2c9861d176a09645588b23154d2ed655d8ac7164710fc324967c82ab2c8c08785ff02aa16c43e3cbb504b21f1a5dacc0904ce2e720aacb23263a049c08785b1021e17f42ff967702aa096412d8bb517652ede343827c976b096c12c81af0e321a7c2b285e90b26165421f967d2bfa191c3f787f1176a1f14406937507b61054a1380890a2a14c47fd9577176e08b4a0041558bfa17fc0aa4b9586b60c1c40b4155972a0c24133805b180210fc0aa91d981122cc25cacb95060e59d2591c10f024e4c7459191d904b216c437b959f17be0c3c38a86490bfa2f0c2b185ff03764b2c37b959f05d24e2419e85670e0a1a0441388210fbe1e1c7de8bd1022e4fd417384f104f2403c15d91bf01ca2c9a8ecc5ff186a19240dd86f72b3e4e242ff85670bd2164c2d8967d23b22e72591d31d16464a8a9d0d3a128fd2c8e093810f0b6209640d787190dee567c174810f0bfa59fc21f8bc50c921a0441387f72572149c0448b22acff09640d7810f0b261874b3e864901125994595567da32a08b480552c79046203496352a3a63a4a8a9f8c41f27e259ee1ed8414a547043c2d881af0dee049cacf82e9021e4e2419e81bb0bfa17fc2b385650bd259ec21f8c19172e19248ecc1cd23b2021c951567b8e32157c3f987f110462034b3d822d284e3feab3dd009258e07345d056799586096c57455bd860e56f2963c649258d3016602826704b22ae2602caa104b62a925dcd55f18091f1e12d8bb88cd30f0c33487c6acef59dc1338259181959de5d0825b177959d65ca8b97173a0d6caf15083843e08b484153f58e1a1c2c38281e5079a0b9c009804727e959ce25084f0a63b049c22d810ea5974c749654eab843e3aaab38c1af1b8a191c37493eaacdf2954b36c25b145159ae4eb825b13b914ee29d9310824f043c2d88126a97b52f433d566797e209ec5fd566581ca5992ad6c3030e3e56b2b29c73f0f4157f638f855ea54b4a942ac4a11a5921562093c10f0bfe049c502ca11140a099c12c8a20940b2844502825b14152846134826d04ba2e520aac36526c24d1c3f88179246a51b2093c10f0bfe0554134825913ae016c17f81cd00d2159437b85e9024e46fc10b95fc824f17fc4eb89ef0bfa288c51480e5024e28b20aac10f0bfa17fc37b815513aa2814506966726e246fc927833d141259841068687012a153c2f887052ca6285421f87190abe1fbc3ba87990f8a521c123827d0842074c16282790786281c5089669822e0b9ab33c10f02aa27544f681a301ca0d7c2fe8a0d0dfe1bdcb338a1b25f6283c50a843f0a4a56dc2ac5667acce10fc50a566793aa27b40d180e506be586c50a41558bfe17f412e8aa1172e015c221809302aa2c749279661173a41c602b81ab0e3241c20aac09303561bfc2f8835f01ca02cc39b87390f8a48d420f815502960f6c28a8129025a14445cd4127887e049ab32c3632c35598e2f4810eacc32e8c12e8a1aacbf043426a565da2ea4d12b2bd6571651596e5f28269150d596607280eb16f556b61af95acac3b1bdc2f891bf249e29145418687290e1924b0e55ad835e157c3f8923501ca56b4ada521186fa4842953d2a70639595e13489feacab09a453f5653835e06ac50a561184d65842b28c71f17c5593e778821f1e15)) (q (ReplayFast.packedGroup 6 0x68c0a386f703760e84acf82e9021e1c14b498375120e244c48a8c37253e1c540728649050252fc6138aa788b6045c50ed2cb05cd241e0a3837503460cf408788e18e3e5c5cb8d96b51242247c94f80e52d3a145428d96fd186103261748c332d9630ea036c3032e2a578408786ff0dee17c403688e101922e8c2fe89071226245461b8b39182a2fc494f8715237e4af42a786672bd22fec19e92111859241e2fe8a1d120e28ba50ec71f035e1bfc37b8aa710b2215c4f78a1d253e0d8491f91bf2bd21e7450f93ed144d2a9e2fe86f717ee4af419e8aa7020a199c0d78649100e02bcb194aa78bfa1bfc47c88fb17d64a7c22395e9154e14645f74bf7965a5ae45994ba398662cec61d8bf30a9206bc38f91bf06fa199c5fe8687121348fc3ff40c991c203240d18909173730dc5f887150c922e6633381052d55242648496b5145d24262fe96b5120f306c223967491c31bdc4849721173206e41d1830b11c228a41348b9c91c306bc08786f7173206e48df92bd07460cf418589070dfe1924470885910ae287c94f86872bd24f8c28c8a2691c317f437f826911c2237c5cb929f088e57a4553851917352e6608786f70e0a22dc45a971f253e0c2c1d1839d030a5a3c1ba4909821e068c06485f90bfa17ec4848a29186e09a438a864901ca2e74a5f830b2dde309a484c1a3028e043c37b870512120c2c1d1839d2d4a06141ba82e3050255b494f801d0119242638f969b120f2e8c1348a2e819330ccb5a8c3a80db5c54af086f70be22e64b8380c90bfa241c03692bd067a24245148c3717e206ac38a86472dbd242638f8bf680db27bc59f8b2d167206cc0364907944a307c4838909184a2fb4608837d0cce04142238004819330cc61d8c2101922fcab83d71d2e2e30dcb7f8bf09733578437b970717325c4418583a3073a06e419e8b3f2ce22ce2b88d71f257a0cf4b8882691452380c5175711ae222e72b8fc9ef04d22c725ccca25166a09a40dc971f17315c8659d936703725c7e18583a2ae0f57840a3971d01ce195c07c95e10c965c1ca15877cae3b068c60f971b984a1c7cb4d571998663084b8bc71f2e1d204e409867cae2b1834b7b5713973a2e649548b1ca117422c10f901cad17173c10b4bf7835e59c4b458bf6ae232e64b388ba2ae1f06bc29280e725324b243f88179246a053241dc35901ce147c41d4a7f995609b453f570d820e19941819680ae1704ac83b5709aa56420ab7fc7152dfd5c1e07c86572e0b3bdcb81c22d1eed5c0623c846d2b055bfe0d180e70c8e5b5ab7ec47128f14c76082931d2dfa27cc4fc95630c9603ac3c787872a695bf698e827b13e54c760d181050cce0394b40812114821d1413d931cadf714c491556f9a49e2212b7bc10f2d2d5bd617b830718915bce31a864f09f259eab78c2231f15595e37f86f70dae104c36c564d845a087c78652a9a59205e495455e98a6a5a0aa02c1af2bfa1fbc3cc87f310461e24181864b01d657a433d95b5043e1ba4a0252a981ce4aa2a52ca3905ee0394b6b8a39020a19143248a87249e5a841b489ff2c9a0394a52523f820a199c91f564b8a2a13325cfcb9f2cad5846b08964aacb7596c13582711435380e0d787190a464ae43f8880d0fe61e241b080eb0c9a380c11682bcaddf1c140899209022e5bb6aa9962309e15bae31b865b0b020084ad847c9887e0f0c2af87c9266d5ba600a83cc8cd3025421f8668adcf441c6d483d715e958a60d39628adcb071c10456e38366111c2af56e183f63a82b1bc2fd2c6d5b7e07596d6adbb15bc2ba860aadb703941aa883aadb35b3494f483b834620ec1c7561f81ce06b41ae8529102e20ee3d587af0e921d5cb0f414f829e20ec93456d7820a199ca5e56d585f6578ab69c5332455472623a91c8ada31c3437f870b0e0a4a7c42381c903965ac2ab9c281066a55cc19b56cf827e0862b66c64f265f1bfc37b932ead971c6407285272d395b260ca80c6ad8f045c23682e703ca3602997c5eb265d5b1637f870505025ac6b5882e6ad871914a94522f8dfe11ac6c0850b0b4e0f9491756c1821e5a6269fc307288e192469f56bf869202b2b5ec18307415aee00e929ead73111c403507d8a5241f2b5bc10f0bf616e2b5ac71503525a6aa0dc6ff0dee506ab59c3cd1b01495e095834924ad5ac60c6833aad5f1bfc37b85410c9e1b529ffc27b02424ffcab156ad88e20f9428556ab81ca52f26e2c1af1b895aa601a80f4ad4f171c2f7568b820a5a2ab52c1c703960b82b51c5cf284d5a8637f86f72d3f14f436c569b86c65a6ab4ec1a325721fcc3f88749246a587eb0f8120ad37149c3248127824e4ae2b4cc59f0b695a5e2cf85b2ad2b1fcc411867c826313e409856938616567ab48c2f7100d54ce3029532ad1f0a04171568d89f247f2b45c6672d015a2628a86d8ad0f11d4b3d56858e2a191c33d567f822e59fc6c052df85f64b7ab41c4712ab956ce08695b2a68f4d1c7de52df835a4b7ab40c0eb0c9652f2b3fc64105cd4b7e072835525bd59f62388642acf713b427481150799598e1da83b109d1588e0e583b50c821602af0c5ff0c0e043c2d95583850e190a3f2c30b2782076c3f2551f805e019a9fac2b5202d4ea61518fc0a59306bc07392c925314d1e33287d9103e19fa371c1c9038e564a340d1cd09dd19f634086e30cf9) (q (ReplayFast.packedGroup 6 0x153c33d8827103e1f7c3c687fd1f7a56543428b8104f22e1423a94792ab6496cb3d41318dfe068c072814f0ffe04c41da83b30b3626ba3ffc1c9039657bc4d641318e2a039432481a3253e04c4b6b8b3718b5053e3428521025a053a3c2c0e5034619eca5e882702f22872098c71501ca19240d1865701f25b5c0988c548c571bdcacf82e9271206ec2fd8259021e1c14b4988ed11de4a7c0448be10e2a19241ba8b270502068c07294bf154e2f4215cc25d04b228542fe8a610a9e043c43a8873253e2a0c38a86f70be20c0c1b086490e9e28dc333862b2c3a46fc1168a4504f6521c3c282b88c57192418187150c5627f23a7c6f7061603a49df46a3815a01b412c97152bc21bdcb208bdd2b3e5a4c1748c6301125c5468086490e2a2e2c315c1a31731032632b84f9210a087c80b40adabc25c5403680ad019217e42fe85fb0d464e24315808906e918aeaf09715019217e42fe85fb0d464e2419e86f72b3e0ba412c810f0dfe17c48df874f0c562dcc21f8b508c5759c438f81af0a920dfc3248127120e199c91f96d70cf61db43ff862b103d241e45c88bb168a241c2c041278c921c7c09349078a2a14645a4814308e2143a3a7c6f7237e06ec2fd85f92d2622c445989068d471c7c0d7854904ba043c37f86f70be21a8c9df82e90e9e0c2c4848a0310fe22045258a3d0b020d1c333810524225a0453e95e914e1242638f81af0a9209741bf83611c06192448481270e3e06bc2a485150a322824333923f0ffe1a1c520885f10c227dc5214a0990b621745198a3513ef5a0c2c0490993e627c4343866712111d3e0d7825d04b259841b08e030c9227b44298a0f10aa28242c086872bd24f8c28c8a128d471c7c0d7854904ba09641bf86f70be246fc4278a0313da21444fb85810606380c04a80e913f227c43338105247e1fcc3ff874f25721a140948515245627ea064c71f0a921bdc2f880c9011206ec1d0833d2b3e0ba438f81af0a9209641bf8b9116521924b498b4d0cce48fcb6b867b0eda1fcc3ff881f257218ae351878d28ba565411e829f0471032612e837f0dee17c44ff8a8726ce0c0c0dc91bf0746291c18586872bda18ac51c40ad80da0964b8a95e1021e1bdc056959f05d25c5c0648b1c966f050cb7d48f58a6251e2064c5fd028e1bdc0dd83a106ea0cf4acf82e90e3e06bc37f80e52d365a7428a851b11ea5a4c5978b37253e0324b7e8b93087e3312064c0c919b52cde0e481cb2bde26da597c3b528f226e247ac8f711ea2f345ed96fd253d2c760a386f703760e841ba833d2b3e0ba438f81af0dfe0394b4d969d17ca1454a79969319f603269e6814328f24c8c99240ad84ba5c54056830304ba043cb8b80c881d31bdc382830b05020e8c0c282e281931c7c0d786f706be0394b4d969d14e221fc44085150a364a7c53e922b030657dc1d040ad8e3e06bc54383032d3501b6036924f2e2a57840648c33167217e42fe81a306060d7c0728c150a9e02b45f8810501d228a4926836917f6599c095956314571e5450ec757029503a69278b3901ca1bfc37b96bf17f60da41d08183284e0ce2056d5e101925c5461985fd00da493c59c80e5021e24542fd85f91226160437b8705015a28a4926969306d22e74b4581cd2d9a307c07c864b1dba1df411186cf1de902b660a854f249e2ce4072835f060609a45ce830b02260e8c1ce818506d20b8c5fd9623015a041cb598c26819301b492797152bc2043c0d7871f01922cec45b88b50bf217ec2c0830301d22cb433381052d025b3459a40e980da493caf080c92e2a2cec2fe8b33021e22dc2fd85f9116a160438f86ff0dee17c43828a2b249a5a4c1b4968b165e5b3458e81cd067a06ec18188b50e3e06bc59a80f90c9603aca0280e90efa10f408096eb143928ae92789ef2e3e5b8c9f7830b0fde0f6c1d1839d0f32060c0c2833d06d20b8c59782792c4648842898b3681930c0c51595e12e2a01b4064810f1736493419e83692e2e1c7c37f80e52d3a145428d8c2117da5b3494f88fd2e1623e25f6c71f035e2fb4b6b85eb2d852e6e08797170bfa1c7c37f835f01ca5a7428a851b18422fdcb66929f12062e6c42b4bf797da2894b5c8c1094575784b8a806d01921c7c0d7958717e60394b8c81052dae048432287452d421e341b4956304f62ff2064d24f021e1bdc064959f249a5a4c174833d06d25a2c515871f0dfe0394b4e85150a36304cb66956d18424a7c00f88df01ea2fda5f7cbef1db930861da83b30a162442609d71301f22fde0e68edd0bd62fbe1118ef494571c7cb8c8bfd01ca04acb4e85150a3630bc9178c290f17041c3c540c981920c0c2fd85fd0bf2043c37b870514560c2c1d1839d0306061419e82e32c461c7c072969d0a2a146c07f8a2718262e6e22395ac94575c5c38f924f021e0d7c515932f0c9e55b4046801b2d7528aeb8982691449032637b936714560c2c1af95ad0746544c22381832c924c3460b406dabc201b40648b9b17d7022459c4b9babc25c5403680c911c217f437b8b9b2b3e0ba40448b2d16662e8e21f880697375784b8a806d0192238408786f72d2606ec1d080890bf617e445b88b506ea241e2c0845b284e4b2cb6248e181122cea064c6f700da06ec1d0833d2b3e5c54af080c9120e068c0a3833d05d2578408783751736068c47049078bf6) (ReplayFast.packedGroup 6 0x2cdc527866981ce054a315cd310b36043c37f862b10b2288442b8a2f253e0d6c51483072b5259c4ad289ef144a1464af48a268c5709b4604859b04da34c42fe8c010dfe111c1818820848f578408782471a62166c315866904da23fc480929f254a1c7c2fe826d1802111c37f86f72b5a2cc42f585430db65abcb16833d180650145fc46698c565784123859b1a6217f4511966f14420c1cadd462babc2091c2cd825d04b62954087825b04ba218c6988865253e19a44fa862b060606bc38f864b2e1a29448e48a530a2e5a542ad466986065c5c315d6cd149d166e2cd8a2d04da30322cdc25d04b62962123d7152bc21bdc2f88705249e0ae4b0a85fd2a6e091c59e8a2d183230d41af80e527b6153c223859b2a9a0e740c2836917fe0dec095814b0ea21f143998421020e04141e08c2b17ea482480784f08b3728b42fe8c19088e2e849278b3d01ca043c48d891d253e0ba41858bf5020a19a4b668c22848f043c15c825d10f65784b8a961510fa4a7c2fe8a65012a493c5008ba10dee17c4382835f01ca166caa6839d030a0da4b458a4902560834315961305ca0b8c0e98279048d166e9278a0101ca0ba4185859b147519a62928a108b3704142fe8a65150254dc2fd85f10e0a50743348a1114ea1494b79932f14dd11e63a293828573166caf080ad057249341b4968b067a1bdcacf82e9026217ec2fe924f00da043c37f87050efa1e145a588cf11a22dbc5ac866704f64a7caca87950f1e1f7c3cd95b327da2e045c284792de611d4ac1478581ca1e14095820d01ca1e2c83b8935126e5b623c2c1a30bfa0dfc620895512ae31dc082929f0a9e025409087450f1a1ccca2e8129025a08f463f96d30f151df69268369249e096408786f72d2623b44778b27175a4a7c072820d2d9a1df45e4459b8e3e06bcaf080ad057249341b4968b067a1bdcacf82e9026217f4927806d021e166c3c287ff041a214c07588b1108e09ecaca878d103e1d7a458d5c3087e2daa429c5fd0ffe1c7c0d7878b108e04149ff48478bfa1bfc2f88705117222ec5a1929f0f92193cb808b468fff2d045d18b548f0b1c7c37f97170d460394b4e85150a361e14106878b2d9a1ffc1da83b30a1624ca3ffc5fd2ada4a7c00f892b01ea116c21f8f088f1703e427c8f0a8f0b249449196d9187d166e92683692d160cf437b959f05d2493c12c810f2d26166c58f88b11166083494f878501d65b345924785ad9a2c943bec0f90c963b743be822d0d9e3c322cdc71f04b21bfcb8b80e52d3a145428d859b041a1e2cb668785076a0ecc28588ea8f0b55b494f801f01ea1e123c5c0f90f0b3b742f5822d1e19166e47188e52db22eaa15cc1310bfa17e4056806d04ba578415c8a610a9e0254927825d13fa068c12c8a1506fe0c0c072835f0b360da4b458a45041a04ac315830b146e041413d81810f420c6a315d5791e09166e92789fd06be03941bf86ff0dee0e741d0830b030628dc2cd968b148a083413d8f0727ce413a2cdca37020a0c0c0d1833924ea086403e82792432144caca8a770f2a04b40c04247848e4eec18d42b98e3e04c4056924f00da0974af0810f06060ae42cd833d06d218ac4f8884f10a25b6498e462b86060974b8b86a310b62174b6c8a328b37578403680ad02620ae4181871f0bf2493c12e810f0e1a1bfc38586f70e0a0e840c1859b2d1618ac4f8884f10a227cc13d929f041a0d1c82786372d3e4c72315c3030e3e097437f86f72e2e03941af969d0d46145442d885d14664e2c36c459b867249d410c8019051618dc90086d685730c0c2fd85f9249e097412c810f0e1a1bfc38586f70e0a0ae4b45859b067a18ac18583a30306061417182e52c461e1442889f3108e083431b90610c964cbc4fc478586061c7c38686ff0e161c14b8b80e52d3a145428d850f10e229a4b6688468c570c0c2fd85f913da214c42a97170b025b34507459b86061c7c927839d061627b442988552e2e03941af8581141e5a743279688857317e437f86f706d20e74ab9830b10aa5b42098c0ad249e01b412e82592e2a578408786f70262567c92682e9067a0da415c8bdd1716320cb49820d0256318c13d959528d20c6a15cc71f035e15249268369067a1bdcacf82e9249e09642f882b90b3618ac333923f0f3a1fcc95c85150d462d6c106827b2422565418d8b870f2a04a43ef80ff08be11aca358b828d4706bc38f923f0fe64ae428a876d020a199c0728785024219143a295290f1a1764a2e9595047a0a8411c462b8e3e1bfc382893912762d34072969d0a2a146c62e93fb0c563144a99864f2cf918ae0d785f10e0a10fc3e4855f2b6a31643f7810108d61f1427883c1266d166e38f81af0b36199c082968116f65c2c63e459b969a5c5c62b42b98e3e1bdcacf82e92d262ca45d7971701ca04ac5e5969d0a2a146c5eb922f0f162f4a098d6410e3e493c4ff81a326ce1bdc382830301ca0d7cb8b969d14da145428d94a514f20c2c1d1839d030606141b480ff201e0b8a056c6a32bc201b405682b927121bdcacf810f0c56022417485fd0bf20dfc37f837502622e344e189c51996319c0d180e5253e153c04a810502421d143c687d90e6656547de8129025a09e46778cf7067611d49d2851282630dfc38a833d05d217ec2fe85f10e0a19240988b4b119e23445b78667253e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ecacf83a12d260ba419e8281237e1df40568cff1a0a31a46428549035e1c64343810504f608349ef827d19e21e743d0955f0f2233e4163812f047e06023bec6f701d2567c17480e72e2a02b467f8d051c06338a140c6f701d206ec1d0833d2b3e0ba40739715057234145c796cb19fd039e40180e700da096407495e1021e1bdc3be87852cee23cc478959f27124a7c174830f2d9a2cac07288f111e64a7c2fd870517ce0dd45ef82810a4e535cb638bd48f0b039c3be806d04b603a408787851116116c42c488b92f625e4b6c48598efa1e14074938906d21bdcacf81bb0bf217f438285eb265e081c06381950132554c3ffd70928c613da3c2c0e70bf217f4036825b01d257843c28377284a116ca1388208f0b03a422d810f01d24e241ba81bb2bc217e4a1388470efa1bdcacf86ff040e021c06380f5031e1e143ff833b09ee45140e58096908f008400f9327253d1df6073953b01f217e4af0877c8f0b17e42fd85fd0dfe1c140c7819501325bb419d40e781d20224074845b01ce17e4af0884701d2039c3c282b910a717f437f86f70bd64cbc29e84a3096e105436d80812ab20dbc0a180fe908f17ac630483ba00e087ca13907a904355c47f082211f251e1615c85f900da096caf0953901f21df627c94272c9d039e036825b01d2039c15c958f01d21e14087806d04b2096c07382b901121df2401c08901d11ffe93086548efb1bfc59088bf11824a7c5b281af118222fc1b08303024e145428c845b0efa2d8a3c2c2b901ce01b412d80e92b1e17e4af094270c920322073c10f2bc201b412d80ad06be068c07486ff08b6039c3c28caf12e225cc3e3929f01ca053c65185310ef91e16074845b021e5784036825b06be1bfc38f83032d9625fc4be8ba9253e0394b4e85150a3632a43bed22b279a1ffa123c5310a15039e05681a300da096c0878247195e25c44b98c970e2a14a4323929f01ce4a8c65183032dfe52fc6238c9f08ea5a32123c25b048e32743a7c3032d69091e38f81a301ce4a6429295b680db03a412395e12e2a23843be82472e2a57843a78c3b0346246448b8c3901d21bfc29e806d1866302c40d871f060e0d641c795a12b4a1eac21e851b0fba30bc9e6878501fe1ffe0c1818f027a1974063478588be11aca358c288efb5c54af08247187201b4b8c830718151d3eb8a95e1048e30e40368c3318160c1cad44247abc21d3c123877d249e2cf4074938906d22ffc09580e5021e247448d929f0bfa306419e96cd186a2f1c611477d8e9e03a412395e1187a1df40448b3c8efb4e2419e86f72b3e30d417496ca8e9f0ae4123c0e92bc2091c60685fd18320bec61a8089167a0d64af14247848e17f407495e1021e1d3c3be91d9060e1e1404496cd116a22dc94f47858bd6116c0448b3309f2578c21f822f23251d3e12385fb0bfa578408787050e9e30244898c15122a1c84183929f2d9a13e460f93471076309cb438c2c8e9f068c2f586ff0dee1c7c3a7830706b20e3cad287ab0a2a208c36a86450cf91d3e08788ff12024a7cb668c030e3e0c0cb874247abc2091c61e8c0d06b617f460c96d51869091e07482472bc21df43a78089167d1df607495e117d51d3e12380e92bc24764183835b0bfa0224ad18b328cd31a1c1a793ea848f578412381a3181230dc1838359172a1eac3d387890cd2307c3cc810f1226245494f81a301ca19240a782bd185a087c59b935d17f519a6183961e848f17f4af082471836303c18383592b45091e38f81a3021e0d9429392b90fe21fec91a87b12a262e5460388ff12024a7c1238b3725ca2fe2123c1a30e3e149c95c87fb0f622e543f8923506ca19a460140e9abc2043c123862b0efa097412f89e9109621344f3929f01d2279492789d306be17ac3c289db02565884b6689e081d31df4123825d04be279c087884b109a4a7c12c89d513d2578431589eb0e9e274c07489e48e9f27ac38a85fd13be153c1bf86f70be246fc9b889db067a1d3c343820d13b2199c40140e9848e1df412e89e904be279c087884b109a4a7c12c89d52bc218ac3c589db01d2584cb5a478b8a4e4d7c3d0875725c91df6af08247158e2b0c08788891116275c1388ac5253e09a4550862b0efa493c546835f0bd61e1455b812b2c425b3455e47858dfe1bdc1b486d726de18dc0c192748efb17f455d871f0a9e2224445929f0dee17c4564877d151a06e48df93712a9a2adc19e874f05d21a1c55a93df0cce2afc9088cc715811df60d985fd1576111c049888911164a7c37f85f106ca4d84b0d87ef0fe21f1491a841f248251b41ed8ac10252144c23880ed157918aeb35825d04da2ae2123c10f048e578431582b90efa097443d97152c2a21f494f8a890bfa29945d086f70be254dc54087190f0a28040dc91bf26e25534524833d0e9e0ba4343820d14764f7c082827b14ea09f466387a114f604bca594785848e578431582b90efa097454497152c2a097454085fd283a097454095372cc91df6af09715048e18ac15c9615145a57842fe93db187a306461a844720e118ae2cd862b04ba096c52a810f04ba096c4318d3110ca4a7c52d81af0efa27d41b08785149e0c0cb3847858dfe043c4318d3110ca4a7c1b095e914a61a1428c864927c51df60d7871504b609741b2852725721fbc3f88799246a4d7ca898a3f14a6) (ReplayFast.packedGroup 6 0x4dd43e5877a984316bc2d8868a9837080c2dd4c19aa9a061c8f64c138e4606a497e45a78762169a5afcb5f18d60d446484c11836a34f2607c25f25b9302e22d931e907b145c41e4b9b8bb22e6a4bcc71d12f1300e17b959497ff19ccb3f453b8d1e14ea5fdc6732c4d07962d681e497f31a5ca1f4bf786d650621f6d3d507d92fc6021959a96c72d8c7974bab8c3a2eaa5f6c4f109ed169e2d3858097d7167c2ca85b6979b26a44d984611339182e2cf860a96c3325c5b0851b19292d065e68b4125252f865f08f2709263c5a5f0c497092a43225aec72325b2185a599cb3316b92d0e98192e316852f6e7ce8f8d091a3e525ebc1fd1d352f56272851297a7411c11390e497a31ed43e083e0979b4a4c248849921812e5e12d8b9697973aec5e3ce89044e3a925cccb99217e2f1c7594b9997322f1c1e98eb497332e6475b4bc787ae0f6485e4bbf9d7240940f88fae976b433486183d51d712e765ce90d6975f43641139044975b06a467e4bab8b3e49225d4cd8109ed2e8e42c80ad018e550c3514b5b9d863f4c0f8902c86870d0c5ad4b27834e2c9a566c2f51599092e12582b8973b3ae41ec90c293ff3bc408e8fd28c83072c4ff40df8c82037a5cdc5870b112d765ae8b6497330f548654b95a13a427c1ea8eae97274f648634b818686255a54cca9917012e4682682271f692e1e82082271f492e0e7d3822720852a668d2904b044a3eca429ca9910a52e0681f90b9044e3e8a5b1c72324a52d761a68c6e96b704ac69c4b5985ee310a5aac4f911e359cc27b485391e2214a0ecc72103b20e4a5a8c1ad060e2d2e332892a95ab0bd41838ad495cb5474572830715a52d26096851b2a452d1eae8844b2c8d2d16392839296871c9430b4b41a3463c7a59fd33924492cf60da8b398e4e4cf2599c35906822d62593c7250c264b8c9814b218102591258fcff52d9e49d254cc8f1035a069c54c4b1d89f211bc27b4aef976a1ada572d51d18c92b06666943919fd2afe38f929b28a51e8e1bd866705e209ec37887970f462aeeab18179063d2ae629e9416956b191c29193e2954f13c44b541d998f219f2002c3030cca041c002403b8076076254fc715238d29ee37f86f714f52a4e1a4834b16d10986439897104c2244a548c2b11ed12a3e1788c4c950f06d42af49ff93fe008a53dc4090db5126e326849a94f33bfc18e4a7581a65aa2533c1630379037e06f848094cb299452c830313b9299617d82fd13d1296e33382f51255294601780629497292ca58830705ee28c2525ca5913d20bcc51d4a4983661c7c2268df894870f1c0274a3583460394ad748038c3a200a519c43f14cd28b6aa58a54944f1954b734a259d2a0f5c7fe4a2381aa1312471ced111c6448250ec443130d284e58982fd15d1284637f870527e1283e54882f5151d2836225844115e5282629393a093ff1c3438580d72c7904fe09f95d293ef072c06d865c93eb1c841c749f3a2160a6480549ef9fc243e4150914093d7196436a49df9dea0a8c7e149db8c6e0a2a4ecc09d086925e638f8721195524ae3908dfc9213026402748f1836a23c2483ccab290a318a478c1a9035e2a42476d16d1daa0f548c048eb95964172472cecd1da245841ea917891c704747b348e18b265a5a45cc5952d2d22c600a8011000e07848e5804e9087192c3248b048227044c4214681acc61a02445d1ad12f60c0c4494355867e0d541ab8b5c90b30614b64485395d2068c5b2483b81a6469a401c5912d2d1ffe38686ff0e161bdcab296970aca182a3ecc12d025632023e4c1a706aa58a49c9814a8f0b192428e8f7480e701cc038819e8efb285421f8a0c8d47011c1e645fb9d563a5a15cc5cf04310a060fa8f8304463de211fc07b033d04c610f906e81d310fc51140c9845a41aa036d6f72d6e578406485f901d2116c03685eb177e02244298c6080db03a404480c900da5784b3c810f026217e42fd85fd0be208fc1748acb2dde0a0417e8ab885031c7c12d8ae115222b940d487c8847f08fc12d8abb06a6568a11fcaef2d6a2a42098cac704b62bb2064c0e9271203241b486f70376567c2fe845b040e031c0ca80992aa617ac2fc870502621ffc997413189f25c22064d5e101d217f403680c915ee2c4c21f85f90e1a1bfc385870508b6509c14040c981d20224074938906ea0324087833d00da04c445688af162a2a7c94f8b372a262c3a098c10f2bc201b437b80e92d264e2419e80c92b3e0dd409885f908b6509c17485fd0e1a1bfc3858705047e0a069008b22847f5ad421f8a9282631c542fe85f115e62b0c45188a115a6153c1bf929f0cce2cdc54b8b090d0a4ac493440c981d2116caf084f90bf217f4036942701924d5c3248af9087e20ea073c0ed153102b60c1939e80db039c03682592e2a578411f8803015a039c036825b2e2a57841408131196255fc5b38cab034603941af871f0d465a7462485150a3632949178ca1020e52fc09086450e8a5a843ec836f28d6117ca3c428181ce01b412d97152bc204c4658957f16ce3264b8b8caa826302b4073971501d21bdc0dd959f07425a4c09882e9067a0da45c78c692e163212056c0e700da0964b8a95e1015a08fe40d82b917c502b6073806d04b65c5407495e1015a55fc0448cb319622d9cb5a8caa815b039c036837f2e2a03a437f86f70be2)) (q (ReplayFast.packedGroup 6 0x13b26c5c43d1a16362c0ca8d469b1710f40a08d291a1613b437e8d431a8f0f948f14d43831e10bc2894d2989d613a40ca870508711f3e2a585490a9e1fac661464b87ce16020a0c54b0a921f3c0a080cb0c9633d268cc433086a1c14676c19509e11f3e3e78d19015615342a48ced1a8e0ed46c58d2919de270c6a14d8b8a9a152421e91e30866063c26c930d19dd351e67687cf1a3202ac2a4843d1b06348c1d88d4723c634940c789c30d1e144a6c1c43d1af215342a4853719dd33b60a0864d019529ce21989d90bfa29cc2278cec9aff10cc21a86ff276935e6285850d0dfe4f0a6aec5a309e11f3e2a785490196050469487ce9a5b050c9984d299a3214dc34796390a15050668c854f0a9a15246968d0b028232fc65c8ccb08d614cc6cf41418a9a15240a08d289aa714dc2854141887a02ac68c81411a15351e27c8d190dfe091a696c0cb0a961524696864919e934b6065854f0a9234b43248cc89a5b10f40558d191a5a05062a4814123c610cc0c783b109b234942868a118a6226620a0cd191a5a1bfc0a0846b048d05062fe86ff0e0a02ac68c8d2d0a9226644cd8cdd2a66113c23a8a6b1422144c321809d078e060c0a080870c81350e23a95329a5b15342a48d2999a215342a4843d1a32153c65f80ab08e2478c21980a5292511c62a68549134a153c65f854b19d2269c37f953308e2091a692c43323c613641e2818f0d26144a691ca1108651a4e34986970b01346e2fe91e29a33153c2a685491a160f9465f8d191a160f942a785491991346605583b31a160fac2a4854f07ca261c3db83ff0196151c3248ccb1a32192c65c4d198d1e11ac07f818d032213c42d185b3265e1ca43884d0b8a9e152c2a48cc30156032c21e8d0b0a92152c67a8d190c9233da68cc5490a96153c9a98cc29a1f1ca48f94d0b99e65a5c2d9844f0b4629dc683c09d087129d6b4b85b30b4610e23f5c5fd2d2d1f3e3268cca8f6f1684335858089cb1ca4313449f806e47521f1c54f0a9601bc2e283e2815716540554453879255ec68f84d91a350fa60b38a74815702ac06543ad82d24eda055c0ab1af20eb40558d79056638340b396a901a60a846f443ad856e350a160c7eb0a5502ae2b585690ace160c2b1854707b20f4c69280ab1a3e38dc6838d912b3a010c01684531cba139416083b9240612142498d53250639a401880d50a12008c050819f02c24b0a160c0430ad615a43da87c10582392415b8d53006203541f480228157159c2b1854b0a9202ac6878d19005a114c68d927709b2342c1e784992406004c3dd92710fd2127c1d68d2288a7152c2a687b68157152c2a680ab1afe00b42298e330f6f12343168d290ff1114e15b8d47094a525a1d6c6a90a5502ae2b1959d295213641d68d8b1ade00b42b194a909b2010c3fc87b70f9e00bc031854f0a9202ac229860f1ba50eb6021856b0ad2160c2a585470a9a123431683ad0e6a00043dd83b9240600940168d2d0522360c03b842f00c6008c06080ce9a4b16442c185630a96153471e8d9b1a4a39b4a54802d09b23984246862d077234a696783ac9a1301c41efc07723c50b062a7854b0b820f7a065c2c11aba3424717802b07b20f4c6948e731c82168ca5484d91cca123c06587350f760ee42c78da09a130b046ae8e730b2a00dc2088e790a9e152c8ea83fb090a12847278e650b820f7c8ed80cb8a961534065846485833e1c1608f9d1a510b066ef80311a12151c21e83d31ce6390493783b1008656742d195f1295208141038063013a2fec6d791e51c160304b1d9223019e067c6e3865d13ee08f447c82c11bfd3e761ec8f879c5e527c7394f838e560e721f0c5c107c13de60da91629ed35a2ca5a91e29ecf197c38282cd03a6095a755c26d1d553cd622c809b2b8a47b2796d1a903d13b9e77382b705423cb2786c66f09dd0cae19594089dcf3b9c1518fba9dab17fc8f68ed504a53c2e2b685650b713c2631d82889e0f3c1c4d0864b13a13c1e3268649133d3c16af291ec8c7b0f0c66246398c7a18e43884eff8cd61c4431e84f09dab027c10d4ed1a2ca168c351804d23d93b3631986310e213b0e10192a09d6f06941b281509d6b1a4cb564eb38d220cea358c6850a3a1ac2755c1b11d4b0d6c8de4e09836209b41a091bc9c0f3824703819e9d3716442d94e03820e3cd26fec1ab281534f63918d3c9bf31c742288d3d0fe61fd441188150cee1bb430c4d3d83664cd2680c36d271133ee8008f8689cb139402583ce99e32394666c037293532ceab285b28d1b15942ba868c995f31ac2dd49eb87aa4322346c68d13d5327ea418023256e010412b4c9183622d0a409c81318fd321614f8f489907133ca8b84c6990306c48de4c7f8e3a186263ec51d08c2466a63cc5930b6615bca4c4c6f87660ebc2bb85690bde105223dc63508f531ae1048c698b4a16ca633c56f0b65318e2d185b2950b09b45424c5b86a646e262cd609196131462b996e8989b15bc3514be197c2431487584991e4531062b1856d0bdd30fe032803d008610e261ec44904e930ee1e483cf008e478a61bc1a506ca40e261ac3570e36475ca234c318a821b72616c53d0db930ae38e844b25d12cfe0da8b3e98531bfc3798626984f096c1a0820d0e4a17d4613824502ea05eca174c278eee1dd43cd87a7064205c49814c25a6aa) (q (ReplayFast.packedGroup 6 0x493c58286490cae0c2c55481cd1f6a09a43e7c08913c11bbe1358fb48dcf0d2c234423f842a01e411f464b83de07c4757463397ae408a318c6ff0e161bdcab2922c8c0b09942fa87231a7a11449294601834a4d0a2dac5730ad616ca2d3cee722020a7c7ae45998ada15942da45138ada143e2b285b28a1306b40d889e489c71ebc3fb9472894f129c6cb44bd8aa6155406544ab840a5402253c4a71b86087c6ec44a78e1606742a98555094e50ac12b841108164a1c7158e5707a638ea253ce77045a376223ac71b05fa205c3d592c70f51119e316846688d30bc413d86670d0e11a440f95e688d31e343cc8aba88a7149c0d493e287db147441243eb806a4e6a1dfc1850745065e3f187da82ef0e1c3038710823f06a497b40cb8b460f22055c17708ea15342a4854f019632fc055843d023e065c26c83bf09662bcc2a7854b0a92330ca3c95c51312261cace85a30d2616cc287850b015a3b445308c15296a015c6898d11047a34521dfc11f09f2065a08fc0cb02ee11d408f91d502ff001c8b2411f8a92032c2a784751312261c2a68cbf0a96330c05584b7097a11ac1de83eb07da19bc0c6811e82ef11d42a78549019626244c3854d197e152c66180ab02ee065c28983bf1b7212f4229944e82ef1524065854f0a9a32fc05586450dde05dc0bf86e715e6332427c84b728b216642848c4e832f032c6c1959d14e5032e23a843d019611a40cb80ab269e1b1c298865a88e306ec1cd442d8b2616ca1f7c3ef060e0bd456843ef95ce0bdc62241978a92065c2a580cb0dde1b9c1f18cf50e521cb467b8ca31a7e2c221f1c56718cd065e055863501961bdc379843d07ca10cc6a191e2819b33b421c40cb815610f406684ab0196159c3198635032e34641f18d430fd6478a1f1c0ab0ace1bbc2a585470dce152466a87cf0b4d065e05580cb0c6a0f8c25580cd0dde152c2a386e70a9210f41f28cd50966169c2168d2881970f8c25580cd0156152421e819707de032c259899908ea54cc1f28d24819711d421e84ab032e0fbc1f180cd0a8e152450880ca87df0ed41d983b11a45032ea9980cb08e21a4c2c083ef23c6066c2718710832f0f8c25580cd0156152c2a38549087a26bc66a89ad094e12cc69483c508ea54cc2c081970dfa1c2465985e323e1065e2768195032e478c2e887108b4f193c7668cf719ea2c241c08d3f19450f8e1f184698a96152405586450dde05dc0bf86e719ea2c2418194bd2c62039402b8b85011229da1f1c4ab019a02ac2a4843d07ca35e46bf83b50c6a11ac1e2899907c64f1434b869308d2165c20a43e3815618041f144ab8b4e03342a4854d19a226944d3854b19d202ac21e86311d6a0f946bc84ab082a165ca9993c30c0918c62a585490a9a33a41f2854b0a921534674843d0b4635fa302c6930b020fbc28845a78a9a15240668cd10a9614c467444318c6618d4aae40cd890a02ac32b854b0a9215340668ce9015610f429b854b0a921534674868f090a0f9497786351af1033621880cd090a02ac2c9819b0a8e02ac2a58549013a29dc2278cf30bfa3b3497a86528b330f641eb8e1e89c71bf42718d42886310c4066818f261a066c2a380ab1d9a121413044318e0a03340ca843109e258e4277450985ee58c2234c59923aa00342c043e38b26169a130c5930ca5050630283c5087103366b780ab0a96153421e814104c2180430485090c5218dc31a8d29085a392472e8df5019a11a43e987c307c6509c6df45098e0a598c05585090b2654ca130c1410156151c21e91e3087209841e285090b260ecc32545098a9615244d64141887a05046a342619d9a18d4318819709d9050623a80ab087a098431a87052cc6180430281410b0111d62c980aa84c31c1469484ed085a36420a0c6ff087a05040c683e517aa10d20a0c00d0c1217f4300870d0dfe1c1424280ab0a9210f427784ed085a47549a689bb1226233c22788730282550c2848143082a25542f7834d04be1b3c6e841418afa12140558183261a196a065c56f0ae60f1423840ab9a160504055854f0a9a15241308cbf130e26240658a7308ea144c1df853108d6114e33783eb8d26114c2c083eb0a15144e71b83d71a3d11d60a085490a9e09840658a730a9a32fc68580ab289e127a229c4750a25032e2a4854f04c2153465f81410b46114c06585138cd659ea065c5490a9e09844c489870a9a32fc68581410156032c1e686930b02001c2298513048f0fac12345138a92153c65c91d51cba12347134453879a001c68581410156117c23591d508a60f647134471aa6610cc21c83ef032a3c342c042618a26342c238847508d60ed40a080ab087a098453991d507ca0034a99843294e7389c1e98e3684c3342c1f284710a26342c23580ab093e10f421b8471078e0f142898d0b08ee0ed40a080ab0a92389c1ec8d1f0fd6478c0c3809d014216cc2dc82072a9a3754130802f004511c6685814107ca29cc23885a32952360a238cd0b07ca29cc055843d0b4611c2539c54d0a9210f45394471879e001c02391d508e2478a289cd0b07ca144a6c1ce2707b2347a289c54d0a92362c68580ab019610f46c18d9b0a26063c8f184710c9a33426cdc43d1a1615342a48d8b134a269c05586ff26261a4a6c8c18d032a54c42894d8b9a16050421e8d291b161c1437f842d28f6) (ReplayFast.packedGroup 6 0x19e459b85af0ce919e623588f48c3318ec1474175962617fc58b860915ee1bfc2f8844500da19e458d81750cfe1454293943d153a4c4404483db13d2024c20f87cd0e824e420bac679163601b42ff8b170c122bdc22287230dfe17c419e861915da54bc2ee881910221fdc3e5880d26c250ec54e8b0d06ce2b7ca3f851526220f6c20f8175269519fe33c8b1b00da17fc58b860915ee111437b85f10cfe1a362ee8b5c8cff06a40da8a9d257a2bb233cc06d0bfe2c5c3048af7088a17c433f868d0cf217645ae81b3036a27a49268aec8cf319e454e867f28351a3633f8679153a1bfc37b88ab1152145436d86d90b2e51f49318b030862145c586467f8cf22a74036833d06da1864576467980da17fc58b860915ee111439186ff0dee17c445588a9035219e428a8525160651f436a85d9269519e60d4806d0bfe2c5c3048af7088a1c8c2f88b5d063a1fc43fd92350f624c14576867906d24b9456f46798bb21bfc37b86db0a6e14f45868b03025a03b40a646199626182457b85ff162e1114a9e936a88e72b2c7bc413d827a11cc28640bb819e03ea05ac0b502ea02ea300c093187909ce18982e4846f0734744415182a22c0a0d2c35f25f105460a889e10cf22c041388aff046e0694554827300b24742139c679160208dc0d28aa902a227843598a9515fe4ccc582872b04e2186428a851b15fa09cc34785d90daa19146fc423782a2278433c8b010d662a5457f9333160a186455e8601248e2b6428a851b06d24ef457e41a5834a17640a889e10cf22c043598a9515fe4ccc582872b04e21f94567835f25f2145428d868d15fa1a3c36d93cd06d22b6410d93fb04f640ec1138f9e834b05444f0867916021acc54a8aff0e3a09c430c81a5247a4c645788abd014e18243f2825725a62b3c0e9820b0cce0d7c17882370eda1dc43c8873f059a05f405b46798c3205444f086b3152a069433c845515fe2bc438f95fd01261fcc3fa907510461cf402c863115522af43f28acf0cce0bc433f46798c3205444f086b3152a069433c8af101261bbc31880b3157a014427c8ed119e11bbe30c86b3152a05444f081a50e7a1fd4afe8afe8cf31cb430c815113c21acc54a81a515fe1c7cafe87f50e7a18c455e930b23e22bf42ec85eb28c230dc582463184ba024405b461982a227842268afe8c271cb41ce42018d2249520a8c151041606ec35983810c26026c979959304aa03e437b806d07460804554830f039a0b4476f8f9f0c6209161518fb48403184c0dd81510416026c12a86f7074209141b48ad907462c0c9798b0100da17c4ac981d30fca08045679233290210f43c9881518fd091630981510416026c12a806d25e62c045818b050cae210c3ed85dd0489184e309924d0d662a541af8abd0c264e24580825f1606195c42190ba8c27054455e820d15b22c0c1b48b050cae19243ed87cf160a2c042ee825f048b43b420990ea83ab1cb4acf415183aa2c0c32b81d5160a19241228abd037605441d1872d1602177412f90ed285641320a8c245157a05441858aa904b24fa2122c1d5160a05443f28b030cae192455481cd160a1f6c3778b011816406a0eac1510e565a4c55481d5249a07341b4824500da180ca958f84848b5a4c0dd83a31552073435980f901360e0412b825505b20b44ab0952b065615942ba87110cb208d6697951b1b4507560a8872b2d262aa40ea81cd157a096411a8b0127120da4b458f84846b054439596931552075458185f1157a096457f844b0d662a540d4871d25d108ce3fb8f2e83ab0544395969315522af412c86b3152a075458085f504661544a508afd15fe146c609423396060544395969315520754580871d157a17d412c81bb0d662a541c0824524e60d7c0e682350bb208cc34887110dae19b416a86590aca2c7a119c1510e565a4c5548abd04b21acc54a835f046509160a8872b2d262aa455e82590d662a5419e836904672b6407c812b039a08cc55481cd06022b6438e8abd0bea09643b687690ed6208c3ba8799102209149aa8321063618640478af10dd209e421e86791ed233ea11ac2350ee6184a0eac1510e565a4c5548abd04b24e241b481cd1f0a3c2c10b415183761acc54a8381112e22645678151160a1cac3af8b012712567c07c833d06d20ba456c812b04f60c6c3ce879f0f221de49e78afb0aa61f4c16582c902fa04040e992af157a08fc0ea8aa9160630843f187110cde19ac95d828904f640ec82b822d19f61b823f1c5f100da09123e9cacf0cce2c0a3afc1bb02a22c143958b0307460ba456787d315b209ec3598a9502560d3418d879d10461c743af47d382a22c143aac72b03760da41d041518fb61f3c5808717159e1acc54a83650bba1f4c12f8abd01362c0c036866705e2192412b81d30eaa1ae441a8791059a05cc0bc81508fb71acc3ed8a948fa71f4c56747db8a4e2bfa3e9c6b3152a0d9434f8b030fa603e432b86490dce42ec793904d15b20a7c19190988fa72c0c34f86490cae3ed23e7c72d2b3e0ba43598a9516065ad457f46b38d662c0a139c1b304e51ace9278b050cae19241b086b3159e1b9c56c836726e22c0485d82710f9d1ace3e9924f160a0d8432486570e2a06e41cd83a306ce1cb456c8b010d0e17743598837102a1f6c55487e5157a17d412f86128fb70c0413590ac8fa7)))) (q (q (ReplayFast.packedGroup 6 0x6140b74b5d8af615a41d783b50ca613e48cb916d091a467a3adcb5d0eb615ec2b489c50ca6270432384f9233d2d762f587290db61a4400e85770eb6086c27c91472026089411890868eb72bcc1d783b107660ed45ae89af0a9614744e287290bd610549be86db011210f422a869110ea26244ab809306f604bc9278973036209b41a080b70eb64cac39b81010dca1f1427884210786269a5aecaf30a46145c4dc87290bd61b6c044869110e2254c583924f12dd2cde1068afa960f1c9ca3992291c112c0e2fe843295e704e49ea44e390ca0974480415582aa04e44cb8137129a063c4cd8af312d22b8c39384e316062604223826d06824caa581c3b1076610ec3048c1112152bce9b88af295fb11542194afba7224d049aa4af382aa063c044886b09c6266c09b894d06f604e44cb8129133a11440d9854b04e21d6c578815089c70ec41d980910126138a578c3b1076a04140838ad095c7022443546df814e1b7a56fd1b725792b464978d811329138e4c086df121505560aa89a106c2266c2bd856902aa196c4d093d5132e14648a785190042003c1d983b51fce0adc07d8ad082ab15ec2b483b10766267c32c86dd09c61a4436c86f70e521cac4ce840b12d2266c1a9826f011210cc17e81b508c621ac0aa898089c715ec010828d09c527d61598fc089c715a42bd8659133e0084007889901f60c0c0b781a1037206dc54a896910d6266c27189f495b350b49104ad19e963d4c27d8f4e959f1cb49b787d307452af622a95c495770d1455a4aa99eaa3fa415b9150952b2a541598674952b2a5477b829d1dc12a5614d82b51f892a4e29e84cc950b115cae244818c721202539c62714c3168c9554a5985fa5682508c1a90a364a9a4ccc0432a3d172629381a9262d169e77385a68b8f171c2e4871091eb041417b9454912f01cc5dc47738ee60e82421c06d0ed920de7b98ef105423cca412c2ad054a452a40cc249270a528a40bd2630b02172c12a481194b2099c50c480facb203b454d47e38b8e172c97f47db8aca52ea3e9c32b072e1c423e7cff3201a123c77847cd9f9e08b489147cb98b25824542479d8ce60c3a3c9c53d099d01e62e580788ee7061c12b477182a22b8a03cd4a3042e01e412b476f820e4834701476d8136095a3b5c09d0bfa11648f147698bd6189a3afc5cb2a551d0e0d995fc8e8319ccb3446efa1320a7c79346b78d6e0a7cb818f268d6f426411691108b4f169c7fc46b3869609ec9f69469279d108e21195c480cf010410280668cff0a8415982b71e5519d633a829f056243fa33acf5705323cda239c1db04ad0d5608294c318050c6e2909038859b17f41e38438858f08540508f68847315943a1417582ea39ac6c7935b047105d66c782c71c2e0e0c1c0948d02ea39c2163c2cd058e354414d8dcd1be50b3e1aa8a9316a50b361638d51056a39c2163cd8f07060e149f382991be508e61138dbc82eb0e0c1c282b7054235449f38df282ab024c224930082a7055458b815304e227a20a9c2cd02aa2c5c0a98175249a08e20bac17501360954105825703a6055458b8153070e0cf41358ab103b62b5c167924f2b3e0da41638a9d05d22b7c095827b063655843ce832b0f221c44a378553160d0b3e0aa8239162d0b360aa8b1702a61cac11c42c7867a05d404d82550416095c0a9924f2b3e0da454e8adf02560b1a164c55326ed05560aa8aed04da27a40a98729059105560a9872902aa0b262f5944a858f0ba40e9865f05b22b5c13d831b28d20b220aac1530e5217ac90389e904d22ac40ba81530e52493c58987e5115222ac54e835f058e0da42f585b10b5e2b7c610838708aa2bdc0aa8b030a7a1b54327858107ee175c105880f161a1544285933f0e210b1e7c1936f030e09f61018256841f15bc2b385b882a7054c576820f04da27a2107c2cf04fa083c58b427d82a608e61378aec841f2c6c0a98aed06ba2c4c04d8719047209f4107945f161909f6576835d02ea026c12b81db0a4e11ca11cc15315da099c558420f887e470457b415396362c4c38c8175070e22ac454827d13d2026c0dd825704aa0b340a986830d0e1a1456f8b0d041e15440a1819f04722a740d491c6847301240dd809b070e0d9c1cd833705ae035c9c3811882a706ec58d8b130cea0b3c1b0817501360954105825703a61c641c388ab1152149c9b086b7087a20d441c8837018e1e443ab876f2ac200bc020946d2482054c11c802302f22c3414f82ab058e4f248e58ad6859b09f44f482cd059f022454e42cd8fe220343f787990fe61e440ba827d13d2026c12a820b16362c4c38c852726ba0d8c56f867528021adc5868143059a0b3a33ac5d90bba513458b42cf82ea026c12b81d303760e1c3748685161a15440cf8101059e2b5c9e082d71562567c135872d162d0b3658d817504fa27a404d83631626149c3f8923504ae06ec38c83870cea1ba43428b0d0aa2067c0a981010fe220343f9879103a60a5415182cd28b62b5c58b82d703a919d61b1880d246a1ad4151815284fb2c4c0d98b1b0e3205d41388269162e2ac43f28ad7089a19d454e937103720d9c19e954d15be0ba413d86870abe1fcc3f787910f320c7c13e817904160b1c0e982528ceb113458d814726c248dc58d8a9d06ca149c3f2872d02ea49049728153161a2b7c90d80ed1606) (ReplayFast.packedGroup 6 0x494480886501220dfc1d783b107660ed4664841512de25cc21e84550a9606cc28b896709c623042ac812d19fa1fbc19e87c50e664df4210810107862a9a443c24f12fe17ac3948865075e0ecc29e8cc9082a25bc4b9843d08aa06cc4b384e3118204b428d8cfd067a1b6c34883491289138e432824f12fe0494480801d0aee0864271938115f608344a2431d88aa224a127c887063a25cc12788c10a2a146461e488792e62354443886491ab10f4228844712ee224c4b3431d92e61c640928901110e219404881b3063a1fd439e84e3016d224e1d883b31605221e127875381122302127c24f12e509f66c08929020a224a127c23712f61c54627812512020dfc1d983b50a9206a429392b90fde1fdc400948717ad08de092890107620ecc2f885f50bee25dc57e8966824f115c4ec4125824a093c5ea896712e610fc0928127046e093c46083b5076609f4696896f025a25fc4b9871906c606a429092a701ca224a13ec125024e08dc127894512fe23045ea8967003a15dc4b98753088a25dc10d92f2849f2354443809b049e09f246ac1bb2a9a455a459c9cd137a2724453874f11a9221e04d824f04ae06ec00791b5018e116c8ab424f8bfe15a4b4b4237824e049411b8c11249a0da400e857704364bfc04d93450e56567c0dd8021028a56e211bc127118225cc11b8bd512ce06a42ec843f0bd625dc2f9958c846f049c460897303520ebc1d9823712d214f4664841512de10f428d812d049d08de4b98127118214942428125075e0ecc11b8415024e230429b896f025a14940d48bd512ce10fc127c35f19f908de1d783b10186102427c88ec829f48d492b412781120496609814f153e0494093824f046d196e1b38ade849f150c2b4824f0af615dc2f785390a7e22cc32d82710a2a0ebc1da8887134205a45a048b3939a26f44d9899d06c206cc3428ab51391221e13885dd06c2444ca03899a8aff19fc33a4237849e049c46a88d10e4623449d38884824f0afc1278bd5024e2314468844719d9049e3968577037246fcaa68ed5040615fa092ca9f1826053c0928127110a05b411b476f85b2079a11bc57b0ad2223c3f288af110e22ac32a83610c9207347f54127adf204960938125249e2362092c127049e06ac28a83b1076a08dc6c087e5249e23244598303020e015409287490fe6156c4684237a49e22ea093c24f0af615a411b86550ede192409387e511760d840b69371217609c449d4127a5020c0c0d5851511e601541b0812711dd23ce324857b00423a641b081cd1d9622cc0b5836717c11dbe18181ab17aa0ec41d983b5132625040498d810fca26ac94088f7020e01540e68269024a1dbc748874b08324bb211bc2370fca24f211bc24f25024a444798269046d2f861468da88ebb04141be875d28052a7e0a38c3690f30ec41da8105020e215649b8d81134d093e43a824f186d21462ee947e861321746c0886e849f2f54434854f0a2a0ecc1da824f10ba0df443e871f0cce0c2443c85f3088a1e443f787fd0d06365443886850a8622023c8c71f0aad0c26396924f237e4af45f08880849f21f41d883b51b0221bc332871f0fca21545ea88690602093c43c844529b6155a127c7e510aa0c04927937111020cf442681af024d053e609857b0ad2093c43a887d029e1f9442a830915e6493c43888810caa146432481cd20350c2643e814f109a1f9442a830907620ed46c0886f020e21d438f8021075e003c42892c910d603d427b84c6829f21740a7887d0cce455c43a871f17aa21a42a7857b00420ec41d9924f19922144438851b0f220cf4ad8836910c209ec9089103083a44223c8c8750e3e4dbc0c3884d23da074ca339524829f217443e915710ea22040a7937126de21440d08187109a2a7c8f687f303a61e44a2e414f910221f48ab88750e5a15ec010856907660ed419e8be11a5a46fc4388c6710a20a2c32a81a90c92053c80d829f221d2f8619e885d08d22182127cc13186e493c127469d8d3a270439189c88d3b1c7438f89bc849f1a7412791570aee2f8234ec24f15e60e1c2bd8017003a15dc2b88cfb0bfe1cb48df821b0d3a3b5412a81e705b24b0267dcbd508ba31ba127c24f03720e6c2bd8569075e0ed432a8c448d6f06e41b69272849f1adc57981b90af6005c00e85770ae2493c67d85ff0e5a46fc1d1821b0d3a3b54ae6825503ce063c0ce824e99f715a42bb924f0bde2f541d783b319f51ade9278d111e0e15ec2b4924f0372194c3f28af30042342caa6839b06ce059c14786b69a1715ec2b4924f0ca61f9457980210aee003c14580fb0d6e2f863968d0a8d6f2f841d783b51a261adc7f84d1384e226725f0c3af07660ed45f090d521d6438427d89969a23493c0dc85690aee17bc396954d1a1746fc1018ed499f7117420a4cf58ad215c42dc4ced91b25a444424ce991763604464424f85b2093a664c3b3076a367a651c5f329c931fe39583692d7a49d2633cc670a42149c4d74c6791a214644664c5998b214a4293899a98b3231c29188d0989f0ec41da86670cca24a46c0896a982725cc4328bd512ce024c609962f12f531160b384cc987b2bcc4b74c37803a003c0464c1581da193483e4c1380ae224a608c3b3076a1a3c6a94c0b8a722bca5eac60917a92f5e4a286851a5a25ba5eac3b10766029c21d4bb9831a)) (q (ReplayFast.packedGroup 6 0x1a449bd454d835a1c8418183af076a0e3ca7c87ab0f5e038c41187f70cf6191426685150a824acc4684535875e0ecc2f5853d082910861d883b50cca2bea081c10313a222bc18184210af615a432a83af076a14d40808721035a0d4c1c794f90f5e038c3fb84cd0a2a4acc4e245358ad2040c4e888af060615ec32a8021075e0ed4331854d061625041458535099a145435c89c50e3e156c91f87f28dd33b7478182a11e1d14d600e85770712049410c8921001e008407a8535137205a4374820d12c61e0e1b389008dd30ecc1da86e90f1220a427d8782905341fc15090528f1341e415090508f07415415090888dd30ecc1da8f971f2a3e4425a86e88a9b198c00e85770712049410c8103124215a44e888af060615ec32a88f7061e09640e6854d1f091ba627d8f988a9b00742bb8389024a0864490800f115e008410689630a9a03d41b38c3c8a9b0ed41d98389024a248410689631a5a26e41d88d811356153447b81cd256a10841d784cd0d721ba4072853f11b91ba61bf83b3076a3bac76d8eef0a06090495646b9835e2712331c01d001e040c4e888af0606198c396954d2b3e06e40464663803a15dc1c48125043224842b489cd0bde097c330d03d1f42089c85545db986e112c4e6447586ae0bf423143a5863a272215ec3b3076a1ff4a43868512dd040e35c81010e36222c1b085690af6195408188ab288e1ebc3fb82bd11b214d44e089b50a324aca15ec021075e003c1da81472db603d4b25410382060714af388290f62118c45141c58af615a42bb857107620ed43328667113a360444741038c921c6c1d283af076a511c0d68d3f0f561e9c23a86e90cc2198c33387490f121e642ed8b9b186a145426680e32a820af415d817902060704113856106421e0c0e246b9988a0d8457782e917c21ae44e096cb11b11ae638a8aef05d20ebc2bd85690caa0ed40078021188a03d4266851506c2192445985d90d7220d441195e70dd2114c42a48b38ad2003c6228aef075e15ec32a83b5004203d4266801d0aee0e2409282190812313c1cb8c671166189c0368b9098cf422c8764c4f988a0074007856906c2023401080f50af61954554938911652f8662288ab110a5ad44514aef875e15ec2b48655076a003c0108c4501ea133428a857706c20ecc62783751a5a319c2f788b315de22ac324912d1eee0aac80e4aef8af615a432a8be115dd22ce2ee88b297c30c0cac24aef97c223644da89c903460394342812d0bba2bba633cc45003a003c396959f0119313e309857b0ad219540078021188a03d42bb8361116617bc2ee8aa8988b15a42bd8655189e0ebc1da816d1889313e2b483610af6195462786490a6a26d4044853f10fa27041c48125123a097428c90b6989f00742bb8389024a08648368feb043e42ea61ed4430de646fa61bc43d087e224c4c94c1390aa25cc4b594dc8a6b14d4579487993822154451887907620ed422d887509ee06ac02b8d812c620bdc49b485587620ed4332866710a92f8638b871513911da643e898f01221da25ebc54d0a96268a093c3b10766049a4b4c093012225a25e8c3b1076a24b46c0898286130ec41da8308970313dc460442187620ed4083810508412bf638f83b1076a19eca298afb8cce108247dc3b1076a23ec6c0890c95bf0ec41da86650cce33a2553c5f71aed114e22993e3035e221254fd24f020125fe28d81a90e324a8a4bdcb8111a125de468936512ad25ce1bc837f024a24524b7c9af1a5a255a4b5c5f30bea25a64c48bd512290d761ae94032726511a4b3c125121923ce4d4938910dd23b62fa898c8fcf420c5e98fae83a3064c38841cf805a163c3f340fb81f61d4a07ec57b0ad203f40e7829903a20a7c150896711e623b4010800f12d23dca479c0fd053e25ac1d783b3076a3d6c2638f631ed63dbc27d848711e525ae07e81cf0532074414f82a112ce0084007921292cf00841d7800f07660ed48989143229644ec7a880fb090a13048a387e79afa538a07ec27900420ebc00783b3076a3fcc801900d01fa3f941af8361053a551c3f390172026130407d40fd8042003c07e8967202e0a8c778896982d603d24b3c57b0ad223b6368865481fb03f41da900d0766400c1d78ff30af6404c47694e311e60004262925d202925163b2803a925304944854901826e0cca479c99719922bcc62c89a091df0acc1588f728f9f47fc28540fd80420ebc00783b5090a49fc3e780fd02d6404a476c3b3076a400c27d900c91830ec41d795c711ca23042b88de111ab08b481b48c1875e0ec45da4887aaa207b4b7048658bea17cc4c7876997aa24722e2c64921cd00ee2ce803a80df01bc2e28bd08ea70ebc1da84e3a2ce45c47b9848f233110864a08d81135508de395845b0ed104062b48571020208dc13ec45b0b65093e00e857704324e0211bc973076204041d989d912ce10fc0928901012a17dc2a4824f12fe0dfc1da8c11046e02244b788c10a3606a42ac87ef0f8a1ccc21083c304fa25aa11bc24f12fe30444b78101025a1d4a080c973049e25fc2718cc912de049408091ab12ee24044328091003a15dc0d988d5248e02dc28d873711821dd49288219041a08da271c10112ee219409289010a2a491c4b94237a7022512080c24f12fe003c00e81010a860232080c88712d2093c4bf85eb046e) (q (ReplayFast.packedGroup 6 0x266c0818855081208dc3ad833d116508de43a81b102060e2442a897b11650556081814f10aa17ac344854b0e520c541bd83af0766105428a854302aa1c844bb875126361ff20aac3b3075e17ac20a8543012a266c00e800f076a04040468237271203e403686d11681053e2f58095029e05540818095118e146c18a9637012a00742bb8535824a087420fc4f90fcd05562a1808902aa21ac1b68b070201053e2f58315012a00742bb8517029e150c10d84f92102404c113919c829f145c081883d0e3e0c74344854b06f60ec41da814f15be23144648d811176107c09288b7093b17dc3fe87ef087e155a20fc71f083d053e28b81030352053c442449ba532053e0a787f088f31184b2f441f85ea1a9c95943a58cca199c568433f8be617dc48c422984da4e42081c9c1020627241d2891d0452181443e4229874a247420f84790fea20543f78775067e26d408189c910ca1a744e08127131e126c30b93550452517c04488d889370e9448e810304be27221d2c47902061a744e48865083e1fd440a8125074a09bc30b43a58206272423c87fb0f6204942ee89d1074a4c1446c43a58a860e9220fc10313922704228841e88f3270404a899f067e26d428b81030d3a272469e8557083f21f42228127131d0e964e0810313920e9469e808910f90e961d287f5102a176408189c910ca1a744e085690aee17bc20f887d024e263c222861704de2a7a20fc45104e2185a1d2c9c1012a267c19f89b50a2e040c4e483af0766105421e80891d4621f43fa827103661cf405b93910ed10cfe19f8c0b11b10cfe4e08c1113a20ed41d98d2d12be040c4e4869d02c306a41a885dd1411040e4e08095133e0ecc1da81031a5a30444af89d10d0e1c640b0853911b206a41a8812b182905864e081031822274404a899f0a462d72081c9b502c227040818095133e145c5ae41618206270404a899f136a145c18e898f075e0ecc2f58415087a116c43e8093036615643fa873d0166015c4554103812a15ec2b481610a86196404a899f02060cfc3a9424f8832093a19fc09509f1058604a89b50af615a432989d10a8a02240b042bb8e320d6c959928f280105864e08095133e145c18e898f10fa54843f987d702c20aec04a899f01c6126a0b0c31d131e2704a9087f30fae1a1404a899f0a2e0cfc0b0816b138206cc04a899f074a12349f1936f06ae04021d2c0e3012a267c326849c867f02544cf82bb89f21d4a127c3af07623d842468f5882070254010800f01ed025604a89c1012a040c19f824f10fa0e944c784470dca0aec092891d01220dfc45581ab0cc626d42a583b1076a1e246c08057127a02cc08287370e7a1ccc3e287f5083e13fc2ac433f812a22ac127887d03560cfc2af96e31a7a10f423c898e867f025419f898f074b025415d8125123a093c43e860507490cfe3fa873d012a0aec092891d1156093c43e81ab088e18c215dc353012a27041278095067e263c43e82bb087a114423cc89313910cfe04a824f10fa270422382bb8712222cad0424f812a270419f824f123a049423c82bb2b4111e604a89c1049e24741a9812485770aec081424f867e025445581af049e04043938a8706a6096c945433f812a040c1d883b3087a27644c784450a6a2722127c1030e5602544558663136a093c46c851b19ea5a4c49e82bb2aed093e927810281fb03945a44095812a040c07e9157049e0cfc23c845b087a57743f9882307620ed46c0871f075e150408282f70242038c333867b0c8a2a4a2a0c05710b911e604a83b1076a03f46c09157049e0cfc21e80dd08b60c7442e843d0e3e24b40499074867f02541d883b501fa36048ab824f08b621340e2888f05e22922127d1570a6a040a090c1af2b6903f65c085770ae203f42b4857b113a025408183af076a0144090843d2bba1fcc3a484f70a7a131c07183030245048607e8121135202542bb85710ad215ec44e81af02060ebc1d9853d082a17641278983088a17cca72826f04be259a127c3b107662f544ec890d0c0a21ba090c1030a6a116c3c4409581fa040c1d883b510aa269c6c0893711460bdc23c80950d3a26f44b5812111a247e445181a307620ed46c093b3126d048649b8663135e152c4b988550af600841458bf712ae1a2413d86f10f2e300a04ac095034606b44688d01020102561d9876b13120bdc0828663135e152c4b981210f1a51740e992af122a0254399812d025e23441278956824321543a281210a82255c07288d11a02040419f854c8a83150407288d08a8315041b5855a88f3228c1d883b51b0224dc17b81050cc626bc43a81ab08f221d44b4854b12e61e3439988292ac604bc13c8bf712ad22ce08082fd1255229e21f844b1319227e2a084cc8f13005c0078788910b1c7ca92482991a225cc43a812d12d21cca3c4c4f70d73018c46046638a66332215dc2e911160536395959e81fb040c07e814d11460aec33192e1153d198e21e8535114e0224228884c85770ba435b888a829b03f408182bb00420ebc00783b501ea221426686451146332444f871f2a4a1fcc41194530e3e54943f892350352146c0969513054e053215dc53d020503f6081853d2c6a230402883030cca00841d7800f076a1314263864501fa038c07a81230e8e1d343c38827057619ec19e83530d3a4dc4080455b8e52) (ReplayFast.packedGroup 6 0xec41da848d09320f4c07b8f5e838b0c24147823715e6087421e857b0ad202543298103075e0ec41d983b505ea25cc4d784150a3a1e1463e81670bb2466c4d383051a32071217ac309051e08dc579821d087a15ec2b480950ca6040c1d883b50a4646148cd841905ea07160e2846113090a3e044828e86130254783821d087a15ec2b480950ca6040c1d883b3076a0c248cc917f083213d42688d1903890c2629c824f043a15ec2b480950ca6040c2478309067e118418b4309876210640b48f60860b106c055850108c20c1421089c50e3e49941d2430581560ec41da87150d6220e441787f70ffa199c42a8447088a4acc1848101271223cc6c0893a849f093c1828539012a3c1c2bd8569012a194c1d783b522d60ecc21e83b122b60cfc2308103062f0c5c18e81c593262f444c481c511290c5e04a8317114e262218bc43d07620ecc1da81271a3221bc18b89a6867f10f404a83b107660ed44c28127063a34644d78871062f11445e64305849e087421e857b0ad2025432983af07620ecc1da8af3046e45cc8ad916b09f6261417ac31d18dd0a3e440844d1389093e10e843d0af615a404a865302060ebc1d883b3076a093c14782f5060a191c46e8b2f0a3e45a48ac8461083226ac68c8992860b0ebc1da917322d613ec4668529165d0bd62bd8569012a194c08f8103075e258c4a986470a3a45ca147c57b0ad20254329811f02060ebc1d883b3076a34b46bf89631292191c8ad424f843a15ec2b480950ca6040c1d783b1076a093c8b591550c8e10644c98127063a220422789cc849f10f42bd8569012a194c08f83af07620ecc1da824f22b61514696894912ae049c18e886108a2256a127c21d087a15ec2b480950ca6047c0818021001e0ec41d983b50c8e12444b18d2d137211844d58d19132603dc127421d8af615a404a8653075e0ecc10e8f0722bd08762bd8569012a194c1d98237043a0ed48c6848702e6123c0b48f64838b199c0e24237812a3c1a10ec3b107660ed410e848d07a645da10ec57b0ad202543298021001e0ecc1da918d091e03dc7b24173875e0ecc1da915d231612348c741558dfa1b6208fc2370d0e05540818095023e23444638c590c8e0d2c229411f846e02540b98af3023e266c4d7851d06a1047e0b98af3046e040c04a811f132e146418286e7125d047e5798103046e15ec2b48095023e194c18a8021003a15dc1d783b50c8e148c1a28f75060a0494147821d221e422418b8167229d071617b8dc482e7145408182370e2a1a1c1bd80950a720c140b9814f133624bc2a482f50a8204944c0849d121505ce28a853902e6040c11b864706a20cfc33481c4867f0d14092853907da0cfc48885f70bea261418e89b287db152432387150d0e0deca6e433f868a040409286470a2a1c5434383b107660ed42f883ed067e346421d843d032a155c27887f30fe21bd4411880d2d0a1ad4174833d2a4d0cfe19f88ed12090fb60978345020206e428a8687063a0fb419e936e87db1cb43238715156a1ad40d988351072208c3fb87a52d0a155c98782e90836567c43443458d0e06d455d42f5868a0bd4ad24351846e040c18286e7126d065e3238715182505ce1828237020605cc1a889a710aa26bc49b8479032e0fb21a8c23702060c140b983510dce24c20b9cbd7020608dc38a868706f602540a7899b132e26544978541025e26040b987af100217dc4858125068a126a182c103046e1c54343837b012a0ec41da8d8117ae14d40a7899b132e26540978541130205cc3d087af100217dc4858125068a118c182832105d223a410593ae82e71fdc3ef87a52572155c98781730832135a2a0cbd5024e0c74485886b133a34f42fa92648a6b0ec41da8d8117ae040c11b87150d0e15ec2b48095023e194c1bd83b30c8e14d44d38855135e0fb423087a5231a45fc400841d12d6262418e89bc8a6b08dc081864707620ed46c082bf0e2a1a1c1a889a3025e0d3c55a86b5036a20bc092879926a223ea1a8cbd7046e040c1a5883d0cca191c38a8687156a1ad40d981b5105e21c40929487024e24442fb8984846f055408f8103012a0ec41da89a111ba08dc6c089ab138a20f460589b8846f047c4e28535023e055446e82370206108404a89a106f6152438f85411372145c1d287ef0ffa15344c98bd506a115362fb89210682049229ac11f02aa237460585348a83047c0aa8c0b11b914d608f89c5023e26e42a5894102aa237411b8103084202544d0837b0e3e145c1d287ef0ff61ff41a887b1024a126e17a846286a30d4449043a58e3e176c2ab423787660ed434186891b2a26e20aac155023e040c4e281a90e3e02544d0823709350d462fb85f513260c744e642378a4a27120aac147012a316404a8155113205540a7835102061c54343812b06f602540d18af1046e242c1d289810a6a049c048886a8a6b21044cd43a58a9e2a9a11bc0950206049418395a5133505561d783510206191c2bd8569012a047c32983b50042051c00780f7226a0c541ba411f9822047a0a7c103012a0ec41da83a4823f040c8ab814f135e1c7c1d783b30bd60c744c2815510e2116c0448415119a1454095834d023d0556b7187ef0ff61dd43d88e09024a2444106825d26a9053e8ab8315012a00742bb85eb0a6a053c0aa831508b621d40d88389012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3407a824f0c9219fc46b88a901ca3b921a5c1cb003e0724006834b10f611a4324885f049e1e0c07a43a586a221dc0648091039607241a888a5138e06ac3738959024e1e0c19989b111a604a42a5852106c61d721cfc38f05c221fc49f83a506a2272a170c1cb038e0c2c17082df0dea06141cf43a5915a273c17b89c308a2201a1c7c0c90ad615e40e4955706a217bc54c435d80360034046434b839607241a5836310be1e0c4274351803600349b8808c86930d1c1af88bc868b0d841a389608193032419fd4830392071c37f870b0dee43cc1c3856b19650c760e381c921e50c6e759836e862f1c6c75542f59f7e3f3c14a8eec851f0d041ac88bc846f25f41a7894281930cfc18e823711fe244c39380c9246a1ea4147838e81930bd448988b501920c7411b831685eb244c11b88ff0112215c136831d067e0bd4147838d0f5e1cfc3fb831b2722240c687834885eb08dc47f808910ae09b418e891f05ea1c6c75587af0e7e244c9c8890306a20d148e04351846e23fc38d88571d561ebc3fb83499a7a245a19fc23711fe06b444442f5923e243c19f82f511690cfe487823711fe0c740448857122609b428c844d25e10c6e064831d046e23fc2ec833f123e1c6c1a488b506e6069c093831b121d0d2611b88ff067e247c38d856b0af217bc200840b063a022442b891304da32043d7873f2722240c2fe91e3068b023c226932a867f102c06481cb0d9e17ac48b8345116a059c19f9106868b08dc47f85eb122e032418e8147260a1ebc3ab8913062f4904487812706dd032618e81c9062e2a641a2821f01910d160e48319ade23fa218bc31d046e23fc0e5856b0af2072418b89170bde102c392826f163e42cc81f908f1f4623f418c833f116a0a3c14f87c8867f022442b845112250c7611b835311fd0c5e18b88b5046e23fc044840b1226215c136844d21650c5e0e484130bd6247c4898527216e3f9c10f9068860b039402a812285eb08dc47f812d0a420d74444428f846e23fc17d8888846f0c5c18288f91112246c17b82f5051e08dc47e827b0dce300c48f878f06da1e1c45a80e52a690c5e18288f905ea08dc47e81cb039209ec7dc904f043e423a182c30506160c262b585730b710c160e581c705c20b7c37a83be85eb08dc47e834906960c1448f428f85ea0a3c48f42f585ea0c1692788b485eb222448d828f123e051c322823711fa072c00f81c9001a0c0c07280f50dd20bd41828ee104f63b7c47c82230616277c46f85eb04d6245a182c1c90396191437482a1043e3c4217ac1cb1e520a8477142bd8e2e2142147c649123508de0e581c90f0622d411b80e51111093e0e586751fd508de0e581c90f06093c7fa891f051e22d41b18127046e243a147c8b506c6072c00f800d111203d4072867f1dc9093e0e581c90f0622d4093890f025a007c006833d06d2247c290888901ea500c07287571072093c32286e912261c64a008223044e3b7a127c127121e072c0e48783116a08de4bf8912824f050c0934017802e51ca10ec5a5040a49ea0e2c4d92755065e19b83330ba6509a0b9d4c10186481401f803d1089053e28f85290a4a33da093c1cb03921a6c19d4125823a3ae208fce9f20620f5481741038e4e2cfa080c2050b6d03ee21d845c812b06d41a98b388043192c319401d8dfe1b6200bd1cf0ab9003e0078021002e17ac8ab4017a2ae025400e857708b6005c2ff84f901ef08643f3401789ca0082007c095002e003c27c86b8804300844e28101029e040c32387150042049c2a780f70af615a404a8653023e0ec41d983b512ae25cc42a8d2d135e147435880fb105e0af420e81732312101c8c841018042053c08f83b3076a040428e896e820304040a781030c8e1c5401081270a9e047c1d983b512ae25cc42a8d2d135e1a1435a8835105e208c15e96850bee245417e81248203053c08186470e2a0084093854f01ee15ec2b480950ca60ec41d986a5043a04044b98855126e228c0cb82f7137a5a1443c881f231245f420e82bc82030ec41da8d81012a13ca07dd18522fa101c8c34021820603dc0a781c50a461e443fd87b10fe6208c11b811f0af600841d983b508ea040407d828b049e2494696893327c2196c45d424f8cce0bc4b4240fb87620ed46c0814f0af615a404a86530042003c27a80fa838b08dc0a780f7023e040c1d983b512c634b44dc85170f221fcc4118afd060622ba093c14f020607143238993024e27120e2c1c5063a455a093cbd51242049c18e88810c0a273210ec231202d07160a780f7023e040c1d983b5132625244c48d2d0a461e444c287f30fde1f7441187e1038a2f44332846109aa05e428241c58e2a199c33b414f81ee047c081809507660ed40a7894d134234b438a89970a961a140e2821d13022f54093831d121621ac4ce82650bea478210ec095038a26841da83b3023e253469689970d0a152c0818715029e03dc4cd85190f221fbc3fd87b10ffa17dc4858475024907161bc837f125103de08f8103012a0ecc1da80ab01ee053c4a689a11a5a1c544cb8685133608744c081c5118e0d94a2f421d97aa15041bf890a838b111c57140f78af615a404a8653049e071410e828f07a6123c04a8021001e0ec407b8f60851f093c1d8821d0af615a404a8653076a0f4c8bf421d838a093c04a8021001e) (ReplayFast.packedGroup 6 0x6c19e80c906da0dac4ba89592846083491c454d90ee26ec4c5801b067a1534a0a89cb0a9e2cf44ba454f803603241b48b3712b1153643b825d0191152e607885e8a93303c4aa45458b2217ba025c04b2a9d15061378b428a7309b4995407d80fa175410c42a39fd60a8c7dc4535814a008a294c4372b89143627493e50cd60a2a284ced722de0f648c945079212008a1ffd47907fe34b2282c2cb103a16ca080c5a50201003e00788168a03003c9eb44f3801e1a4a26bc00f0f6d13560078c9e89a7003c9c34135801e04d224ec00f1841126e007933a8933003c3204479801e2c8209fc00f027d11d600788b088d3003c4fb4453801e54ca210c00f2a7d025e0078096883b003c911441b801e498a1f6c00f0d310efe00793a2876b003c94f43b3801e20ca1d8c00f24750ebe007868a874b003c8e5439f801e47321c8c00f0cb9008e00780228597003c2c041a3825603940d18667020a09ec51582ca871f5814b0a4245848a3e7a1b1c1cb038e3be476d41d1832207420e7c487039d0d4619e8a94869f07b432541138afa044a1a5c727150d0b3605282cc86931cb49034345836a14221a1d55701910d0647380c8865701d419542eb801e08ec06492b685c35bd448342c58606570a161c1b314f10af617886e0822719b4089428f8e3e4aa2127c3632d95090e0d196648483113490e41a785e652120c0c0211ef63e840fb8e8882532ebc7d5410d8b0e177a00dc241003604349278181025203240e4813926f1060609481cb039204347fa80c90482217c0d389590302250c392844f2659069e06481cb039204347fa824110be09740d342418112006a11bc09d23c5069e2f58a988253006c086924f02510606086924f003504a61a981cb039204347fa83471285006e094801b039607240868ff5019208344aa81cb039204347fa80c9041a0d240e48a99039604347fa85eb0816256422590b28253006c110821f073d006e0e581c9021a3fd4094801b0302250a00dc01b001a069c0464129821a0d7492681c902520d347c5810d019208dc12d825f045a25d42f5906a846f0724094834d207d069e926810c82530d740e581c9021a3fd41a480c90252234c12f81c9207d04a60e581c9021a3fd40649389025222fa0c0c1cb039204347fa80c90253096c147903e821b043411b81290302093c0648241048608340d34243917a149c4aa4241917e149c4b841a7834e03240e4825b207d043604480c9021a08340e481a7049e40fc09cc0c904b60974431410d8192093c094894304b6060411b856b0af209042f789550722148c1c787ab0f5e252c09c87dd0e7e022442f85150396071c200840b27221434288894708d61bf437f91c10866253c0ca84d305ce043449142418192093c094894304b6072454c42378252093c06481c90482250c12d82c50192093c09482411286096c11b81a7030242dc29c895512a206d46f14241834e03240e4820d20d2090c0e481a7019208347c5822d058908de09481a7049e03240e48237117e22f412d9378846f08dc09481a70302093c06481c90482250c106812b26be3e2c83487a10f3e1e643ab8779105e3adc15e886312ea4bac4b29355045a090e209906a848304a40d381810192096c9b187a70f324d7c9468954846f04a40d38181049e03241618243049e06040d38129058603240e4823712860834170906908260902161c0c9117e232c45e825b0d0a0834a19812f184e1e843cf879911a61e943bc87a70a0e4d541d283db0ed6230a121c96d12a21c6c12d8342846f04b40d3818101921c6c12d8d388253072c0e48333026e049c0c08129069e090a094c1cb03920ccc09b80c9046e096c0c0871b02520cd434181a71a720b0c162c5d915310b0e9ac81ad1105090e1a888ca846f07240d381c7046e0d14120c1a7039209047c5906b045a2a62120c0c9039208f454c4237839607241998137049e22fc0c0812712da14841a5892702520cd434181a701920dfc0e3841321fa41a48198971058a090c38c8758834f060412781cb03920d6c1b28237120222fa0c0c24f039607244be818106820d644b0890111b50606064857d039615ac0e4818112c208348278f8b0542195483641818192093c4be825b039240fc16182e9049e25f4064825b03960724199813711b6069c1c687af024e26dc2a5834b127e04a4127897d11b6069c064837f003e071c00688ad01ea0414072818104823bf2161c0c9049e25f412d81cb03920ebc1068961024e0ccc1a58137136e04a449f88db0a96069c17582c30f5e0e321d7c24f12fa072482c89cf060e22b2161c0c906fe072c0e381c905d643bc8159059058609040c043a58e3632049b1884e873f03240e381c91f463e2c11e8f7e871f258428c895086a31464467434f8a4e14844d6434b8396071c0e4833506661bf4ad34345a0423dfc113903485c303240e381c9041a0d3c810424f8ad60b840dd857d039607241d086f30caa0cd41a2834b0112093a1a5c56b0af20b849c485ef139603240e4825f15310b8606481cb0ad615e40e4838f05c20e7c1a5835112720d743c189230bde17741a7820d20d50d2e2b5857d0caa072c00f81c9001a0d2c54a80f50f060d121a5c39f0ad615f432a83a501920d2c13281cb0392093c3c183af0c9242ea1d7c1cb27a62572127c1cb003e)) (q (ReplayFast.packedGroup 6 0x3ba089c55319a2154466a836718f61acc62a830b022649e4702447b8d3e0de404485510a3215a46678a6908c30adc15581b3157e11821bcc379011200042a8855708f6353c2b58d2f0af6352c27d8cd50af21a7c32b457ba992100469a82271ab115e619e85510aaa32dc5348cdb0126111c1b68c950aef1c9c29c456b86f211ec6a785570a2a022438086f90aa215546af856b1a9613ec66a8cb714d2111c6a6840b1ab21b54a69456b86f2357c2ab851501121c0437c840107ee356436a8d4d0d5215a4670447b86f2154c2a8949d08f60d8a2abc3790116154c2a885571a9e11ec2a7c54f1aa9155e24484871abe35546938d4488c31544230447d86f2153c24b848b092a399c23e8e308a9f357c24484931a9e11f46a2446199be336428c8ce686f3059c000431786f2024c18b81b11ab500060c98515031605bc045854f0ad6118400085570a46145c37c818b0aa20d4c1d08ca88aaf064c28a818b02de022c2a7856b08c2000437c85570a320d4c1d08c9c8aaf15441b08cda800338d470a8e13080a0fdc2058e0f1c22386c24384fb000218bc9cd8de488c315ac2a8857708c2384c20283f71c1e155c70844618a9e15dc1b084608aef15ac2a785150316064c0b78e351c2a394c2bc83f7081653dc1188d8c8ad7153c28a818b032605bc71a80890ad215ac70a85790aee0d8467045798aa20d8467b45778aaa14742b8cccb08862a0a2b5c0890a9e15a42a985510aaa15ac66194f5197d15ae2a780890ad215ac2218a6a8ad715a423085510aaa147452f44618aa615446778cf708c233822b4c5550ad2145c28c8cbd088e29c22b4c5510aaa156c22395048ab729a42918a7c8a9f14540c5819302de38d404487010df2155436d85d9081610042f584110a9e298c2ad455d8aa21554a668cb68ab715442aa8e131c8a388c7298d8709f6121c65b8cd714d208ac91e454f832614540c587010df21b6c2088401081605bc71a85510a9e39147118e530aaf13ec2438cd48a9f145404487010df21b6c2f5855514c515367088def02ce0a7c6a5454b9b0a13ec6c64549a9d639d22a0ce191b260acc73a453b9c9613ec72f42358aa6154471a949d08f608d20e7cd931c5237dc72f81cf1c95048608381208a1b37dc14f8d9286ff399c15b8d8c86c70d8c6af8d2f054234ea0dac1b50a810d8ea8d8e01053e368a1aec4cf1d1613121a1c1ad14b50c5638c934884eb178c2f482ca84c7111c2248cdc847b0e04396863882e30ba40ea8ba48123058c03540158a1a0444275400d8b265452002c30906ba0d0c18a8015001a098c18680630122199c1bf800510962924450400580ae098c00280c90396007c0e4800d02e209d407a884f01ca1ba411e836284eb006c1b3836d04e90dfe002837e8123003400a8063000a0324454809110f5098e00a800d04c50d761ae81c703961d0418a8015001a018c002801b067a14ec431887b10962d44436453b80360cf41bf8057112222a444d81b116950dfe00d81cb003e00349098da886bb0054006830b04c50d0e00280c9002a003442d888d00c6024602b825d01210c5600a800d05d2098a13dc2b71e51068e347960282e30ba400d833d0616216c425817110fe0da41b6885f0346213a0b8c0050396007c00686e70c92217c7da865b02e109d643f86e710bd099684990db05423eaa048c1cb012104e68568fa105424232002c0050b6a17f422a813884c7018cb724233836602da09cc01b0afa15ac92e84e50ca9024674493fd1d5900160488005089a001450e8091800a219c21f8872800b08cc00280910192099439185f502724c22119c275000a024400d80c910ce21fc131886306da0da4427885f0352097c106935504661dea131c0910192001400d833d04c509d600280910192006c19e827504f6098e1318b3c84f70324431827b109e4d843fa8815106109d604881b3000a03242ee82650bea539209cc7f71a79024606480050bea006c19e887304ca024409c8971138617746484139812204e4002801b0192270c46783670a91024609c801b01220db44674091819221cc048800500360cf418a827512c90c5643980050272006c19e83150c0222fa18ac69f01920014132801b067a180418a427b803603241b3854a837f3c9c78882a11dbd05c607a86ee8273051c1ae4127a46a3ada002c35d0036032409c812706ce0db4002887f12c226444e1820d03664d543bd873f23de015c45640058036049c1b3813901920cf41bf81cb037e071c0b88343130e21244aa85f7041a4d543bb879b176e09ec49a8741134a228400289be86871c640d980c9012250442af417180360cf4064886710e6217c38c8687041a4d543bd87770fee1e6c9a881710abd049e09c801b067a049c4398b3d10c5049e00d80c9024e0c542ab89c3130e0dac4aa820d184a4d541ed87770a761e6ca1989ac862b006c19e80c912ca25f41b58943041a30949aa83db0eee14ec3cd943112d9049e00d833d0192049c4b8871b2659049e00d833d167a06cc4b283151286049c4b694750fea1cf49c84315862a1a7c1b8801a827304e42a680c903721cb41a183a305d20c2c12e8873109621ec403885a8a9b032443b854d11a60974064898b1376006c2a789cb0e32156c4ba836712b208349aa877b0fee5b8a2adc9bb0aaf006c19e8b3c8a9f) (q (ReplayFast.packedGroup 6 0x3b043da87bb0f821fa40d884c7039e14ec00694e1294e1a7c6e0852d06460d7c70c41b1a93a12bc6fb829f1aa9053e09794e91c52392ca2b8e3907a60f5472a8d21040e55540a3c45b0b7504be05b8001096e533c6d58e5f025e0fec725412f897a38e427d812f028e081c69083d7080a39520a3c5530aa215545e083c3179d04be0f68dd6820f13ec5c440b7820e04bc05b80010a2a53a426280d5006a022407a40ef85420acc6f240b7816e041c00085150aaa117453194e92aaa396c6c384c5293a051a05bc10701de0f0405b862329d255544724147854237ac6f883d91a2d04be0838515000253a4267410b9a420f5c72a4107882202da077c4bd29d238e205bc5530aaa02dc07780cb1c8503be05b8107000203bc08584bd1a9212e471c411387c2000c233410b8aa615540658e2081df042400083b7016e145415080ef29d21312077c5530aaa52740658dec816f0424083810b022653a41d480010a2a13141ae845f293a18a405b859d0542369a05bc58d0002121405b8ec1054237aa05bc58d03821ed43b082a1016e17042e180ef299236da089c1070212042c1d481c10002121428a8db11cf638c42ce8b9b1d821ed4a74835d0c521d842e085c31b91042e000810b1ab212e4737410b80021be438085150daa154c2a88555021612e42508d5f0d52044c31e8cea8227353c27d83fb1a95042e37c87010a2a1b5473a85510aaa1aa46aa94cb021618f41fd853a8217154c2a8855519d633bc660853b087e0fcc72a41098aa613dc6c9410781c6041ca4e8362820f038c00085150aa613dc26440ef8aa615446f78e2d1c8d02de2a985511bf638b47314029940627ec28c89fc800349f40148593282e000407c850d1aa901be1318cb880531be4380851500de1b54200802880df000405b806f16fd02de2a8814f016e145c28e8b8c816f15440a78b890a462e12014c0010aa200a405b810701de0424085814f0a4a17ac679410b8aa210fc5c241098a2e147428f8b8d0bd62e2a077c0ef0a3e15442aa8b6d0a4a330a083c029016e15442aa81070a3e14942208cc2820f00a405b8001088203be2a8855516de145c5b640b7820e02dc71a80ef092e153a077cd5f1cb6125407741078912121c72d80ef880638c205bce671ca6124c2018e248053176400085150e021be40c585510aaa01bc5bf86d90bd60cf401480b716f22dac5bb8b7b09fa11142f981b516c20da45ab80ef04d60e8c592830b0ee20b145be40ef86f615545b585f316f21114391855316ea151c2de866516f902de000806f16fe17ac2ec8551016e146c0d4855d19ae1c8c96b85510aaa32dc2f987230c2102de2a98555197233441e185d9000201bc5bf87010df2145436c85eb19ba154466a84fd0aaa32e42f984fb067a02dc5b0836918f603bc0838a6b04c609c4a9691df0c29041e2aa8cb90be61be42a3969319be315438e87a281df2f240e682351b1902de1378b2680df00042a8806f1bce2de2037c5510a4e148466a4029800239446c282b70542352c41d8dee800300a4000806f1ca20de415b8d8480df00040148379080201bc28a80010df21c0420086d507ee04240448d9d1b0e368c3548569016d01be15b8dc9044e39ea000c02906f23a04000848b092a391c1fd8e2480030004014833d00de10043678d6d1b0a18dc2a6406f80023a0401483790112022c2aa806f016e15e40778107021653dca7e83f7047239641b68a4f088e321a085c5790aaa089c116810b04723274a7e95f51b75042e19e836b06da31b45278c870d1204bc1909653272103be0148d85273253f205bc02906f20224000833d028e15442aa8a6b19723354670852f06d60db43f48c7b192e2024344812f0c0203bc6c28d9d29fa0fec2df810d1af501be0008029067a1a7c11c94fd1b0a39341138dbb2bb21532014c3790112022c000833d0aa21554014810b022606c405b8cb714d215e404984470d3e1c646c382390a7210142058c951af63674afa802b0b0e0ee40378d64836300a411a81130052042c1ed8089000215442aa8da30a9632dc5348579088e1aa46c3840b1b39044e014810b06f2154466a84fb016e08d41bf410b86f2122c0848e811b1904261bc847d2a1502de01483db1d02152a014c3790aa200a405b85230a3a03ac58440b786f200a40448001021202dc08580eb1629042e1b680eb15d102de114810b067a06c41368113012602dc39e87ad05560e32089c33d0aa215540894229867a15442aa810b036209b422181139986332c1b582ab053e31dc56c838c821703ac4f2410986f200a40448001067a15442aa8517021229f41b682ab14a6297cad041098a2e00042a88555021233141b5836d18ea2c1c644410980020cf404984470aee145c1bc855101d62b9c000855106da2c3a014c0890002154401481090af23352084c02906f2022400085530aaa13f427f80ef020e04241b68a7119a615a423041098aa615546498c87149e0adc15581b3088e2afc64d4107867a0aac14f84630f5e1e9c39f87992442041c1148a7106d62902083ccbd06d631ca077c33d14d63384155829f06d60db463d8c97063e09b40d8942d071900a61bc802903820eac044808b010600040a385530a8e15442aa847b14d632e466a8cd10556073427d83dd09fe2f240898c97062e041c08581090e1e) (ReplayFast.packedGroup 6 0x15a42ab84ab0382522cace857b02260adc7e6411382260adc7be4113882216740e182b7090a3f5c7ea8fd3022612847e845698aae0704a4584b10ad115ee15b8fca8ad30adc7e9456181de1ca432a45578066155c8568d27214d155ea45841108ca12dc7ec822d2259130e7e5822d22391196894822d1fa50706019948b01ee081c23281c109863d246938f42898712e4261912a8383119407b8207291607042ab83fb1e79155e25c83fb223d070623280f7040e522c0e08ee309723f4a0e0c46501ee081ca4581c10aae12e425f91268aaf103c7a241c188ca03dc103948b0382155c7a184ad2249155ea4f84a11e81070607b81c108ca0814103948b090a56742ab949f1df63cec2ce841102263d1a2abc0f708ca0814103948b090a567420881c1223640b42b0912888cb10442b4948b08ca130c25c85570af608b48d0457b855a15a6a458465097215a41fd90028ad3522c23284ad098612fc25c80f7040a1214ace901720263ff4208900d202a3e040e185618b3a044a232d48b0ad212dc25084651eda0ab47774465ab3a522c24280f7040a15a425b84b107f611947798ee91db63bdc77581c30b3a044c2088ef488cb155c2b08033082208b4115964d00d6355c7aa815b02c60f8611a806280071f043e883e1000611922b4c5690aad15862ab80330ac2349c2b4c4111de208b47b84561881e158420882ad0ad115e60608081017a0174102948b006607249ad851d2ad615de09f81930ae30e7c27b45698aae03dc102948b090a56747798ef51dd23b6c69581c30b3a088c76e81c9017a02041fd80c107223bac06c81131ddd15862088ef72e06155e07b8207291600cc2b08557097215a22b5c081004515a687390a7055a3eba2abc5611dbe155c78945619a4e130c790455d9dbe155e1568f268aab1134525454fa916165425084f717e21bd407784d6895f28b4a8e95491495113ea1b8a4b089e2b54b0743aba19a40942ce83aa81ef12bc2089451007a01042a780111e1603da257d4512b3a00fc25784f68aa7099c12c8c0081df17e40774551a4560fc2257d48b0b2a12bc2dc84a10b4213c22a7d1ed17d6095a094cb230251153615b8f4c8a970adc8a54549863e0a2a2a3c5d107e115062b8853b889a28ca288c4f30a21051e0a380688a733ebc790829f212914be31687308757439486e90d3204a438c87381c3022716142e083ab09f618b43b185610f861cd4089452d87021cb41ae452585620acc7934523906e0adc14f910c8a3f147c15582931e61147e79f829f21e1147620780810992036401144c18276008a032c5950a1a00cc26083f308ae10ec05280648a1b17f4b4c44af9e1a12ba221c77d088611345e1450597462e6222cc45923e113fe8f984fd88021daa1a5c44b06950a8e2bf82a31dc913066838c3e897b1bd438285a11a39091e2358246895f16542dc44a78646403a240c049008a064a23ec157032511ee34883690db1119e2d2821d0c420fb4165866d0339118638f964323ee23d222fc0c5058908f64ff8e948003000411e404b8002012a223c00125b51106000850482e700040b9441d80023c221eec00110310f6e0008896879700042e343c3800212021e0c0010fa50efe0008ace8177000405d423f800208fa1dbc0010c3105de00081768753000477f438d800255121bfc00119650dee0008f0480e700040394379800218e21b6c0011d990d8e0008f2c86bb0004ab24321800236d218fc0010c750c5e0009444858b000420e40d980020362131c001077d08e60009372846b00049254229800221120f1c0011039073e00085a8836b000490041b18002487a0cfc00123cd033e00080ce833b000438841938002067a0c5c00102ae479a0b5c4372739053e000804b079904be01791b4825b01041029314821304b450840ef8bc6189a000d4e9000102de29e83748003062c6aa814f0002129c0b580ef29f6066425f80b7025e38e2077c14f01de0004253818b1bee3554069816b0211062e0c58e75056e364a0c5c14f0002129c368800d01de496c6fb414f829e03bc00084a70b26062c6b58ab90019062e0a78001094e062c25984c11c320ac46aa418b8b2603bc0c59417056237dca818d3a829f053c6d18e1d056239d46af800129b2129a0a7c001094e154c0c98d75056e35040a78e1883270acc15a8d2f0002129c2a98d93029f12d427a40ef81de0a7414c8da30002129c0a78d9281df09e4077951101de038c13c8001094e0d8c92d850c81df09e400084a701de064c1b1925b1aa9066600393c683270004253816b298a064c150925f1ce9064e00084a702d60004253925f1b2503be0c980ef1ae9064e6a095031c31062e00084a71ff6196431b8de4829f12cc93e410b8f6a0bdc4a24001a9d2000205bc5530aaa0f2a000c0010df2062c05b83a30e0e06641728acb032606740cc818b1c0d000600085a5029e081408585b30c4639bc6eb822d1b25053e00092a0825f34841ea8e288003164c000410b83a6042ca764109806203d2077c0ef1c3a0a6470040b7829e02dc10194e9025e1c2c0ce810905a24f9c0f1950d0a81042605b812f29d215240844001800214542b3859506b9053ea7480b7000214540a780b700020eec761414f899e04be2d28593289102de084812f029e53a41ed80b70002121428a8e290b1e)))) (q (q (ReplayFast.packedGroup 6 0x65c7f041f3873601f406e827d1fbe042c23881f3089e5a8ca1380c3046e15b47f0957b08323f7213ec10b07360374116851d2856509c764856d0aca16a4104827d28560e7489f45a99e16509a28ec22d021611c41cd807d01ba07cc227942b2d46509c061913d046e15b489f957b2272106620c821309f9070608584712afe113a085c39b0a3a042c10485a5284e1594308839b01ba042c28e8209038201d410a94271d1e34c40cb8fe1080a18947ed81b107aa3f942d48fdc832f0f641eb8fdb032e3f720e0c1c10b4a08b476494270aca1814308c6130b65181603a8215284e0704698839d227e1014312913303620f548a491390b5313749d5439d87b20f5c8999139032f00dc02681968383169400d94290b961644008807b042e0b2c8d98695066d042e1cd80dd03e6113c1ce8d710c0a34c4a1594270b023fa42b68f7f0b360704202840908aa3f6c7f3957b1fba05cc772802b092a1fe4085862a83830e6c03a802f0c0a1604a13856528560e7403e80dd089e3f842d4859b0c56294452582f703821134aa4439d873601f406e844f045a4d6ca1596a3073a05cc300c2ab1ea90e76116913f073a10cc89c80f707a644ca2c0c02f0082065a27ecb9717650f861578fea832f509c03a856d032e08521cdc0dd07360f847c582231fd2160430082091d1e17dc3118fe109fa0f5c7ee44fd89fa5712300c58107c203747c582231fd210447ed80c31fc218041e985791fb9180606e83e11f1616040618fe104463fa42088fdb07a617d47ee458187c203747c582231fd210447ed839b0c0208242c08e8e8c030f8406e8f8b04463fa43008605a4ce0024a07460188223f6c69886231fc20e742aac3d31fb90f861cd80dd043e08b4835841120c60f841048ea70aaa17de2d28e9a87c30f8406e821f045a41ac2089063018620842fb83d30bf315e483245f78822418c1e990650beb168c74d43e181ba087c116906b0822418c1cd83e104123a9c2c0c5a50af6184c74d457b9a62155631183d910410f8611680dd043e41ac017855524ce0f822aac41120c634c43118821073a0f4c832439b81ba1474238881b07363e2c1118fe90c463f842088fdb07b20f4c74789991fb90fb61f6833887371474238881b01ba087c116906b0c462084208906307b20f4c753899920c903761cd8221045603741178f9b0aaa188c7c984111f1a153c2088f8d0c463e4c1e98f8f0af313f4ace45558b2210442d98f8d0b46102c7c783d31f250e6e1cd8221045603741178f9b0c463e4c2088f8d07a63e3c1ce854f87b23a1a1cec04314a10e6e110822b01ba08bc7cd8d3107360e740c386f7081610047c991e314c50376a1580dc897b303412f8cb08717006c2d785910c4208e416540dd81ba07a625e851c81bb01d410a94270ada5a8c227822b045e01f406e8471042608240f480350a9d07a6117822b1d2e40141c5819701320784026843b1ffe07a4063840507aa3fda0f4c0c5201210646478c4305ee2b820cbc01b004607a409d827f032d084e03a8215284e006c017805d027e084c0cb40dd80ea509c10a822f0456113c1c5801b0aaa15e4028940f005e04dc0cb92a50c564054109804109ee2fec525825d089a303406e8be88427084c56545798aaa01d410a94270ada08bc1158d99089e006c1048e970af218ac08e8ef5276e00d40ab81970902084c1b1457980ea08bc1158d99030a061c114854e8aab01d4117822b089e499c9db854f854e3bd228eca050c264d9a25ec4bd089f113c1158221045e3e24a158fd6897b11c4b3b8303180907ce22781f903e607fc7bf812d1d1d113e7e3821f045a4164a15911487331aa435790ba848b15ec12241c1807a5892076c1c101d603b44e941c193c203944fc411385560abc7da40f78732044c17484ab01ee07040ea856109ed07061cc840501ee0014019854f00c503de0e080e3097a10141cc851d082203dc08982e9095616540198579001216a422785548af315e43f3456197f62b2a25ec40507321044255859500661f9c25e806b255e509c2ba8560897b1044202839900661f9c03a811305d212ac2ca8089097914762028411006614746938573a326401c11690d68a3b1014208812900ea0e6407b811305d212ac0e080e30b2a00cc2bc84bd8b5200cc03584bd26e22b2a25ec07505d2113e3d9954d1595084e13f821300450e6620283990b2a16cc2d085731172104408982e9095600cc22780810b01113e2d985730ada0ba425e8a51089e004c0948501284d0e6608982e900660e64933847107c30024046439981ee0f8402e83810b2a16cc2fa835d073217dc2d0857303825674a458033017a02041c880d90a3a13dc1cf84f08a3b15cc07183810ade165432a851c87c30e042ca85b30bea0d741cc80332bae0f822fac11305d21bcc2fa45f782260ba43958f830beb567c1d180090f6517a662085b28bb716bc13a45c783aa16ea2aaca6305d2184c257c555095d170e279850a8b7b0aac15790168b5300141d282e5097a167637a87050c4d163615b9008897b12f401f80628b03126c565457d991e0bcc62944bd85ca16842d94147a1ce3ebc15090948227044c10385bb0226081c0a384110b2a12f22bdc2b70ddd15a65c190ce8aaf3ec4824822721d112f62dc859f0fda0c4a089c3fb0225070e25e84f08227) (ReplayFast.packedGroup 6 0x8bc7478fe107b20f5c7ed816f1fb9070674b900907b20f5c7fb8fff02df0fec0e04133808a000c0268133045e3a3c7f083d907ae3f6c1118fdc8267169474b900907b2490c2d940458006011442181e90816000c02293d10822013409985ff0c4243cc95791ed1da21dcc2e5875f031e0e2c749844304ce09a4516843f149904ce022804d0006210c9e88411032e028c8b28a631d25011620580448203063c0c3816e808b000c02281330b220402099c04114a24bcc060822a808b104402680030b2216942fb862107ba011474786a11fb5011631080030bfe0e1c2d2801b04ea0db418f83790bd655842c88411009a0884227937107fe022c0c78187008a0924011823917b604cc62d444f800617fcab093b706a10c660269015045e3f920a4c04d02920c621ffc5ff00364b54007875f026e08e21eec01b0136003c2ff92f3015a08e43af4337809a3bd41178ee4809301d402493b6845717fcab0802f09aa0e1c00d83dd074a08720f9c0750baa49ac1ff83f083db4f4422e41d7a7a2298a0e0c4371da1013600181c1013601340cb40dd8dfe006c01780c100ba04fc24c8336809b0704116822b043e03748358003009a44cc20284ab227e3b241fd83d7086e571489c404d81360e1c0eb8ec907aa0f6489c913f1e6a013460d845f0c0244520ebc0c3040a44fc4cc83d32271019607b899900c90706116822b043e0374835800303e64f4481a81ed03ae44cc20280f7227e070476441d7a06a4f440eb8ec907aa0f6489c913f04533b4422e41d7870e08ecace913903ae0f4c3b3913f0f7a10240b98d69229a12547aa41f3870e09241628ec903e644cc20281c1227d07ce2d2807507aa0f6489c913f22925714af882291eaa115460d81f2858b00bc102928484470fec29441f385564452024c0750452057402482c4823f069c51c40dd8456000c1c3801b01ba172c11185ff0ebe16443108623089e4abc8f693d10822063c0c3823907160b2c22385a3023e07b422181f2889f188c310859100ea1d7c2ff85cb070e006c12485a508ce0b2c1b6831f0472063405682290afd106688b82b71e71088e0018223013616446348196873715348a042238456000c20885f727a2102c0f4806d04ae028c8b28a6303e744dc76383d5225d07a60b5819780da095a0b5c0a314a1042e362836c820f10040b540dd8456087c208906300064b4c205882107b20f4c753959d20c9000e0cb810b01ba07cc0018221045e3e6c03e942700ea0854802856d0aca174c2dc82071d2e07a43b582231fee00dc207840501124774077901926461ca41eb8fff202a0f24a4f84d91a4e3bd480881072039088e2b685650b72081c74b83d507b23ffc804844f202907a6001822f03e6042c06e82211f36509c2b685652d4616e41038e9700ea085403e819703d23fdc01b840f080a01ac8ee80ef203204dc0578729202a527c693816f203a061c356841883d315b41ea83d91ffe40240f490148007042c0f981970c1a03747f482231f1601f4a138075042a3f7c2df856d0aca16e41038e8f07361dac27e8fdb006e103c20291d51fce3f8424283d71fba3f941e48d27094213447f58fe30b0a1aa427d85df0006201227ec56d07aa0f647ee8fe11fca113e1e4862509ba06c21cdc10b01ba07cc7f482231f16509c2b685652d4616e41038e8f00ea085403e819707363f6c01b840f080a01ac0778fe71fc204dc39480af1fca527c693816f1fd6061c3548419a3c614ec541439b8ada0f541ec8fdd1fc23f940f4c62503d206c20f9c19702160374311942b082220840f9839b044210642a743ed80360fb220cc20713320f4c7c7439b82161044a1581f3032e188c410839b07b23a3a1cdc10b285610440f981970c46208406e8207133215520cbc10b01ba10642c8839b032e10440f9844f081613f441082210a9d13f608580dd08320e6c2278e8f0b22065c20881f308161a82227c591040e55542db924d1881065e0cb924d29cd10660858419044208bc1ce8f9a8833042c7f48223073a3e2a1cdc0dd1036081c085859107360884a1584111d0e07cc1ea8c631f1d0e6e2c880dd1036081c0858e8f285610440f983d518c63f7213ec36d05950526110822f1f35041e0a486ad020d085e2a984fc83e73f6c1108f8c82170374115821f045a042c0f9906b284e15b42b285b90b66081c22d822b045a3b2489f83d92266452401b949f1a4e3fba0f9c10b0b2207cc9c4924d0bd107ce10f822b01ba50ac208906303e6081c75383d907aa419c83285a31bc107ce115810b2856087c20890631036188c41083d907a617e4753410b845a087c11580dd021641aca1380750ada159410a85b90b66081c764856d038244fc2028625226606c41ea9149227207a626e8455079107061ec91492266527c01b8d271551042e10f822b01ba0704a15841108162084831810b040e0f6475341978b96085ca14801926ce065ca7341c1843e08ac06e8a051a62081c10181c11d4e10442bd906283831874a1485cb00f201ec1c5410b843e08b4115906b26ce042c9b88ea70bd6104c0fd80af143641a450a852713d9065e185806d07021cac2a48c7e821700bc9b3937123f5037606e839b00fa042c13e81f31d1e07a41048197080a3f6c0e0876b2b8a56621cec513284d065e0f981e904120e6c13e80dd1d1e)) (q (ReplayFast.packedGroup 6 0x64a07ec1e701fa13da08ec5f90c82047424c42c5880a09be46a95c684b7196c225825a83cf01b404080fd0d06000c28981e7070e026c3b692ff03ba077ca9585b30646164c137845f0a4509be341806d0eda077c2d985950a11079e2898219097903f604480fd040a081c5fd80458d0601b4289876d284e011432040fd80da1a1c04080870d06000c07e80c5017e10241fb81e704de1db497f82c503be143a0f3c4f92c7219e4285868f06e503f634384f900da1a0c00180ad01fe09bc3b692ff03a6077c101832b0b6616540ed837701fa1c4c97d40fd80060cf456587cd01fa183c0f340fd959603f207fc4f92c7219e429880ff06e5079e0f38ec48d0f021c04086830c0e0e7c2a785b30b2a159403680030a12031405f8687058a4bfa343c56518c1153e2d18f0c83630e0c0ce81b10a9d1a16769822d1d251a0e044800329e2022422d806d000619fe31986268cf715cc512822d0ceb460c1eb8ed68a1357fc11685088ce30224a1585db0bd60dd434a833a8cdb2c7407046698012113ca838d32889f00bcaeb8009089d199639492448cc7211c04b465d879617ba303c0c904be181a12dc43f168e096c60b465b9d06573a269c07f09a5194e54d8add158a2c443c58b188c9b2c440728b8a8c9704fc323c39f0325181e064825b12e917ee34d95ee84df000c19e826f0c0e096c2fd44db89ee136c27c46418c82417c10f8fd68c8308b4b03463d80d601d41b38214888f00bcaeb844681bb18ac06e859a8c77165c3ed85ee8a770db4a0642bb8a76113452f843f0a320aec5264517860e000c19e826d0a2d18e6952826d2cd918ce39483768c631b9c3188a4704ba2ff2318c27104be287a30cd5cb0c3118beafc827104be28ba316d659101e2c02314d5f304e2097c4eb46178c2e57cc072963e8c3328e412e8bf28c2f09c412f95d48c2b567c37a872b2d4a0b8c1ba861184fe025a303cc33167630bca898c3887b7012c0c9842f07b50f3e02583ce828b1024044808109f213dc266839f08de58e40a24601983e2cd46119513183915c600395d7090112f627b87e6865b000c19681930ae2420a0e7c32b0652073a0a2c5d500e60512137c003067a09bc12f8601097a3024a898c068c0b1bf419382e6839f073c1b1460184de097c59845fb80060cf4b0684bc8bf317ec11695fa89ab1b0c26a45d5818a02fc0c945d1895606722dbc26b2ca9156e2ad826904d6279a087c011021d16a67db8fd88aa7156c2a9965b0e9e2e7a2aad65b2c22000c1b3952b0c9215d43ed82890aa9108e1168fd708463d1a2bfc377000515ee2ad96110e9e154a2adc9d504e22aba2aac0032c2e0c3c7ec90f72af232122a9ca1504e22f7200ad2190029153e34a82ca821f001c087454d859219bc16542c3ac5e0b0c28c8ca68a4720dc29193a9202d086e2ba821a89b7136c2664529951e32d20f4cc4703d232b228eca772642291228bd5a50ab6145c28c8a7089fb06bc4ee446386f21332170d2ff0dee567a0d3ca5d088a29aa0b5c16b1dad03f61708b0b01fa2e3ca2f8cf881fb582c23181a70f5e2d3462e875701f9138606c927089ab1b340ce43efaa260fba268c32902b60dca255c6710cda0b2a24cd64d17dd123e053824908ba298c59144678ba20672227c7b3046a29421e6ca7f04de0f32211c29f21e90ffe27c84f709b610242664119847603241c3821106520b2c0c982c902310b8658882e119fd047e3e581492aea047c1ff956928ba041452b87950e9a37f203cc07904a5105e3b686ff0e0a017402f809b047603241c3917501820e4424c80d90c850ffe518827118910f361388a5487173f3c10f905a823f000c19e826d04de047a19bc33b06e90c6627084f685e7054c17982711a0a33fc1278b8e85e72a24540824f14010b1611d80c9070e086c1cf8329032508e62059232845f11541e64229a41213da111c08d002247cc1e64221893a1b6a0f4c2f715d1079e88c83d92245066e624825f17d106260c4819b018d075e5fd84f6838b2fd41798ac6808b01141e841c1803604fc19c4197963a2fb20b7c5ab0edd05260a4826f2b5505ae08e8f70829327741388aea81bb292c18382f704ba2fa2033c1d31a1a0c7c16d83cb05950116ac4826f097a097c022404d83a634340c983a506c5011617b8be88007000c026806701ba05249e88045045e05bc0b58e8e82df000c026806701ba0524022822f080a3f6c9e883d504523f72022c00302924f44033804501ba01340b78e9702d705ac8f6845c82df000c026804500ce037420281491fee4f441ea82291ffd0526033804502920374202804d00060e1c1248049066e05bc7f48fdb00560b1474783d506323f740e284232b8a3f8c7ef8417091e1fe43da87c129a256420b7c04500060e1c06e81490492012419b8067080a01341178ff7058a3a5c1ea8fff2b8a115460d82a71fad0376001809b01ba065a099c1e7026a0e940c940dd80ce030c02681331d1e10147ed83d501b904ce03380c3008a01341178e97080a3fdc1ea8a851ffd03765428fdc80cf000c0f4813300ce4f4406e8a6302d647b2087c01309a903760018067026601140a4807501364abcb2e8257021e181c06e85b680cf04cc0178066826707a409981c102de075c00141e9808a0134ab741c18006210c099c13302df011402680030382) (q (ReplayFast.packedGroup 6 0x189406441e1837255320bfc36f061a0c8c3a0404780da003c0018047026329443348043007a03dc2028438808f01b4023872d0c4e10141c080030262058c0b68167249e0d9caa68239292a0c2c84184bd083a13e426684d9082d04c600780032af2011c0bf8003001e0014036872d0c4e10241fb81310b5e10141c085b106ea08e426d81b082ff003c03680470e5a189c2d780c9058904c639683810b6216bc24e86d506d20db4a4a80dd8bae0b2a064d1f302fe088a055c5b10b5e1bf424e81b106e5011e0238625087a003c2d885af0c5602ac2fc8057001e18ac2cd806d000a000c19e8639097a1c7caee95bd0fe61fbc51088230f32590c51883850ce606c40ce8a3f09e608349908a528157189421e806d001e000c195935b00ea52540ce95070646197c007862b0b3618e40d795bf05d2037411480fc80e30d8c1044047801e01b431387290df61bd461485b10b5e000c53380ab02521f9c25e85f909f20f641eb80c9032a0ddc045804711e204c47f6404780e2541c0ca818f14ce001402383db0046175c33682cb050a0dc2064c00506ee056c04580830c8d02ae001800f14ce001403a9427292a01f426895070aea0c8c05581950afe05b432a852309f213dc33680c911e21052064c14f078e13640118037099902ae00194950646509c2ba800f00ea541c268807d14ce01b48f1814f144d02160fd8280801f000c007808501560324036956101360e1c036830f04ae4bfc16c83c082e30d24189416b8b221972055c171011202ac042800f00060324099c30f010e02042f583750b224aac18492a10a5a0e9430240c981920212055c45b015601b43f640c9801e0c4a042c085001e171a042c0c901360e1c0078341000607840b581b700fe056c042813304ae4abcb6041338b4a120409941e1813616445d592a104ad05ae064800302d605c600785ba82d7116c068c633240d0326007881b08b6020404380ab0c4250ac27f82170f8e1644007881b06824aac950843f0b42126c0b8838a815701b4007881b08b6096a007c0030156059c01a800f00da06ec1c083e901a203241cb819f2d52063c0ca80bf013a007c0b581e0843b2c44882871f162d078600181672d5203540cc80f907d2144c0229165284e12f427584f124be12ec37e86d5066d05ae33887ec8193020400781bb2a9a16d40018381008a144cacf86f5015600d40b380d1019e032410440d183760e0404d819e8193000c1f48167006a509c25e92090191033e05e80cf072103261cf8363295a034434091d309e102ae055800303c20324103816a8157022405541458b16163c5cd901c8157003c064800301560dd40f0821d072e06ec1c085b504be101413c8087028909e62c986bf06fd097e00781e10b6a000c064839700da0c2c1c080ab083a087410381bb015a2164063866d010e025a055c00f019201b4001839707020da405582398b260db432a40ab815602fc202800f03c216d4064806d04061db410e839d00060e5c0dd8381010e0204204832d04bd02ae00780c9061601b4101876d03c208741ce84bd0932081c2fc81bb070202b442c80c7164601ccaa1809922ca2b0404784f90b6a144c001833d010e19e404b83f1163a070c070859504f202ac506864d0e3e4412055c0ab023603942308b7107b20f5c1be8355170a4554281915282a3132c2718150843b420c0f0806d0192080c3b6839c83c30224001800f01920e5c036838104720dd410e81e108221b3c36986c104bf136c0ce42398192081c00781bb0b5e01b4001839707020da410e84f702c2188c29d885917460ea431185db03965b9a10ec00f0192081c0dd85af070207843118ba3082223920f0c00f00da058622d87ec8193003c03681bb0006553406482e10eda077c0b083670a1e54aa0b0c00f0376032404d838100060b840a683750652064c3f2806d0eda087491984050472077cab086e3010e115c1cf814f09ee09ba064c00f037655341c0800302c2017405e8513008a509c25e85b509a6003c0dd954d02c202f4289942700060e04022849901862c8c064814d06e90326102800f000606ecaa68381008a12f45fd864100be567c379958704be183c064864b027e0aac15780190676276c80e41618112003c0a6800306ea000c0078161041216940dd954d0702078420285b309ee159c2c9845f022e4824b1585d488bf000c1b194ad064a105a0f0c0030376117a0b0c2090b4a5b94007959f0e2605340dd954d000605ac07e816108d202fc29881e1010e0204260804c8a631014001800f037655340b58209295a09ba234c003001e06ec104845f870202b442c80c706c6021c30a41618ca6117c12f8ac31592058455b4461965a097c5a6445f8ca6097c546441795ea169c1ea8da886c716941b143d1811253c210fce93043e3aa212dc0030cca189a0cdc36d06f2132a022c5911d36310436586c106fd003e02285910d06181c001819b070e026c3f185ef0d961b3c360835d001e117c1028416833701142c8868300060f4422f80510186491436586c10cb6000c19e806d2b0216cc1bf84610b460e140cd8d0704b656f222fc683008a05ac001423da0f6087c803416b8b2216cc620840b0d961b040c4837e81fb08f4116816b22510116341860701fa0814103804503cf02041c880bd01820e1423c93f708d2) (ReplayFast.packedGroup 6 0x18ac472805b2a0e0044684916480b7004c311942b047a004c007841302ea18e42cd84110b5e18743108591000a113420085eb04ea0db41bc819b09c6170c28b8a4e80a706548f48256804b01ecae04013804a16ec02d8085004a004c036805304a6000c1ca800f070215c42d28d8925a64594ab080692a0e0d2420292e7082d023e02b8a1880a7000c02d808500da004cab0838100a600941e0879d09ed0216001800f00da004cab0950700b60094034808504aa04740c3954d0ab50216012805300b6004c04285a50006003c03695612a0e0cac047855b2c221664064408f87021cb41a4819d080a4b9c1ff408580da003c12b8253030e0654aa683a30ab6584437a872b05ca596c2aa8b9f0aa6585c135824f2ca9004e02d8381004a003c0018091072a55e400985712629004e007802500a601a4036936700b61cb43138f0b284e17e4042808f00ae02441078ba10006126408d839505d210f41c084f7142a56fc32f8667033a281c3a081172c560c9c807838d00e6064c6c08013085202a2048c00f004a014c0348f0b284e17e45d080030c8213dc0ff808f023a015c17b83e92412281a047c00f154209744ea405b804a0c4c001800f004a014c034806d140a5584a838091023a3c2ca95832304520094048800f00060cf45d282bd00ae016c4088a0b0686281a029c02500a6023c3f38599001e58442ad8003019354ac1b38369173e596c2bd874f0b6d023e064805300da5584001808f072a0e04012800f01fa15c40b783bf0fcd03f6012806d0006023c02983970c4e1014064800f07020e5422393d11da209ba064c0251e16027ea1387e680a7000c0078025140a0e1c0369561016620ac04f800f004a3c2c0018a05070e01b4ab080b31056023c8f693d121e63b540ca8ed100a609ba059c7b3088d0246048826d04d22a92048c00f13ba099c4ea408f801e01b404780250b7601a4048872d0746061c0dc82570b4a05fa048c025001e01a42dd806d011e55840018091013f169495082170b2a058c0ad82228123009478585bb00da023c00191ed21e63b540ca832305be2e94232408f804a003c9b38a050e5a0e8c31381b900d2101410685a304dd014e0028595008f011c186404986460a242ba952a808f084419184ab05cd0096001800f009201b4012820304ae028c0ca825327a2081c17480470a26459422e8a6300a657d401b868480a7003c3e583cd029206bc34285732b7e165401b91d50cbe23c2012c049070e003c001844f0122011c007804900a61f94b0b82bd0c8208242d281d3071208ec0f580030a2613dc27c85b3011e57d424285830b2a0d9c1b4802504be0bcc33c83b90f7e1e04059809f00ae28dcab482768167003c001833d016609c410e409f8e3e003c416805707b228f412189f08123011c007804900a61f94b0b8464811f01b40248047001e144c247952b04a9014e0248387008e003c0018053089e0822029c00f03a6076c08f4049808e0124001800f1a620e042274049801e011c1c78d310006012418595790c32014c24c8617249e0d9c318862e80a7000c0079579071e34c4a1394950aca15d41b383690caa185c31786492e0901260078047071e0124001862900a6190408e82f707d208a430c4053801e18a41c78d31000618f4a139495006a15942ba836706d2185c31786550c920c0c7a44049801e011c314800f000603f4a8380752105011e02380490006003c1c3844e8093011c1c3806d0b6216bc00180ff0fca0124174820323da43cc04f83c121e6003c1a493d123da1a8c047800300a610f43968005080a55e420483f70a22197c105838700da003c0028003067a09bc27b84db09ae191411c8211249e02440a9867d103e1e640598a4916124c8456d40b393c6274ca8989e4812302440d5805701661cec3a488232706048c33e80e5169d02460488a3b140204143ec9072812319f4413881f0fee1e64aee851c809301b4023838701fe55340c392d5001e000c048800b0fca1cb42d8832b033a00142d78349087a078460c8049030610241fb851102fe13dc26b8211076e510427c8485080a136c322865f019206841c4823b0c1a07ac140828500ae096c15e830305de319215ece8d045a3b1212dc0570cbe096c15e8559058a041417784271ecd0b165a7851b18bd0af63f987f50e921cf4059817d012651541778c52850b000c19e815304b62b4c56d82bd05e2108a140c00f2c2609dc261877f0f7a097c1ea8d691d19097e88c822d1f91096e38f929d28e105fe0369561042d04661b6846281ff011c1c385b10b5e03fc10191ed27a243cc0ca86a3023213dc27c817f080a12840e1417f89f213dc001832b00da05fc0b6955f298e096c0ce86250829096e27b8673061905fe0bf84f68233011c07f820327a216bc8f686a304de101433d40ff81fe16bc023820903b6096c0ee81191596190208cc00309ee003c533806d2ac20e1c002824901160ec207fc5af0b62011c10481db04b613dc0ee8003001e01b4ab09507067a046496a811d0c82063c0a98a4b141e03fc13683ef03d10466ab0808d0016299c19582490cfe189408c836e84b7000c0078a6700da558410b815b044610141fd843708ca12bc2b94223870e000c13785091da24eac31280a725a6064c19584e70339085e007808d006e0836007826f0a12))))) (q (q (q (ReplayFast.packedGroup 6 0x3a720dbc551059506d64438bbe83630e6c7f0418989ee13e42528d8082670adc789412d86da526207fc68f033903a637f86da81a30c6c1bb40cf83fa07bc7504067a8f211fc2fd40139d9e0794a3b83c8801f03442f580d10006188c007841117320344099800f019e50ac0098623031202b49c485a317460fb40db8066819f18842c88623255e16941ee40138266000c0078eb101a2104485786230025003e06881332712003c06792f3025a03a495585a12a3e00fc1398ba5062203fa074c0d10822188c0998003215e42cc074857901a1033e060813301a250ac06792ae83433d4487d829f1fc904ee19c813b0a920cd20bfc2ff05f20c045764133811203440bf86212b3e003c099417f811205fa0cdc383032505fe1bb85eb01a105de001901f1ef505be3a084f6825f58ac17340d1801e116c068812f000604a408f83d707b215a496880aa825f0344007845b02520194055800307a626642b440ab800602aa068c00f1e16116ca138349255e4a842ca812f2afa0344001816f02ee0f648578fa50462431a0bbc0031d123aec1188eb082df000c9c7406780ce0b3a0b0c5d30339054e84d8fa1046242aa0a4c31303ad04c655282fd1561048e559830317cd02ae05590c6823f000c5e54117800615a45c980ab07aa2f1a048c0031b66376c1138d6680cf0d641b2834d18e1016e39486d680270f64859400f80ce188c02d8203255e50ac00780130822047407e85af015a0fb40c486212712006c0018505173206dc5ce8b3309ee137421f81b5093a13fc5af835b06b22dca033c05b04064abc009800f2712000c54c96a300fa1dac22d86270e52019c04480c880cf42cc7d18eb107ae42c48b2800707b242bc85a8d27293e024202dc013001e006c10485b10b5e045c31184110c4218741ee8859023e019c2f1805a823f000ca568b98823b000c08dd0b302363ac208bc0130b5e0824007845b0006045c54c80750496189c394811d07f61dacae2811f1d123e9c1eb8faa823f000c1188ebb21b20f5c867411d83a634349c480030a0a06dc0644117a1663ac408b811b87b242ba08bc3fb0ed657141eb90b0820f43941188fae820b3a247d383d51f49033e11585808027003c00d8207040a079c0098205255e50ac103845b001e033c07f9389159503fe0018fa1044a40f207ec0031f56089482240cf8822000c85990af019e5674074c3d32161033e2bc920a802708149578207001e4e240018a990026084c85340c986a60d7c1b08b6881673e8c048d0bb056e3c52007c091000616bc22d8189001e104404485eb06ee06ec282400f8122116c42c80ad0b62003c6148087011202cc1ba8377067606ec3f681cb0cc6031a059c72908b2189c25e841f0e0a4cbcb6683b518a25192055c003170d0246048820703aa0f42054d0d721860f4c8664091840e003c979812d010a07542b084bc810b000c330400f801e50ac957820303aa003ca1592af040a077c6f0957d29e1016e171805b0dea1c148e2400f801e4abc101800f255e0754102845b240e55f4319400f801e5a8c0b0400fa92a0c8cb51800f040e080c22d88590c4e1bd49b640478182033a007c1c9000601d4a4a8323001e0814009839127ee2b2c853400fa92a0c8c194935b0b5e16c4104800f0dea1ca4312837710b206dc17183628027017c0e4935b00ea525406080bd0aed003ea5581c92d4652541948627036203142ea82dd039d000e02380130006003c1c08044801f011c009800f000634c41c3804480c359ec0ca91e280b712ac1714047808e016c00986210b22000c95592a10b4202140bb40478006003c009861d00b65584a838411070e011c209862109f20464009800f000a176a02dc003001e004c023805b01220e040308003001e004c023805b01221004a15841114c2004c30e8623001e087c219844304d209640748a28812355e420984f90822187431080050bb600061c0800106da133202dc013001e1044001805b2af234ca02dc00f140a16bc009942b008e18743118003015202ac02d80911a12541a055c00f140a011c00986230c42000ca1584f70c72187409884110b5e16442ec8005015610042f5827508660aec27982c88157004c311821e815316bc30e8621000a060c0b180ab0bd609d41b9831f0675024620885af082618743108591000a13e427b84dd09b20f2c13e84cc810b0cac8794061805e01840594047808e003c009805388221874310862300d229cc47240478006003c00984010c46187420881312af2011c21b8090808f004c001800f0c3a04c4208862311ca000c0238053072a16bc00780130b2210041c0861d0c46001402d91e3031e06541e780850596135c00084ec810b178c009405b829e576c8b240538006003c009861d008e04c420885af0702188c20986210b22001419e83a303c2060c0c3840104ea14448f1800106da066c0a884e30c02238c12e8a5f14d629bca8989f8808f000c0078047002618745029561070e02cc208862311ca3b44053810725a5011e009800f000618742c8800500b60214101805300f2011c87940858006003c009805b0c3a04c42088623010a4b4c048ced111c90216001800f00261874098805b04125584a838387082216bc31186210b2200142e5832b05960b240cd93ab19e1016e001800f0026187409884110c46) (ReplayFast.packedGroup 6 0x71e364827880031cb4000404d838e01320c5c1830315069e5ec851b17bd01bea87806f034d0f361088c4b235d0d1e1838b58838b071460642fd803a5a9a15ac25700f2063c93a406f88a201ba137c26f07610aa61af8353068e2d4a079c0f301e2008a07ec0fd2165036e145828901b649b2126c24d0bcd084610883cd05520f8477242a985520a9c77b421185fa08447ec82b51dc50f3615582a5055a3d5a1e4c3c911de4fd477843cb870a0b541e543c99ea2152c7f240df81be403a1e3ce7f07870adc74443c1a1a20f5c75e43bfa1be3c8c24890ea876f081c133415f894a2ea20acc15f02b208d21d9c00b22f50c9e16a832703390ec60508438850f0e0c14343af804602841ef437d86fa295a13ec27d1e410ea686889eb1d79004e3a08012874713141c9848284574b4c11595c50ac620fa0f8cfb5205207c475e404b82ba012a1cec4f517fe0c321bec37d14a90e6e35d86c506fd0e4e51184ce872342cc86d82b31f550e3e5f38bdf0a4e2caa1c6d219037d0e2e86090c909124312015c027005639f214dc2d1296d094614d81331f3d08ae96995c504563134128438985d60952198c2d305aa0cc40e8819286fb11142288a4c86f7112464541b19636149c54e40a1814214d20bfc1b129be05fa00ec6f70039055637a815482ff05fc4f7437386ba49221b3c3af0db10d8e9f38c4b0c7e510a198c19306620bda1b0c3a505cd0d6e14482a285c31bd417040fb87ea03ea170c6fd0e0a074a09dc13b05125b7420e413b867204ec0c796dd05e505fe0bf89f2853b0b841ad829d13e90d6e8868299202d0b868a590fb05423f920cdc19b051506c60d882e120160ad477643558366504a1a8cbf9198e0b2a1a7c71f25361c7c33b414f8852053a164c2c925cd0d0ea13823a86833ac485783d52161088639482208677002c9ee433581a60e32110c00f000a0882195c32b0c4d0cb624e920e865342ec85c86a9216d0c6e08a83288623015c54b41238412048a086c10d0ff1048e188805909ee2fec091431180060c6c3118310865747c4aac4329814a290a18dc209063505869ad81612a550c6e7858003010a509c9e88ed117290c4684e8eaf07b2428a184ca1306060bec65642778d220dba025c0f102ae012c011412384ee048a086c7b902190c063278651059507ee2a782cb09ae07ea17cc595291d0bce06b828a85e3168c21d4275a3620bcc17c90ba824b429c0928f20837310e405293148303021c2b54021830206e40108e8484bb0d74165422f801e52bc11740df8c36037a0fbc0031d4907361f384148247048c55882f11545048e1818274819f148453b4059839a033c00180590a2a0c5c09883290b76003c1958ab1155a275438f844d28e21fd439e832d02461adc545835f175a05ec11941cd839a033e0678059062e04c42dd83350e5a2ac41788aa3001e0014785820f259a164c1da86bd04b9033e02c8301019e0c4410786d12599073618b8059039a0c242de83291de207dca7d84a9097e3e04ae3831b27550cd6007800306563ae218dd1fd238613a427585ab2c01016602c85bb041e164c96685b90e5205d41ae86bb0635033e19d8335019d0cee74a81f71f020cd62c9929686371afc083405980b20c5a180d05d25422d6a02cc30106360b3c02c431b859e0ca41958ab10b760cb42f5812286030b3c18d805985fe0c04194805913d10c6e167831b02620cf4194832b13aa2ac4556844d0e861fc491a85bb065a048c90786b70d1e2a2c9208aaa865b000c2e2432b8606023a194ced9055a3a52192c2971f3d0c7604d85e686370c2418bc003214d0c463098130861320947f282a9202d0bf620c8fc685f30ab47d142f781ae0a320a9c00302a50bce8d8909a84ef0bfc180827685df152490c80d309910bb6229843285c72d141c9897919fd0b861598a9085bb111465142d985a60c940c942a386a20a8a167c00f0b7505de0bb902685931afc1ae42c582c6056c0c942bd870a035c9fb42698ac64afa0fcc2691dbd035e06b81f885770a2c0df42858c36403a136cf1904da4342140c9db0c6e066e06d80d703360a2213ec2b71f5d09de1768ad684eb0bfc1778ba682670ac414f908e8227044c09942739f423c4c14f908c81ff1cac07f42718b9a119a137c6f72579044e089855c84db0adc7d3426b9f520adc78d4269856a3ed20bfc29d05663efa099cfa1026642b2098c17f02620bec1818bbc84cf094c2dd425f9f56073e78e82b721b506fe0e781be84bb0e142e8425b8e0a1bfc321845284b3106c12b4253801e01a2127d0b521ce0ad4790424b8006155a123c0030ad1091610f85da8487520c280423d863a127211dc003153108ae19f83b2845306a48f542258d2e091a111c72b08f5087e0078004843b0e1c1bd421780064b12109c00317a5084615882b31e91041e001810721690596a4a807d062e059420a420d9e2e3e9414f909081bb003c00280dc841743247d282b71e2d005e226801683ff0b8cb5283a483fb13dc58e8d8083f70de427641e995ca07a20fcc0db03250686aa381a083eb0e7c27640dd876a03720f7c4c701b2320a027c39f09b2013a0f3c0d90785075eae285a317f60f220ead1652b3a4ca20e9c54d033901060e98d0d008202b424041cf81c609120dcc0211f423a340fa8f7c804300841a781fb03f2)) (q (ReplayFast.packedGroup 6 0x5740ab8005010603cc2408035009612d40b3937f04c612e4126813682e70e7c1ed413783ae05cc25c84b5082a05d40ae8157000a020c0798481006a012c0b3937f04c612ec25284f702be0c6c1cf81f314c613c409b866b02fd05ce0b98035003203d4041817382ea00149db80f302ae057424080350096541c0b984b9046e0936091815f26e20c3211bc005276e03cc0ba815702ba12040b984f706361172067c527019d07eeb4b82f10b6507e6194839907bd07d60b486dc82eb05d438181f50522000c0fc8ddc82eb527c0ba41f98542372a0face3f02e9079e2cb80c10735075e2c885e882d71c3437b87050c3a05aa09bc13706c60cca0d1c433049a10d2061c01f062502a618f80c280c31bd416a828680a7100402981750c46188430e8591001e001412285e306f202a4170806109d102a6200862300a616bc30e8c3b0822000c0544053801e014a030c5a3187601840fd41a180062e72010c5a50041067e2d1842c833712dc27c41998b764a84091418b80064262003c199007a001c0c5815d0469053e0b1814f058902ce059852503f1065e2c984b304c21b1c35e836d04b9016e614805a82fb003c950806980d2048a09fc6912c3104d61c58355026904be0eb8d80823b0e0c00182a91b9d042e01893f281870cc40cd40c18e52164c35d85e10c3a042c12e40b9a7a23b4205bc719062a05f405c409184ce016202fc05f0e46594202fcbdd0e3a2f7a02ec2690859011e04080bd001e16d4133805f00ba008c061812f09ee0e7c0cf8205040e2fec58e84f907c60244ace81c3032e030437a86fd0e12567c97d8193008e04fc08e4091801e16d4133805f00ba008c06181a1025e13dc1cf819f040a13e40448b1d27a229d49ce8593018208ec0488193008e04fc05b84cc8343003c07b8595013a29d2097c175001e16d4133805f00ba008c2898205040e02f40608047057a035c09782190fce01140d0419f801e3a6c0cf8b1d0a9d067e2da85130b223a6c26b8d5c825f003c1f1876d04b21bdcacf88ea823b4b341ad40e98dee03a2068c61f025903160ce82d50839027e1e284ee812f137c27b401383ca004a03fc0d3050d013e2a186dc803f013c007807f10b2022404b85910826100420880f903325aa41c9809f05fa08dc8b2801f001e144c27b84d7032d027e04b800f0089025e03f8089009e00d442c80ad2d5253bc04b809f03760e84aa186f503aa065c14e409f806a0224a778203061a1d0427b829c812f01fc42c80ad0406013c04480f9006a53bc04b9233244e003c28985e70fce06ecaa181d5006a53bcb54925f293e065c06886fd066d025e044837706de0c3429e8691252a0b9a03fc04f00cf00d404480bf018a067a027c067009e080c04080870816104442c801b001e144c74d85450b460f84472404f80ce080c1e48089010e020400d800f09f213dc616804f073e02b403f809f03760e8491395430dea025c0ea8196813f032408e407f8b2a12842d980738b46070a033c07f00ce0da4185800f07c60a2404f853d00e5027e101807f00ce0da400785132a56564c1cb804503460c2c0dd9529252a027c05688592a8603440ea8595093e2d54177409f801e16d40438081080a02fc22b804f03ce13e40fa80cb025d019e007804500fe0e5c185820301120dd40dd800f0a26019c20480ad10b2489c91995430bce0754207811680cf003c28985b50112021c0dd809f05e602b442c92272466550c04b85e70ffe0bbc666806685df0bbc29142f3817e115c1798522813f003c28985b5010e02040dd84f909ee0e7c33c804f015a489caa1809703aa0fc423784150b2a070a027c087009d01fe007804500fe21649228089010e0204101800f0b6a027c1f0879307ce1b34186836f07a201b4193852287cf54a420a876d00fa1f9a1f0c4f909ee14f4266846f09b2141a04fc00f0a26165420788b90b664a543b685a316aa027a03fd245010e080c00784090b6a0f8c28992952a521db4a13807e85e7003c024959305e50e961d2830c87bb1bb4adf42e785ce5ac40e4847886fb1b2c360837c831b0b440cd407b85a601ec0c9412f801e0bcc20b407389f2148a027c405018a02fc20484cf099a0364027406780e60dd420a83f100ce11dca3c404f817e0204011804f09ed03460dd839700e6550c1ee841480ff0c3403f818d025d01fe2ea82d3074a01fc06843998d5a0e6487643dfa1d21aac87543dd8346151c36a4277a2ca2ed20d3c1a71655074636386bd03a105160a2858884371b5413b86dc80f701ec197821b05ed0f6e26b84f087ab18dc06d42f381ae0bca1a2d49317690bce17996dd050d0bd628f82f483670d140d941ab868a0f540d58a5487ab0d140d98ae8816305f40584015a7ca00521e8cfaf21ce051c15b939b1e410a6614c8f10879f01b42398d308787076c9e8439d9cfe0f0c75e438d871a13321bec5e503a50b5e1ce84f5061a0b5c278437b86fa565c228837a86b70dc41ad41b3836613f2099cf1502663e8a070c005004603840464287850e15221c0d0d521d613ec87043558926121c87043478bca0c020dec39503790cfe5668ae0826b437c24690ea81c304d40704191868e15f20c5c19103150b0e001835484b30cfc12c40ff870203fa0fbc71b03ed09362e7824c84f31c641614165a8560592027c007009d) (q (ReplayFast.packedGroup 6 0x13c92780d3000602240d5830905c61ebc32281d9150202c4589413f8d921afc0ce40d38006029c394804f0b5e02240028315093a150c09f924f01a60c3406282f103e9034e0698089000a013c0ef80a70c9e19442d7831f0e520c542a1813f0402082411a8085214e056c0b191bb0632064a11ad24f15960bc416d81f589ee05b429c40d38112001402780a70b5e1ca418a8543027e080492783b7040a0ecca5c81f515960bc416f84f701a614e20fac16704e5077e053804f025a31e4027416d82ce041a0afc321041104ce001938c814f150c2cf804f0b261bfc37b8705014e078c18d40a78a86029c2cf804f0b261bdc3828089000a020c099815f082a09c4aac84310595057e2c9849e8267034422e40a7809e164c3f54079861a01c2037c23514a101b6099825105323b7a027c54300f2029c036804f07360224002924f0dba4a54a94806f1a62044a053c1f500f3029c03c8044814f01b4044924f00f234c4027827480f30e6c044800500020cb2036c543009e0e6c03c86f70c06057c036952b275d01b603c804f00da18242ff8089249e17c40d5845d14c60de485140798a860e6c03c80a702da08f4907416d80f217ac053415f8d22542203cc543009e0e6c9d881db252a05541b58078814f013c044924f014e0dac565851302be117453180032145057ea9592d28177077c9d5839f029d029e2a1839b0dba029c2b781df056a095c6258286814f150c74d86dc80df0cc4196404f8006013c1b5825d201e0b1412a816d2a52057c05d8089249e0a0c44f806f08ba403c0b68239014e10a4212829b09f20eaa037d00f0472097c037820b014e525420a842f07a6091a141d00f000a00dc1fd840504be298c05283af0866333426483bb061a13dc14183c50a260b2a12ec0bb04b90b16027815f01760e6c044924f058a0c3416983cf037d013e027825582be02ec1cd8089249e150c12a86cb020202cc1e7830c84ab02240af924f01760e9408086d90d221d7c12a80b2874b01140afc5eb0e520e6c0448005065a1274a6a40fd81060e9205dc0bb03e9034e01f93f88177150c05d85eb08220224069839b000a493c1868007077e0f8c23a815f27ca03cc1d1868f2799001e00393f88177034c01a815d0175034e00185eb0112059c20080d30816595c3af80fd14c610cc1dfc5eb0be90e6e1df81670736000c13a40d3806a2fdc9c080d305d650aa1dfc3610737493c18942d1837e0b4408943999e463ec415b90ea8717000c0594387801e0c6a1c2c6c106023a6a0fac16703e90c562c983150595053e0ad814e870757146c0437f8c6e52621bec4a309f10de6ac48b6303d10dce57f80e516f10d8e001836286db007c104434b8f5e1fdc1a5436389f2429a1b0c00302250d760078047003e16ea1adc0030d1904b6394812c86ab1b3c00d81e68543082402c4239877e08e478f84890239095603682551a6109ee2d4827b023a0a7c0c5427b854209ea11cc3bf0916125c870417582ea08e2110c1750441030e0ba80c283cf05d40f3415982ea05620a7c175029d065e0ba8196818305d4060433f82ea0df200fc175003d03160ba80c480f705d403d40a982ea02a216cc17505b103460ba80d080e305d4038432782ea0c9a19bc17506e5012e0ba804a827705d409d433582ea0cd2096c17502590b260ba82c885ef05d417b40d782ea035a199c17509c10b160ba82c484e305d413841ef82ea07ba0e9c17503a50cc60ba84d4838f05d40e3432982ea1752022c17500890c860ba8480863f05d4220431d82ea107205dc175017508fe0ba823e863705d41bf431582ea0db2180c17506b903660ba80d884c705d4131423582ea08d20cec1750339064e0ba819283c705d40078005241e078c1804261841e0982182d165022d0bfe615844b07b907fe1af8a3482f3039496f81790f91002e005827f03fd0916944824500f903761fb80dc834750d403e81a2837317f4a1a81b885cf000c78a4039807253ba058c0570e9a1cfc0588dfc83ab17f41738b02817b003c05e8513063902f605e811f017e04a404e818703aa0f5c1234177800605da0c8c191067e2bda17ec3f3087505d600181751a6e0bf46e68ddd056e359a17ecdcb053e359a031c04700c508e6312861f04710bce0078aae85e30e1433981e2844318dc0e5859308821952033c17500cd001e0ba80068403000411040618e0a01820d9c3690401027e337809e835706cc0d541c9801e0722046c035011a05740ba847c84f3113413c42e3a44a0b8a025c03500950b2636482c885c30b8453942ef85fe0c12128c33d04a10b9e2d18c3a85c3000431341f38b2a07cc07b83f303f50af61b0830e8393011c15e81c928550af62fb942b17561db20e4c3870392007c2c88c6a839318ec0e48d6103cd0aa61b0830c84b3026c12c42918b4600049554233889a5224119428788260402126c53f020109169e885ad286907ce22a80f6826f0a4c0c5411d80063c9a08cc56f001e0014255947706420a32000c41300a613e412285eb026e1874310841103e6000408c8377023907ce029800f02fd04de12281f30c42187402981370822093212ec003037d04de0078136849b34cc08c423789ae13da0f9c4f900a505fe01a87d5026f12ec252800502ea00d40b38083009604dc61885e50bda05cc27b413782ea) (ReplayFast.packedGroup 6 0x129c1918049042a47f405d80a3068900a60048001001e026a004c029005605d4028800880570024049802b005a029c01485af001e0014306869f0e52014430f80d1062a12142df810c801300ac01480370002003c03c829f0556002410080c100064232004c02b00f20aac14f80770052024c00485b102ea545417a83d91d7d01e60158077005216c4042951500f102160158077005200dc000800f0402030403cc0031e260a4c788402b80ee00a42d8802b00063e8476f8295054e3e7c0428fa2805700a401580990c3e0142015c0090006024c03b802b1dbe00a403c8f9f014e161c01b8fb1092a0ee43da87d109463eb4a718fa907ee02ba042c0852a29029e03b8029000201e400180a6815f014401440779c7e00a6014803700ee189430f8003018a13e40598113037e0e342668327201d01de0008093001201dc09483d9023d02a600190ed044e413203bc029000200dc20a807d0052000c00485b1173202e476180770225024e00080290126000c8634093800600040148fa50126003c0558231215e546403c820c81273e9400780ab046242bca8c820a80f300dc0068085040100de20480030052002401b8b98807f033427b403789f214f4000802909f2002401b853f23e21cb4ae480c9023500de27c800f22ca14fca574029806e00a4a4f819b00060e6201bc4b109f100a6000949f0052031c067803f080a00dc0498078813b1f4429740798c8a0274057858c806f16c424f84a10a2a0fec00084051852142c0078005019e191419680c700520c4400780050b62127c2508037293e10141fd8001288214540678645065a01e2049c029018e015c06786a90b621454000800f000a191419685af09ee02a457c8b1501261c7c0018232807f00fc00080cf0052527c30684f9090a10141fd80031e3a3c7c7928f1b0d5216142e084fb0bbe202c22682c0819f13e42028029018e12dc1fd80cf2bbe3ed2067c405096e031c014949f0002033c04e80af2329033e00085150b5e16c400780050942170c25b832d077a527c1168227209a01ac067944100f1031ea4f80090336031c0018ebc818f000c1e34029807e1454a4f85b1000216bc0078005018e13e425b832d005247cc25b8515001e001420283fb0006170c067c515001e035a014c001001e001428a80c709f212dc19683bd007e527c2d885af0e5a18941fd80030b86033c014807901af035c35490db0702297a06bc54104bd01e60418009001e00140ea8d1b086e0e7c166818f030e093405080e106e209fc03c40c7a93e066c00080c6819f033c53e851b1505031e001809d9e4a023687682b71f6500fe25084f88013005c103800f00120274528803f007a0234108403180624fe40ac80f480ef01dc062c00f02fe13e205ec17f0676469a054cb13163606c428c8351161901de03b80a9001e4eda054c0192d5201de0ae81570642003c002808301e601da04dc16d27721f9a03bc2f9040a000c5ce8abd1769014610185af000216741108c29001e00142c9816f061a1cb4a20834901de35cc27c84b703c6105403b81b706560004a1395f70475005e00780050b26191402883b72ace13e425984a30976026c000809d0402184c0178009281e04045dc81ab14a213dc8f6804317f62fc40e18173044a197c21e845502a6292c0f4834f038a4f6c00b82790a510276007806f805e0024aeb87b300dd026e6d683b70b2605f204cc12d0cad01ee470851307c6065a039c5930162026403986370d2253fc12c828d00324da411d4073870e1bd404d809900f6061404e86370cb2128c110807309ed02760588099020d026e03d8183030a0ca204cc07b030602c431b81cb0d8a1aec0e48339018901ee058800f0c6e026c03d86c50d760724054813b05aa0f2c305819c80f718dc058807b05020bdc169869103260cbc04c81c104cd0266058807b018e29ec027807b01ae0a0416981932d5218dc17b814305aa02f400781d10cb2067ca2c84f703dd01ee31b818f016201ec936828d201e538406d809d013202f432c853d098e45940fe407b8c6e026c058924d061a021c03d40bd8c6e026c058823b006e02f403d82808137096404d818c80f70b4c0e5823f0c2201ea054c1cb08a6027405440b181ba003c0e34085810a02c406e800f11c102166d2836906461b3c565830d0109037636780c181820c8c081837f0d921afc31b81cb0ca20ed418080dd0c4d040e2c994170ca21b2435f831a8183013c31b833b0519025600780050769013e02780950592493c04a8313018204c40a940c1812a013c04480050d761b14060833681fb3b7c792823105cd025602780950112034e00281e6818b108406240bb80ea52540ed956a814f425c7d9829f1e49025604a800301a6013c0ef86510a86029c0448005249e040c07e845d0106022c1fb80bb026608ec25e86c90d7e175c0e940bb87864f4436f830d159602ec0a9413381a6020c28982188207013c327865101120014927843d06f6020c08181a3009609148f1843702020dac16341038ca208ec3f3813f096e073411b40fd809e04a486b8133216612dc1b59396816313dc339813e812b02c400180d3009e077c2a180a70112493c0d58645000a0254081843d2842298c6b1808b0cbe04fc11d810702a605fc25b830d01fa04041e18164812b299422680948163)))) (q (q (ReplayFast.packedGroup 6 0x1cac068808f0742000c27b84f9030e033c29e80b5003a0f1407d814081ef17b42f580f701a20014069830b0da60da4047800309ee13e4067810108a611b426693e704b503de07b84f9013d03de2f5804501ee12e404f40f78e56103411180d30616007418e82a281d3188c02140d3800610442dd862304ce0a445cc40c18b2a030204fc053011f03a40688003019e023c1fc84030109023e07480d1011e000c06785ed000a027c20383fd07c602a4176409f81d2034404780d301d20344047804f0006033c39585ed008a055400e83a1016a03fc0c2856f013e0e8c07c824e81d3023c2f58f830e560e1205ec303062d023e02981d680bf000408c4055955e2f7402f8055142e000c120405597ba0224594805517ca0bcc3a7808e80ab015407b8bba80ab0bcc5ee872705f605e40448b28805701541af82ef01ca00aa00cc00103ca006202dc0e90006003c02d8103017a00ea03ec00308222e6202dc10d0bd601f402d410380024dc418940e980a603a2077c001062503a6074823b015e509c01484050006046a074c23b015e509c000817080fb01f407780370002164c76180af01d20c4c394804f001e0e8418781850676040a077c7290b261af405140db8d7e028a03ec03706aa09a2018c3b30061002603e82b9001102d600d83668157003c57580e516cd02a62d180c481371684062409984f602d415680ee811700dc13485a10b3e04fa041c2030551012e02580890116102c04d404b811202a40278001008600d40b3815d02d202649bf801b0106012c53183b1034605ac11d40a98626059c04c801b0152020c02540a982ce05740b4809926fe006c01a826f01a2059c9b88a630085026604580352736059c02786570539022e27c808902fd00ee036800d0165008e01181dd04850096202808b01b6000c027810d004a045c1ae85bb03d601141f18c1b076e051408e80ab0152092c0bb95790676124c08f87b50eca11740df962b05160b4c15f8099007610a4123411d821a009408b835d183602bc22e93d1284d036e08680250d9a1b0caf5831a811710240868025008a045c001811d0e5e0dc406d830d022e0d74abc8163037e0b6413f832708561ffc04582ea823b0434012811706ba16ec1f18397061655e4001811d237e0cec15d411d80060a240df4117838e0172012c10d000200941648174804b101408680af076e047408b8025024e04340078405000602bc1db811d022e3b541919519037d049e0008249043a0e5418941178c4608ac08b40a981523ed208fc11f0156009c1dc411d823a188c08683b7080a049c08b80970b46053a093c623001e52bc22a8304823b02bca13410d823a043431180af0685047608680030c4610141db811b88aa3b445c9810504620d02086c40b047602bca13810d06ba306c0f6410d87c6046408692cc82330d540eb410d84760f8c60d80af021a164ca1393d104b21172086cc2d09f1042e023810a803300040dc400b8032002a019c03300c5040e2b18118816f113405b41018bda0cfa07ac3db09ed03be14b82af1dc102d608e818b052a09ea047cbdf011e03d41c78be7165603bc5f1800f143202d4161936102f6049c3f840ef81ea2f9c0478b2b089603ba07ac10101ea017c5f1808f165606a400181030a2a069c9838bc5088a0b742af85d90ff606cc3d893051779040e07a8be3011e2cac08181a51431040e08080f500be2f8c0478b2b0352040c3fd92b882071ec49828755177904060478b2b17620d3400180f517c604045de834b2845040607b8a19000603d402f810081ef03440a640f5801e28640478b2b00064d4c5e293910e7248d407a8bd906be490207ac00f1432023c595800326a62f149c8873d0f5a1ce491a85eb0e5206a434785370db60cf4a118bbd03662ec409580f50295023e0818be3001e2864226808f177a000c02780f717cd023e0818be3011e0782081c08914321c8c001810184822ac207bc357167902d607b800f08962f8a047cab1001e023c1748a1900060404558800f14322cac047800317be113405a873b0e721d2491a81fe82032f7c22680b7009e2f9a07bc44d143103d655880e5165503be1b281a90a4e17741ad86eb0b91038635490e2819f117406740938272024c1928fb481bb13dc18b40db84360dda050c0050142117206bc269006d034600783e306ba4b340e3924c819f298c02840438006014200bc0170b75002602180088143028417e40cd827a1f3a028c05121ad03262c98cae80a3033406790db097612dc78e80510191033e322825f0c8a09941f48390819b03347d581cf019a0fac13240cd819a38fc78e40cd8b263eac14f9417212503265cc8fab076e0aac85140c781f610e2062c59100ed03062d180768177169401b40b98b4a01da057c56d0aca01da053d65901f20b9a051c30100ed026619481bd0325024e156813680cb001401983b300c901e61fd84050b2a4b4403c40858b2a22e498985b280f3143421940658b2a019407b8001014229d203bc5b3000216e2037c21f0b6901462d180368093000c7894037885a0004973402d8606323a015c7470e9648d439e8216805300041334009807a10ea000c029000600ac00480010b6216bc7d78f21093e10142078c290b3a078c15b90e72a2a14e2015c0091f5e000410981070a720024007806f00ea) (ReplayFast.packedGroup 6 0x13e4008c00b00420094010800d0016101430f801100b610242678393006a01b41c440118042003400584050c4a187c0008003007e102422a84cf00220c3c0098bb480170084000830f0016008400c8081001a000c168400b80420004021800d0052000c077872d00760154005807b0c9207c200cc01900ca00041898020803300dc000802103ca00640018043001a00a4011800b11ca19d41e0840f01c100fe02d8020806f010c0008037036a015201bc00100f20682010c0030042048c2d28037007d008603f8001080a0eec021807700f2008402a407f999a000c091807f08aa13e4ae28bb480ff000c27c8b9c809b00d4a48401d801a0132008c01d06690026008800880cb008c1a4405f800603f201cc4c500721322022c0d30046001c02283e3018a026c054880300be1694001807d00fe065417283cc807b0a140664033806600f40f98064810301ac27c406f80de023a005c00b0a8101fe00580c68063002c018407d8016033a03dc00b283d01c600580a080cb002c032406d80165462035c00b02fd01a603780f280cf01bc1d7405980160cea02ac00b0885014e00593b8808f002c9e54041801603b2016c00b0759009e0059578803f01bc131401b801601aa007ca89001701f40168055008e007c00781bb029a567cb728089003601a402086f50302002c1ba400f801e009a016c02708e2003a013c04700aa0824036802d004e000c023805280af54ac2e7816080ab011c02c8005000600fe01f827480a70f64757404d800a0a8201dc02323e100b6001909c801f007c001800f0612015cac54027803e010a011c053000e000400282670006008ca4f81128047000c074843d01522e6200fc023003e000c21e80270a2a0d4c97840278076008c00f800300e210f40138b3d067a001436e40278076008c00f800300e201fc023843d001e2cf419e86dd033e2ed2011c023004e00b40264017802e0dca026c30906c500b60138023008e003c63c80c2804f009c0118047001a030a013c071004600ec184831701ba14f424280030d3e01fc02383f7215242ac84e8eaf2142009c3fc87bb0fd214ac27d90a509b22e5200fc067001e008c00f8cab08ae322c2f98ae9005a01540018047087a0c24656804910261914061401f800600ec011843d001e007c575845715c217cc027885316c500b6027803a803f013401d8023008e10f4007802d2b1632c44bc807b194a013c1d38b6701560a3c090802b19424eb42358457070604bc00f814880f700b401d8023001e32c44bc804f004610f400783a716ce02ac084402d88ae06bc21e80030046020403d802c810306bc21e800300460bfc03d8c8e809b06bc0018023087a003c0268457010601ee2f98b62809b32c4b488c488077000c011806701120ddc01d4023801e16ec023801f0126159c1048593004613e422b95c5009a01fc023806700f60542026c047003e567c37a96e5037602fc04380810d020cca011c047003e024c10496e5012a164c2b3856308e2567c37b81bb017e019c043808101b2008c026962b01310256049859300fe102403384cc803f003400f4093808e003c0688c6a80e3001c023859100e1023e05780c107b5020e0078191191a0bfc647407f859e01b400d407d801a0d7203dc003024901cea4f90e480e3003c657406d8b2a02e2034c0ad246201c200dc04700360db202ec45100a1015e225805080ab03945b2403f82260fa4049401b801a082200bc0eb01cd00360068005000e041a006c1170b260004189839701b6035a002c003000a00dc2d0837d002e00040cf800d0b265a5c21e803f14c5001600d837d002e00040cf800d000a01ec2c99697015e066c02f841508ba10ec0ca80f480370fdc02840178336006c00b85930b76066413082c900b5006e00b8593096e16ec0cc808b00b50036006800f008e0322006c00d001e001c2c9808b00360154043808100ae4df402e92970579017600d924d0105015e007805c801b01cc0064055801e067c2c984b324b2196490b8635249a0b5a014c02900020154394862705c2099c03e405580aa1bfc39495eb014501560148001041e015404a859504a6068202ac05309ca00a600780010052101402a802500d1015601484050002013c2d2803700060094133822f075204141568b9480531014027800f0052000ca57845504ed00ae580807f00aa015c5bd806d005629b203fccdd00da29b42268ce300ae2dec1af807f14b2326203fc057160203e431683032d2201fc024405799ba000c671804f19ca01b45368b0100ae0c0c05b407f8616315a036c06d1602034467184f9017901b60448b01193206b45bd806d19ca07dc3d787f704523372036cc9916f60d6403680031602337459e807f087e32ea03fc537260e0dbc053406d8006326466b808916f60d6466e851b25190076193807e800f034c00080d300be011420880b50006007400380b2803b027c0018b9d00da0074186406d800602cc0548188803b01b40478e3f003a075a036c045016a03dc531808f09f213dc04f8005000601b40d183c501f618ec059406d81a60c2c00180b3014a01b207dc347003903de04f8042814b0f5431d409f81a6081c05a83f50806117406982030b2200949e8809f1a6207ec054809b032a02942778344816b034c023805f003d007607b85ed0bd6)) (q (ReplayFast.packedGroup 4 0x8476f8293054a3c4405882e680430d84003c04f0006001c0108005001a016476f81bf00be089c0308f01272a0c8c39580568043013c00680208057013c8fa8021802a03e2007c04f001e013c010802b0e460902015c04f1a05008e00983fb00450006000802a80530004316402380020212010c0011a09006e15b800a802b008c010853d0036000c0df80130052132471680c1002900a600083bb077a14f40229529094213dc0148111022a025c0388066805301bc27b4025800202440238c6a8047008425c84ad0a7a013c0018039028d008629e8021152601ac26240218042008c06a92148047000c00c4021808a30b200dc5330036011436e401b8006009c29981bf007a0f9400940198032002c1058113073a0f64028802504f900661db81128017006486481130016081c75e83d900a20094873401980663af4202805107ae03041364013800201f2005c0010b7500167d990e50016004c25d90ed000a3aec15980312171004e0028ebb0216002a008c04b006a009c00d823a800b002c0028073218d00161ec90e500a23ecc00290ed055a0094855400b9e4a002c006808c801742ac79282ab1f65000600082670006002c202801908aa00447688bb48023002c010845507ee102400c8011080a00041878bb50196004c06f91fc8033) (q (ReplayFast.packedGroup 3 0x55c078815d00d2024400f815e8003005411d80750006001400c801700160044016815324ce07e4000800d02690006003800300023274183800e8033013400bc38b002b022c00180270032003600184050045002e029823a80032c142ee8000800f001c027800d002a00a402080030042005c00180e30036002c00a83f7081206fc7d2826b1f62037c9018fad013a1ed2010c04f00520104202801780ba005a006c003000e0084012800d1f4100960018007004a0084158800d2135009600180070042038c058800d04e5008614a82a705563e8c0588f9e800f013c003802101f200ac00a86510049008600380030092) (ReplayFast.packedGroup 1 0x45002a08ec000802f0006018c00980090c12043a000c00101760072000c015000600040598015047601d4005801100d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35175 : (runProg 6 (evenMask 217) (s35175,get4 s35175 0) p35175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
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
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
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
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h44 h70 h76 h82 h88 h90 h100 h102 h112 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35175 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3771,(R Z7264 u82 82),(R u1 Z4 1)⟩,⟨Z1004,(R Z4766 u124 124),Z1004,Z1004⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5456,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z2846 127),Z6448,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z4048,(R Z7479 u44 44),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1274,(R (R Z4899 u112 112) u124 124),Z1274,Z1274⟩,⟨Z2134,(R Z5700 u124 124),Z2134,Z2134⟩,⟨(R (R Z3097 u44 44) u52 52),Z6735,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z512,Z4328,Z7596,Z512⟩,⟨(R u26 Z1409 26),(R Z5039 u76 76),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2312,(R Z5870 u112 112),Z2312,Z2312⟩,⟨(R u127 Z3255 127),(R Z7068 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4624,(R Z7787 u44 44),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5179 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6202 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3551,(R (R Z7183 u44 44) u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7296,(R u65 Z32 65)⟩,⟨(R u22 Z1078 22),Z4802,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2002,Z5491,Z2002,Z2002⟩,⟨(R u116 Z2896 116),Z6536,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4106 u76 76) u112 112),(R Z7504 u88 88),(R u79 Z341 79)⟩,⟨(R u26 Z1297 26),(R Z4922 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2164,Z5740,Z2164,Z2164⟩,⟨Z3182,(R Z6774 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R Z588 u44 44),Z4368,(R Z7668 u44 44),(R Z588 u44 44)⟩,⟨Z1471,Z5062,Z1471,Z1471⟩,⟨Z2358,(R Z6012 u44 44),Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R (R Z7090 u44 44) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,Z4672,(R Z7848 u44 44),Z758⟩,⟨(R Z1656 u88 88),(R Z5220 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6231 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3595,(R (R Z7203 u82 82) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R Z7401 u88 88),(R u65 Z117 65)⟩,⟨Z1141,Z4842,Z1141,Z1141⟩,⟨(R u36 Z2036 36),(R Z5594 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2958 113),Z6599,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z390 70),Z4148,(R Z7525 u88 88),(R u70 Z390 70)⟩,⟨Z1343,(R Z4961 u76 76),Z1343,Z1343⟩,⟨Z2181,Z5827,Z2181,Z2181⟩,⟨Z3212,Z6817,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z659 79),Z4468,Z7717,(R u79 Z659 79)⟩,⟨(R u22 Z1502 22),Z5115,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2393,Z6128,Z2393,Z2393⟩,⟨Z3399,Z7112,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4716 u112 112) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z6332 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R (R Z7222 u44 44) u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4004,Z7433,(R Z188 u76 76)⟩,⟨Z1190,(R Z4879 u112 112),Z1190,Z1190⟩,⟨Z2084,Z5646,Z2084,Z2084⟩,⟨(R u63 Z3019 63),Z6667,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,Z4196,(R Z7556 u88 88),Z455⟩,⟨Z1389,(R Z5004 u76 76),Z1389,Z1389⟩,⟨Z2225,(R Z5849 u112 112),Z2225,Z2225⟩,⟨(R u63 Z3232 63),(R Z7040 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z710,Z4510,(R Z7749 u44 44),Z710⟩,⟨(R u26 (R u22 Z1518 22) 26),Z5141,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u49 Z2524 49),(R Z6170 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7144,Z3464,Z3464⟩⟩,⟨⟨Z951,(R Z4744 u76 76),Z951,Z951⟩,⟨(R Z1896 u38 38),(R Z5309 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,Z6402,Z2781,Z2781⟩,⟨Z3733,(R Z7241 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R Z7276 u82 82),(R u65 Z20 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4772,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 (R u70 Z1965 70) 102),(R Z5460 u112 112),(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R u127 Z2852 127),(R Z6476 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R Z4062 u76 76),Z7485,(R u102 (R u70 Z288 70) 102)⟩,⟨(R Z1283 u90 90),(R Z4903 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,Z5727,Z2142,Z2142⟩,⟨(R u63 Z3140 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4343,Z7608,(R u15 Z525 15)⟩,⟨Z1414,(R (R Z5047 u76 76) u112 112),Z1414,Z1414⟩,⟨Z2328,Z5951,Z2328,Z2328⟩,⟨(R u127 Z3259 127),Z7075,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4636 u112 112),Z7802,(R u79 Z745 79)⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u49 Z2548 49),(R Z6210 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z7190 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7319 u88 88),(R u1 Z43 1)⟩,⟨(R u22 Z1085 22),(R Z4809 u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2010,Z5496,Z2010,Z2010⟩,⟨Z2912,(R Z6552 u44 44),Z2912,Z2912⟩⟩,⟨⟨Z349,(R (R Z4114 u76 76) u124 124),(R Z7508 u88 88),Z349⟩,⟨(R u26 Z1301 26),(R Z4930 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2169,Z5746,Z2169,Z2169⟩,⟨Z3194,Z6786,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4428,(R Z7680 u44 44),Z618⟩,⟨Z1481,Z5070,Z1481,Z1481⟩,⟨Z2367,Z6027,Z2367,Z2367⟩,⟨(R u127 Z3292 127),Z7095,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4684,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5246,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6246,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R (R Z7207 u82 82) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3959 u112 112),(R Z7407 u88 88),(R u65 Z128 65)⟩,⟨Z1167,(R Z4847 u124 124),Z1167,Z1167⟩,⟨Z2040,Z5605,Z2040,Z2040⟩,⟨(R u26 Z2978 26),(R Z6611 u44 44),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4168,(R Z7530 u88 88),(R u1 Z411 1)⟩,⟨Z1363,(R Z4965 u76 76),Z1363,Z1363⟩,⟨Z2185,(R (R Z5833 u112 112) u124 124),Z2185,Z2185⟩,⟨Z3216,Z6837,Z3216,Z3216⟩⟩,⟨⟨Z690,Z4484,(R Z7725 u44 44),Z690⟩,⟨(R u26 Z1506 26),Z5122,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3434,Z7117,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4724 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1812 u100 100),(R Z5294 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),Z6348,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3684,(R Z7228 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4020,Z7440,(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1194 22),Z4884,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2109,(R Z5650 u124 124),Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z6675 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4228,(R Z7562 u88 88),(R u26 Z473 26)⟩,⟨Z1394,(R (R Z5008 u76 76) u112 112),Z1394,Z1394⟩,⟨Z2236,(R Z5853 u112 112),Z2236,Z2236⟩,⟨(R u63 Z3237 63),(R Z7044 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z715 70),Z4528,Z7755,(R u70 Z715 70)⟩,⟨Z1530,Z5147,Z1530,Z1530⟩,⟨(R u113 Z2528 113),(R Z6182 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3527,Z7157,Z3527,Z3527⟩⟩,⟨⟨Z969,(R (R Z4749 u76 76) u124 124),Z969,Z969⟩,⟨(R u102 Z1901 102),Z5432,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),Z6411,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3746,(R Z7246 u82 82),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R Z7281 u82 82),(R u65 Z24 65)⟩,⟨Z1064,Z4778,Z1064,Z1064⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5481,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R Z2880 u52 52),Z6504,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4078 u76 76),(R Z7491 u88 88),(R u15 Z308 15)⟩,⟨(R u26 Z1289 26),(R Z4910 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2146,Z5731,Z2146,Z2146⟩,⟨(R u127 Z3154 127),(R Z6756 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4352,Z7632,(R u79 Z551 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5051 u76 76) u112 112),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2345,Z5967,Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z7082 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4646,Z7817,(R u79 Z749 79)⟩,⟨Z1630,Z5191,Z1630,Z1630⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6215 u44 44) u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3575,(R Z7194 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,Z7344,(R u65 Z63 65)⟩,⟨(R u22 Z1094 22),Z4827,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2022,Z5502,Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z374 u6 6),Z4122,(R Z7513 u88 88),(R Z374 u6 6)⟩,⟨(R u26 Z1305 26),(R (R Z4935 u76 76) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2173,(R Z5750 u124 124),Z2173,Z2173⟩,⟨Z3198,(R Z6795 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z643,Z4448,(R Z7692 u44 44),Z643⟩,⟨Z1492,Z5091,Z1492,Z1492⟩,⟨(R u102 Z2379 102),Z6106,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3317,Z7100,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),Z4698,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5256 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2686 116),Z6292,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3619,(R (R Z7211 u82 82) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3980,Z7415,Z141⟩,⟨(R Z1176 u88 88),Z4853,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2050,Z5629,Z2050,Z2050⟩,⟨Z3008,Z6628,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u112 112),(R Z7538 u88 88),(R u65 Z437 65)⟩,⟨Z1369,(R Z4986 u76 76),Z1369,Z1369⟩,⟨Z2189,(R Z5839 u112 112),Z2189,Z2189⟩,⟨Z3222,(R Z6864 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R Z695 u6 6),Z4494,Z7732,(R Z695 u6 6)⟩,⟨Z1510,Z5126,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6150 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R Z7123 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R Z4732 u124 124),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1817,(R Z5299 u112 112),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6359 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,(R Z7232 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4032,Z7446,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u22 Z1198 22),Z4888,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2115,Z5662,Z2115,Z2115⟩,⟨(R u127 Z3062 127),(R Z6686 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z492,(R Z4246 u124 124),Z7571,Z492⟩,⟨(R u26 Z1398 26),(R Z5029 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2241,(R Z5860 u124 124),Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4538 u112 112),(R Z7762 u44 44),(R u15 Z726 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5169,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6190 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3533,(R Z7165 u44 44),Z3533,Z3533⟩⟩,⟨⟨Z973,Z4755,Z973,Z973⟩,⟨Z1923,(R Z5439 u112 112),Z1923,Z1923⟩,⟨Z2806,Z6424,Z2806,Z2806⟩,⟨Z3759,(R Z7251 u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7288 u82 82),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R Z4782 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1978,(R Z5486 u124 124),Z1978,Z1978⟩,⟨(R Z2884 u52 52),(R Z6516 u44 44),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4096 u76 76),(R Z7500 u88 88),(R u79 Z331 79)⟩,⟨(R u26 Z1293 26),(R (R Z4917 u76 76) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2156,Z5735,Z2156,Z2156⟩,⟨(R u127 Z3165 127),(R Z6763 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4360,Z7650,(R Z562 u76 76)⟩,⟨Z1464,(R Z5055 u76 76),Z1464,Z1464⟩,⟨Z2351,Z5995,Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R Z7086 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4658 u112 112),(R Z7836 u44 44),(R u79 Z753 79)⟩,⟨Z1648,Z5215,Z1648,Z1648⟩,⟨(R u113 Z2575 113),(R Z6226 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,(R Z7198 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,Z7368,(R u65 Z70 65)⟩,⟨(R u22 (R Z1101 u6 6) 22),Z4835,(R u22 (R Z1101 u6 6) 22),(R u22 (R Z1101 u6 6) 22)⟩,⟨Z2028,(R Z5506 u124 124),Z2028,Z2028⟩,⟨(R u113 Z2952 113),(R Z6584 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z378,Z4138,(R Z7520 u88 88),Z378⟩,⟨(R u26 Z1310 26),(R Z4955 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2177,(R Z5819 u112 112),Z2177,Z2177⟩,⟨Z3203,(R (R Z6801 u44 44) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z648 79),Z4458,Z7703,(R u79 Z648 79)⟩,⟨Z1497,(R Z5098 u112 112),Z1497,Z1497⟩,⟨(R u102 Z2383 102),Z6118,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3393,Z7107,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z787 79),Z4708,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1737 u38 38),(R Z5264 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6302,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨Z3635,(R Z7216 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3992,Z7423,(R u36 Z160 36)⟩,⟨(R u22 Z1183 22),(R Z4857 u124 124),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2066,Z5640,Z2066,Z2066⟩,⟨(R (R Z3015 u90 90) u124 124),Z6648,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4184 u124 124),(R Z7550 u88 88),(R u65 Z447 65)⟩,⟨Z1376,(R Z4995 u76 76),Z1376,Z1376⟩,⟨Z2217,(R Z5845 u124 124),Z2217,Z2217⟩,⟨Z3226,(R Z6877 u44 44),Z3226,Z3226⟩⟩,⟨⟨Z703,Z4502,Z7737,Z703⟩,⟨(R u22 Z1514 22),(R Z5134 u112 112),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2476 u44 44),Z6164,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3458,Z7128,Z3458,Z3458⟩⟩,⟨⟨Z941,(R Z4738 u76 76),Z941,Z941⟩,⟨(R u36 Z1831 36),(R Z5305 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2753,(R Z6388 u88 88),Z2753,Z2753⟩,⟨Z3716,(R Z7237 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4040,Z7467,(R u65 Z232 65)⟩,⟨Z1235,Z4895,Z1235,Z1235⟩,⟨Z2125,Z5688,Z2125,Z2125⟩,⟨(R Z3093 u52 52),Z6711,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4318,Z7581,(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1405 26),(R Z5035 u76 76),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R Z5866 u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3251 127),Z7055,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4546 u124 124),(R Z7777 u44 44),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5174 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6195 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3540,(R Z7173 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z981,Z4761,Z981,Z981⟩,⟨(R u102 Z1956 102),Z5443,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),Z6442,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3763,(R Z7256 u82 82),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R (R Z7267 u44 44) u82 82),(R u1 Z12 1)⟩,⟨(R u116 Z1005 116),Z4767,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u102 Z1962 102),Z5457,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2847 127),Z6454,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R Z4050 u76 76),(R Z7481 u44 44),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1277,(R Z4900 u112 112),Z1277,Z1277⟩,⟨Z2135,(R Z5702 u112 112),Z2135,Z2135⟩,⟨Z3124,Z6747,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z513 15),Z4338,Z7601,(R u15 Z513 15)⟩,⟨(R u26 Z1410 26),(R (R Z5040 u76 76) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2313,(R (R Z5871 u112 112) u124 124),Z2313,Z2313⟩,⟨(R u127 Z3256 127),Z7069,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4628,(R Z7789 u44 44),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5180,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z6203 u82 82),Z2541,Z2541⟩,⟨Z3559,(R Z7186 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7308 u88 88),(R u65 Z34 65)⟩,⟨(R u22 Z1080 22),Z4805,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2004,(R Z5492 u124 124),Z2004,Z2004⟩,⟨(R u116 Z2897 116),Z6544,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4108 u76 76) u112 112),(R Z7505 u88 88),(R u79 Z343 79)⟩,⟨(R u26 Z1298 26),(R Z4924 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2165,(R Z5743 u112 112),Z2165,Z2165⟩,⟨Z3185,Z6777,Z3185,Z3185⟩⟩,⟨⟨(R Z589 u44 44),Z4422,Z7671,(R Z589 u44 44)⟩,⟨Z1478,Z5065,Z1478,Z1478⟩,⟨Z2360,Z6015,Z2360,Z2360⟩,⟨(R u63 Z3272 63),(R Z7091 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4676,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),Z5221,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6232 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3596,(R (R Z7204 u82 82) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R Z7402 u88 88),(R u65 Z118 65)⟩,⟨Z1142,Z4844,Z1142,Z1142⟩,⟨(R u36 Z2037 36),Z5600,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2961,Z6600,Z2961,Z2961⟩⟩,⟨⟨(R u70 Z392 70),Z4158,(R (R Z7526 u44 44) u88 88),(R u70 Z392 70)⟩,⟨Z1355,(R (R Z4962 u76 76) u112 112),Z1355,Z1355⟩,⟨Z2182,(R Z5828 u112 112),Z2182,Z2182⟩,⟨Z3213,(R Z6824 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z660 79),Z4470,(R Z7718 u44 44),(R u79 Z660 79)⟩,⟨Z1503,Z5119,Z1503,Z1503⟩,⟨(R u102 Z2394 102),Z6131,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3412,(R Z7113 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4718 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),(R Z5288 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2707 49),Z6336,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R Z7225 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4006,Z7434,(R (R Z189 u76 76) u100 100)⟩,⟨Z1191,Z4880,Z1191,Z1191⟩,⟨Z2104,(R Z5647 u112 112),Z2104,Z2104⟩,⟨(R u63 Z3023 63),Z6668,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z459,Z4206,(R (R Z7557 u44 44) u88 88),Z459⟩,⟨Z1390,(R Z5005 u76 76),Z1390,Z1390⟩,⟨Z2229,(R Z5850 u124 124),Z2229,Z2229⟩,⟨(R u63 Z3233 63),(R Z7041 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 Z711 70),Z4512,Z7752,(R u70 Z711 70)⟩,⟨(R u26 Z1519 26),Z5143,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2525 113),(R Z6174 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R Z7147 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z965,(R Z4746 u76 76),Z965,Z965⟩,⟨Z1897,(R Z5310 u124 124),Z1897,Z1897⟩,⟨(R u102 Z2782 102),Z6406,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3735,(R Z7242 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R Z7277 u82 82),(R u65 Z21 65)⟩,⟨Z1023,Z4773,Z1023,Z1023⟩,⟨(R u102 (R u70 Z1966 70) 102),Z5461,(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨Z2855,Z6491,Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z4064 u76 76),Z7488,(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1285 u90 90),(R Z4904 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,(R Z5728 u112 112),Z2143,Z2143⟩,⟨(R u127 Z3151 127),(R Z6751 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4344,Z7617,(R u15 Z530 15)⟩,⟨Z1425,(R Z5048 u76 76),Z1425,Z1425⟩,⟨Z2342,Z5959,Z2342,Z2342⟩,⟨(R u127 Z3260 127),(R Z7077 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4638,Z7804,(R u79 Z746 79)⟩,⟨Z1617,(R Z5187 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2549 49),(R Z6211 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3569,(R Z7191 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7332,(R u1 Z44 1)⟩,⟨(R u22 Z1087 22),Z4810,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2013,(R Z5497 u124 124),Z2013,Z2013⟩,⟨(R u49 Z2914 49),Z6556,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z353,(R (R Z4116 u76 76) u124 124),(R Z7510 u88 88),Z353⟩,⟨(R u26 Z1302 26),(R Z4932 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2170,(R Z5747 u112 112),Z2170,Z2170⟩,⟨Z3195,Z6791,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4438,(R Z7681 u44 44),(R u15 Z621 15)⟩,⟨Z1482,(R Z5071 u124 124),Z1482,Z1482⟩,⟨(R Z2369 u38 38),(R Z6102 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3294 127),Z7096,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4692,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5251,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6276 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,(R (R Z7208 u82 82) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3974 u76 76),(R Z7409 u88 88),(R u65 Z129 65)⟩,⟨Z1168,Z4848,Z1168,Z1168⟩,⟨(R u36 Z2047 36),(R Z5606 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u26 Z2981 26),(R Z6612 u44 44),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4170,(R Z7532 u88 88),(R u1 Z415 1)⟩,⟨Z1364,(R Z4980 u76 76),Z1364,Z1364⟩,⟨Z2186,(R Z5834 u112 112),Z2186,Z2186⟩,⟨Z3218,Z6838,Z3218,Z3218⟩⟩,⟨⟨(R Z692 u6 6),Z4486,(R Z7726 u44 44),(R Z692 u6 6)⟩,⟨(R u26 Z1507 26),(R Z5123 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6140,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3436,Z7120,Z3436,Z3436⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4726,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1813 u100 100),Z5295,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),(R Z6350 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3686,(R Z7229 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4024,Z7442,(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1195 22),(R Z4885 u112 112),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2110,Z5655,Z2110,Z2110⟩,⟨(R u127 Z3056 127),(R Z6682 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4236,(R Z7563 u88 88),(R u26 Z475 26)⟩,⟨(R u26 Z1395 26),(R Z5009 u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2237,Z5856,Z2237,Z2237⟩,⟨(R u63 Z3238 63),(R Z7045 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,Z4532,Z7758,Z716⟩,⟨Z1536,Z5165,Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z6184 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3528,(R Z7158 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z970,(R Z4750 u76 76),Z970,Z970⟩,⟨(R u102 Z1905 102),Z5435,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),Z6412,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3747,(R Z7247 u82 82),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R (R Z7283 u44 44) u82 82),(R u65 Z25 65)⟩,⟨Z1069,Z4779,Z1069,Z1069⟩,⟨(R u102 (R u70 Z1970 70) 102),Z5483,(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R Z2881 u52 52),Z6508,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4080 u76 76),(R Z7494 u88 88),(R u15 Z309 15)⟩,⟨(R u26 Z1290 26),(R Z4913 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2153,Z5732,Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R Z6757 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4354 u112 112),(R Z7638 u44 44),(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z5052 u76 76) u112 112) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2347,Z5971,Z2347,Z2347⟩,⟨Z3264,(R Z7083 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R Z7825 u44 44),(R u79 Z750 79)⟩,⟨Z1631,(R Z5192 u124 124),Z1631,Z1631⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6216 u44 44) u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3577,(R Z7195 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7349,(R u65 Z65 65)⟩,⟨(R u22 (R Z1097 u6 6) 22),Z4831,(R u22 (R Z1097 u6 6) 22),(R u22 (R Z1097 u6 6) 22)⟩,⟨Z2024,(R Z5503 u112 112),Z2024,Z2024⟩,⟨(R u113 Z2943 113),Z6579,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u6 6),Z4124,(R Z7515 u88 88),(R Z375 u6 6)⟩,⟨(R u26 Z1306 26),(R Z4936 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2174,Z5751,Z2174,Z2174⟩,⟨Z3199,(R Z6796 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),Z4452,Z7695,(R u79 Z645 79)⟩,⟨Z1494,Z5094,Z1494,Z1494⟩,⟨Z2380,Z6110,Z2380,Z2380⟩,⟨Z3321,(R Z7102 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z767 15),Z4700,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5260,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R Z6294 u88 88),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3620,(R (R Z7213 u82 82) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z146,Z3982,Z7417,Z146⟩,⟨(R Z1177 u88 88),Z4854,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2054 u38 38),(R Z5630 u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3012 u124 124),Z6632,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4178,(R (R Z7541 u44 44) u88 88),(R u65 Z440 65)⟩,⟨Z1370,(R (R Z4987 u76 76) u112 112),Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z5842,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3223,Z6867,Z3223,Z3223⟩⟩,⟨⟨(R Z696 u6 6),Z4496,Z7733,(R Z696 u6 6)⟩,⟨(R u26 (R u22 Z1511 22) 26),Z5127,(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6151 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,Z7124,Z3452,Z3452⟩⟩,⟨⟨Z917,(R Z4733 u76 76),Z917,Z917⟩,⟨(R u36 Z1819 36),Z5300,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2744 113),(R Z6379 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3701,(R (R Z7233 u44 44) u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4034 u112 112),Z7451,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1201,(R Z4890 u112 112),Z1201,Z1201⟩,⟨Z2116,Z5680,Z2116,Z2116⟩,⟨(R u127 Z3063 127),(R Z6687 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z503,(R Z4248 u124 124),(R Z7573 u44 44),Z503⟩,⟨Z1400,(R (R Z5032 u76 76) u112 112),Z1400,Z1400⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5863 u112 112),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3248 127),(R Z7049 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4540 u112 112),Z7765,(R u15 Z727 15)⟩,⟨(R Z1550 u86 86),Z5171,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2533 113),(R Z6191 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3534,(R Z7166 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z975,Z4756,Z975,Z975⟩,⟨(R u102 Z1951 102),Z5440,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2814 63),(R Z6430 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3760,(R (R Z7252 u44 44) u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R Z7289 u82 82),(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),Z4783,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1980,Z5487,Z1980,Z1980⟩,⟨(R Z2885 u52 52),Z6528,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4098 u76 76),(R Z7501 u88 88),(R u79 Z334 79)⟩,⟨(R u26 Z1294 26),(R Z4918 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2159 u44 44),(R Z5736 u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3166 127),(R Z6765 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z576,(R Z4362 u124 124),(R Z7655 u44 44),Z576⟩,⟨Z1468,(R (R Z5056 u76 76) u124 124),Z1468,Z1468⟩,⟨Z2352,Z6007,Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R Z7087 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4660 u112 112),Z7839,(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),Z5217,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2609 49),(R Z6227 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3591,(R Z7200 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R Z7398 u88 88),(R u1 Z104 1)⟩,⟨Z1129,(R Z4836 u124 124),Z1129,Z1129⟩,⟨Z2029,Z5507,Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6588,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z379 u6 6),Z4140,(R Z7521 u88 88),(R Z379 u6 6)⟩,⟨(R u26 Z1311 26),(R Z4958 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2178,Z5820,Z2178,Z2178⟩,⟨Z3208,(R Z6804 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),Z4460,(R Z7707 u44 44),(R u79 Z656 79)⟩,⟨Z1499,Z5099,Z1499,Z1499⟩,⟨Z2384,Z6120,Z2384,Z2384⟩,⟨Z3394,Z7109,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z792 79),(R Z4710 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1755 102),Z5265,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6320,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨Z3637,(R Z7217 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3998,Z7427,(R u36 Z161 36)⟩,⟨(R u22 Z1184 22),Z4858,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u102 Z2072 102),(R Z5643 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3016 u90 90),Z6652,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4186,(R Z7551 u88 88),(R u65 Z449 65)⟩,⟨Z1382,(R (R Z4998 u76 76) u112 112),Z1382,Z1382⟩,⟨Z2218,Z5846,Z2218,Z2218⟩,⟨Z3227,(R Z7037 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u70 Z705 70),Z4504,Z7740,(R u70 Z705 70)⟩,⟨(R u22 Z1515 22),Z5135,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2477 u44 44),Z6166,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3460,(R Z7132 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z948,(R Z4739 u76 76),Z948,Z948⟩,⟨Z1871,Z5306,Z1871,Z1871⟩,⟨(R u22 Z2762 22),(R Z6394 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3718,(R Z7238 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4042 u124 124),(R Z7469 u44 44),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),(R Z4896 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2130,(R Z5689 u112 112),Z2130,Z2130⟩,⟨(R Z3094 u44 44),Z6712,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4320,(R Z7583 u44 44),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1406 26),(R Z5036 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2300,Z5867,Z2300,Z2300⟩,⟨(R u127 Z3252 127),Z7056,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4548 u124 124),Z7780,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5175,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6196 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,(R (R Z7174 u82 82) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z982,Z4763,Z982,Z982⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5450 u112 112),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z2837 127),Z6444,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3764,(R Z7258 u82 82),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R Z7270 u82 82),(R u1 Z18 1)⟩,⟨(R u116 Z1006 116),Z4769,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5458,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u127 Z2849 127),Z6472,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4052 u76 76),(R Z7482 u44 44),(R u70 Z284 70)⟩,⟨Z1280,(R Z4901 u124 124),Z1280,Z1280⟩,⟨Z2136,(R Z5705 u124 124),Z2136,Z2136⟩,⟨(R u63 Z3127 63),(R Z6748 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4340,Z7603,(R u15 Z518 15)⟩,⟨Z1412,(R Z5041 u76 76),Z1412,Z1412⟩,⟨Z2318,(R Z5872 u124 124),Z2318,Z2318⟩,⟨(R u127 Z3257 127),Z7070,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4632,Z7793,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6204 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3563,(R (R Z7188 u82 82) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R (R Z7315 u44 44) u88 88),Z35⟩,⟨(R u22 Z1081 22),Z4806,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2007,Z5493,Z2007,Z2007⟩,⟨(R u116 Z2902 116),Z6548,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4110 u76 76),(R Z7506 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1299 26),(R Z4926 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2166,Z5744,Z2166,Z2166⟩,⟨Z3186,(R Z6779 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R Z590 u44 44),Z4424,(R Z7673 u44 44),(R Z590 u44 44)⟩,⟨Z1479,Z5066,Z1479,Z1479⟩,⟨Z2361,Z6023,Z2361,Z2361⟩,⟨(R u63 Z3273 63),(R Z7093 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4678 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1659,Z5236,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6242,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3613,(R (R Z7205 u82 82) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R Z7404 u88 88),(R u65 Z126 65)⟩,⟨Z1153,(R Z4845 u112 112),Z1153,Z1153⟩,⟨Z2038,Z5603,Z2038,Z2038⟩,⟨Z2965,Z6604,Z2965,Z2965⟩⟩,⟨⟨(R u70 Z394 70),Z4160,(R Z7527 u88 88),(R u70 Z394 70)⟩,⟨Z1356,(R Z4963 u76 76),Z1356,Z1356⟩,⟨Z2183,Z5831,Z2183,Z2183⟩,⟨Z3214,Z6827,Z3214,Z3214⟩⟩,⟨⟨Z669,Z4472,Z7722,Z669⟩,⟨Z1504,Z5120,Z1504,Z1504⟩,⟨(R Z2397 u112 112),Z6132,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3432,Z7114,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4720 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R Z5290 u124 124),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3680,(R Z7226 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4008,Z7435,(R Z190 u100 100)⟩,⟨Z1192,(R Z4881 u124 124),Z1192,Z1192⟩,⟨Z2105,(R (R Z5648 u112 112) u124 124),Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z6671,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4208,(R (R Z7559 u44 44) u88 88),(R u26 Z471 26)⟩,⟨Z1392,(R Z5006 u76 76),Z1392,Z1392⟩,⟨Z2230,Z5851,Z2230,Z2230⟩,⟨(R u63 Z3234 63),(R Z7042 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u70 Z712 70),Z4522,Z7753,(R u70 Z712 70)⟩,⟨(R u22 Z1520 22),(R Z5144 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2526 113),(R Z6176 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,Z7151,Z3498,Z3498⟩⟩,⟨⟨Z966,(R (R Z4747 u76 76) u112 112),Z966,Z966⟩,⟨(R u102 Z1899 102),Z5311,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),Z6408,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3739,(R (R Z7243 u44 44) u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7278 u44 44) u82 82),(R u65 Z22 65)⟩,⟨(R u22 Z1025 22),Z4776,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u102 Z1967 102),(R Z5462 u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2859,Z6495,Z2859,Z2859⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4070 u76 76),(R Z7489 u88 88),(R (R u70 Z294 70) u86 86)⟩,⟨(R Z1286 u90 90),(R Z4906 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,Z5729,Z2144,Z2144⟩,⟨(R u127 Z3152 127),(R Z6752 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4348,(R Z7626 u44 44),(R u15 Z531 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5049 u76 76) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2343,(R Z5962 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3261 127),Z7080,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4640,Z7807,(R u79 Z747 79)⟩,⟨Z1627,(R Z5189 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2550 49),(R Z6212 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R Z7192 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7338 u44 44),(R u1 Z45 1)⟩,⟨(R u22 Z1089 22),(R Z4811 u124 124),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2015,(R Z5499 u112 112),Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6566,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z359,(R Z4118 u76 76),(R Z7511 u88 88),Z359⟩,⟨(R u26 Z1303 26),(R (R Z4933 u76 76) u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2171,(R (R Z5748 u112 112) u124 124),Z2171,Z2171⟩,⟨Z3196,(R Z6793 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4440,Z7687,(R u15 Z622 15)⟩,⟨Z1483,Z5089,Z1483,Z1483⟩,⟨(R Z2373 u38 38),(R Z6103 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3299 127),Z7097,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4694 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5254 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6290,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,(R (R Z7209 u82 82) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u76 76),(R Z7410 u88 88),(R u65 Z130 65)⟩,⟨Z1171,Z4851,Z1171,Z1171⟩,⟨(R u36 Z2048 36),Z5607,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u26 Z2984 26),Z6624,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4172,(R (R Z7534 u44 44) u88 88),(R u1 Z426 1)⟩,⟨Z1366,(R Z4983 u76 76),Z1366,Z1366⟩,⟨Z2187,(R Z5835 u124 124),Z2187,Z2187⟩,⟨Z3219,(R Z6843 u44 44),Z3219,Z3219⟩⟩,⟨⟨(R Z693 u6 6),Z4488,Z7728,(R Z693 u6 6)⟩,⟨(R u22 Z1508 22),Z5124,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6144,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3437,Z7121,Z3437,Z3437⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z4728,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨(R Z1814 u100 100),Z5297,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6354 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3688,(R Z7230 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,Z7443,(R u1 Z212 1)⟩,⟨(R u22 Z1196 22),Z4886,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2112,Z5656,Z2112,Z2112⟩,⟨(R u127 Z3057 127),(R Z6683 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4238 u112 112),(R Z7566 u88 88),(R u26 Z478 26)⟩,⟨(R u26 Z1396 26),(R (R Z5010 u76 76) u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2238,(R Z5857 u112 112),Z2238,Z2238⟩,⟨(R u63 Z3241 63),(R Z7046 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u70 Z717 70),Z4534,(R Z7759 u44 44),(R u70 Z717 70)⟩,⟨Z1542,Z5167,Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R Z6186 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3530,Z7162,Z3530,Z3530⟩⟩,⟨⟨Z971,Z4751,Z971,Z971⟩,⟨(R u102 Z1906 102),Z5436,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z6416,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3756,(R Z7248 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R (R Z7285 u44 44) u82 82),(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),(R Z4780 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1971 102),(R Z5484 u112 112),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2882 u52 52),Z6512,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4092 u76 76),(R (R Z7496 u44 44) u88 88),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),(R Z4914 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2154,Z5733,Z2154,Z2154⟩,⟨(R u127 Z3163 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4356 u112 112),Z7641,(R u79 Z556 79)⟩,⟨Z1447,(R (R Z5053 u76 76) u112 112),Z1447,Z1447⟩,⟨Z2348,(R Z5975 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R Z7084 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4652,Z7832,(R u79 Z751 79)⟩,⟨Z1644,Z5211,Z1644,Z1644⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6218 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3578,(R Z7196 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3876,Z7351,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u22 Z1098 22),Z4833,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2025,(R (R Z5504 u112 112) u124 124),Z2025,Z2025⟩,⟨(R u113 Z2946 113),(R Z6582 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z376 u6 6),Z4130,(R (R Z7517 u44 44) u88 88),(R Z376 u6 6)⟩,⟨(R u26 Z1307 26),(R Z4953 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2175,(R Z5752 u124 124),Z2175,Z2175⟩,⟨Z3200,(R Z6797 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R Z4454 u112 112),Z7696,(R u79 Z646 79)⟩,⟨Z1495,Z5095,Z1495,Z1495⟩,⟨Z2381,Z6112,Z2381,Z2381⟩,⟨Z3324,Z7105,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),(R Z4704 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5261,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6298,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3632,(R (R Z7214 u82 82) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,Z3984,Z7419,Z158⟩,⟨(R Z1179 u88 88),(R Z4855 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2059 102),(R Z5634 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6636 u44 44),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4180,(R Z7545 u88 88),(R u65 Z441 65)⟩,⟨Z1371,(R Z4988 u76 76),Z1371,Z1371⟩,⟨(R Z2212 u44 44),(R Z5843 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3224,(R Z6874 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R Z697 u6 6),(R Z4498 u112 112),Z7735,(R Z697 u6 6)⟩,⟨(R u26 Z1512 26),Z5130,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,Z7126,Z3454,Z3454⟩⟩,⟨⟨Z922,(R Z4734 u76 76),Z922,Z922⟩,⟨(R u36 Z1822 36),(R Z5301 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),(R (R Z6383 u44 44) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,(R Z7234 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4036 u112 112),Z7454,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1202,(R Z4892 u124 124),Z1202,Z1202⟩,⟨Z2121,Z5682,Z2121,Z2121⟩,⟨(R Z3068 u124 124),(R Z6688 u44 44),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4250,Z7576,(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,(R Z5033 u76 76),Z1401,Z1401⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R Z5864 u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u127 Z3249 127),(R Z7051 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4542,Z7768,(R u15 Z728 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5172,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),(R Z6192 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,Z7169,Z3536,Z3536⟩⟩,⟨⟨Z976,Z4757,Z976,Z976⟩,⟨(R u102 Z1953 102),(R Z5441 u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2815 63),(R Z6431 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3761,(R Z7253 u82 82),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7292 u82 82),(R u65 Z30 65)⟩,⟨Z1075,Z4800,Z1075,Z1075⟩,⟨Z1989,Z5489,Z1989,Z1989⟩,⟨(R u116 Z2886 116),Z6532,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4100 u76 76),(R Z7502 u88 88),(R u79 Z335 79)⟩,⟨(R u26 Z1295 26),(R (R Z4919 u76 76) u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2162 u44 44),Z5737,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3175,Z6767,Z3175,Z3175⟩⟩,⟨⟨Z579,(R Z4364 u124 124),Z7658,Z579⟩,⟨Z1469,Z5058,Z1469,Z1469⟩,⟨Z2354,(R Z6010 u44 44),Z2354,Z2354⟩,⟨(R u63 Z3269 63),(R Z7088 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4664,(R Z7844 u44 44),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),(R Z5218 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6228 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R Z7201 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z7399 u88 88),(R u65 Z115 65)⟩,⟨Z1130,Z4837,Z1130,Z1130⟩,⟨Z2030,(R Z5508 u124 124),Z2030,Z2030⟩,⟨(R u113 Z2955 113),Z6595,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z380 70),Z4142,(R Z7522 u88 88),(R u70 Z380 70)⟩,⟨(R u26 Z1314 26),(R Z4959 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2179,Z5822,Z2179,Z2179⟩,⟨Z3209,(R Z6805 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),(R Z4464 u124 124),Z7710,(R u79 Z657 79)⟩,⟨Z1500,(R Z5100 u124 124),Z1500,Z1500⟩,⟨(R u102 Z2391 102),Z6122,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3395,Z7110,Z3395,Z3395⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4712 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u102 Z1756 102),(R Z5266 u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z6330 u44 44),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨Z3639,(R Z7218 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z173,Z4000,(R Z7429 u44 44),Z173⟩,⟨(R u22 Z1185 22),Z4876,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R (R Z2081 u100 100) u112 112),Z5644,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6655 u44 44),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R (R Z7552 u44 44) u88 88),(R u65 Z450 65)⟩,⟨Z1387,(R Z4999 u76 76),Z1387,Z1387⟩,⟨Z2223,(R Z5847 u112 112),Z2223,Z2223⟩,⟨Z3228,(R Z7038 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u70 Z708 70),(R Z4506 u124 124),Z7744,(R u70 Z708 70)⟩,⟨Z1516,Z5137,Z1516,Z1516⟩,⟨Z2478,Z6167,Z2478,Z2478⟩,⟨Z3462,Z7136,Z3462,Z3462⟩⟩,⟨⟨Z949,(R Z4740 u76 76),Z949,Z949⟩,⟨Z1886,(R Z5307 u112 112),Z1886,Z1886⟩,⟨(R u22 Z2768 22),(R Z6398 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3719,(R Z7239 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4044 u124 124),Z7472,(R u65 Z239 65)⟩,⟨Z1261,Z4897,Z1261,Z1261⟩,⟨Z2131,Z5690,Z2131,Z2131⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6731 u82 82),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z510 u90 90),Z4322,Z7584,(R Z510 u90 90)⟩,⟨(R u26 Z1407 26),(R Z5037 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2303,(R Z5868 u124 124),Z2303,Z2303⟩,⟨(R u127 Z3253 127),Z7057,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4550,Z7781,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5176 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6198 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3545,(R Z7176 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z984,(R Z4764 u112 112),Z984,Z984⟩,⟨(R u102 Z1958 102),Z5451,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2840 127),Z6446,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3765,(R (R Z7260 u44 44) u82 82),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R (R Z7273 u44 44) u82 82),(R u65 Z19 65)⟩,⟨(R u116 Z1016 116),Z4771,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u102 Z1964 102),Z5459,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2850 127),(R Z6474 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R Z4056 u76 76),Z7484,(R u102 (R u70 Z286 70) 102)⟩,⟨(R Z1282 u90 90),Z4902,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,Z5725,Z2141,Z2141⟩,⟨(R u63 Z3128 63),(R Z6749 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4341,Z7604,(R u15 Z519 15)⟩,⟨Z1413,(R (R Z5045 u76 76) u124 124),Z1413,Z1413⟩,⟨Z2319,(R Z5935 u44 44),Z2319,Z2319⟩,⟨(R u127 Z3258 127),Z7071,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4634 u112 112),Z7796,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5184,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6208 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3564,(R Z7189 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R Z7318 u88 88),(R u1 Z39 1)⟩,⟨(R u22 Z1083 22),Z4808,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2009,(R Z5495 u112 112),Z2009,Z2009⟩,⟨(R Z2909 u88 88),(R Z6551 u44 44),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4112 u76 76),(R (R Z7507 u44 44) u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1300 26),(R Z4929 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2168,(R Z5745 u124 124),Z2168,Z2168⟩,⟨Z3188,Z6782,Z3188,Z3188⟩⟩,⟨⟨(R Z591 u44 44),Z4426,(R Z7678 u44 44),(R Z591 u44 44)⟩,⟨Z1480,(R Z5069 u112 112),Z1480,Z1480⟩,⟨Z2364,Z6026,Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R Z7094 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4680 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5245 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6244,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R (R Z7206 u82 82) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R (R Z7406 u44 44) u88 88),(R u65 Z127 65)⟩,⟨Z1155,Z4846,Z1155,Z1155⟩,⟨Z2039,(R Z5604 u112 112),Z2039,Z2039⟩,⟨Z2977,Z6608,Z2977,Z2977⟩⟩,⟨⟨(R Z404 u88 88),Z4164,(R Z7529 u88 88),(R Z404 u88 88)⟩,⟨Z1362,(R (R Z4964 u76 76) u124 124),Z1362,Z1362⟩,⟨Z2184,(R Z5832 u112 112),Z2184,Z2184⟩,⟨Z3215,Z6832,Z3215,Z3215⟩⟩,⟨⟨Z671,Z4482,(R Z7723 u44 44),Z671⟩,⟨(R u26 (R u22 Z1505 22) 26),Z5121,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨Z2401,Z6135,Z2401,Z2401⟩,⟨Z3433,Z7116,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4722 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,Z5291,Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z6347,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3683,(R Z7227 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4018,Z7437,(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1193 22),Z4882,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2108,(R Z5649 u112 112),Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,Z4210,(R (R Z7560 u44 44) u88 88),Z472⟩,⟨Z1393,(R Z5007 u76 76),Z1393,Z1393⟩,⟨Z2235,(R Z5852 u124 124),Z2235,Z2235⟩,⟨(R u63 Z3235 63),(R Z7043 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4524,(R Z7754 u44 44),(R u70 Z714 70)⟩,⟨Z1529,Z5145,Z1529,Z1529⟩,⟨(R u113 Z2527 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,(R Z7153 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z967,(R Z4748 u76 76),Z967,Z967⟩,⟨(R u102 Z1900 102),(R Z5312 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,Z6410,Z2790,Z2790⟩,⟨Z3745,(R Z7244 u82 82),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R Z7279 u82 82),(R u65 Z23 65)⟩,⟨Z1063,Z4777,Z1063,Z1063⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5463,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2875,Z6496,Z2875,Z2875⟩⟩,⟨⟨Z300,(R Z4072 u76 76),(R Z7490 u88 88),Z300⟩,⟨Z1287,(R Z4908 u76 76),Z1287,Z1287⟩,⟨Z2145,(R Z5730 u124 124),Z2145,Z2145⟩,⟨(R u127 Z3153 127),(R Z6753 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4350,Z7629,(R u79 Z550 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5050 u76 76),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2344,(R Z5963 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3262 127),Z7081,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4644 u124 124),Z7814,(R u79 Z748 79)⟩,⟨Z1629,(R Z5190 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3574,(R Z7193 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3873,Z7343,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u22 Z1091 22),Z4812,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2016,Z5500,Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6567,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z372,(R Z4120 u76 76),(R Z7512 u88 88),Z372⟩,⟨(R u26 Z1304 26),(R Z4934 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2172,(R Z5749 u112 112),Z2172,Z2172⟩,⟨Z3197,(R Z6794 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4444,Z7690,(R u15 Z634 15)⟩,⟨Z1490,Z5090,Z1490,Z1490⟩,⟨(R Z2374 u38 38),(R Z6104 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7098,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4696 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5255,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2680 116),Z6291,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3618,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,Z3978,Z7412,Z139⟩,⟨Z1174,Z4852,Z1174,Z1174⟩,⟨(R u36 Z2049 36),(R Z5628 u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2997,Z6627,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),(R Z4174 u112 112),(R Z7537 u88 88),(R u65 Z434 65)⟩,⟨Z1367,(R Z4984 u76 76),Z1367,Z1367⟩,⟨Z2188,Z5838,Z2188,Z2188⟩,⟨Z3221,(R Z6851 u44 44),Z3221,Z3221⟩⟩,⟨⟨Z694,Z4490,Z7729,Z694⟩,⟨(R u22 Z1509 22),(R Z5125 u124 124),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3445,Z7122,Z3445,Z3445⟩⟩,⟨⟨(R u26 (R u22 Z881 22) 26),(R Z4730 u124 124),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨(R Z1815 u100 100),Z5298,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6358 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3690,(R Z7231 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,Z7444,(R u1 Z213 1)⟩,⟨(R u22 Z1197 22),(R Z4887 u124 124),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2113,(R Z5659 u112 112),Z2113,Z2113⟩,⟨(R u127 Z3061 127),(R Z6684 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,(R Z4240 u112 112),Z7567,Z481⟩,⟨(R u26 Z1397 26),(R Z5011 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2240,(R Z5859 u112 112),Z2240,Z2240⟩,⟨(R u63 Z3242 63),(R Z7047 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z720,Z4536,(R Z7761 u44 44),Z720⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5168 u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6189 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3531,(R Z7163 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z972,Z4753,Z972,Z972⟩,⟨Z1911,Z5438,Z1911,Z1911⟩,⟨(R Z2801 u86 86),Z6420,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3758,(R Z7250 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7286 u44 44) u82 82),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),Z4781,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,Z5485,Z1977,Z1977⟩,⟨Z2883,(R Z6514 u44 44),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z328 79),(R Z4094 u76 76),(R Z7499 u88 88),(R u79 Z328 79)⟩,⟨(R u26 Z1292 26),(R Z4916 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2155,(R Z5734 u112 112),Z2155,Z2155⟩,⟨(R u127 Z3164 127),(R Z6762 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4358,Z7642,(R u79 Z557 79)⟩,⟨Z1452,(R (R Z5054 u76 76) u124 124),Z1452,Z1452⟩,⟨Z2349,Z5980,Z2349,Z2349⟩,⟨(R u63 Z3266 63),(R Z7085 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4656,(R Z7833 u44 44),(R u79 Z752 79)⟩,⟨Z1645,Z5214,Z1645,Z1645⟩,⟨(R u113 Z2572 113),(R Z6220 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3579,(R (R Z7197 u44 44) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3877,Z7360,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u22 (R Z1100 u6 6) 22),(R Z4834 u112 112),(R u22 (R Z1100 u6 6) 22),(R u22 (R Z1100 u6 6) 22)⟩,⟨Z2027,(R Z5505 u112 112),Z2027,Z2027⟩,⟨(R u113 Z2947 113),(R Z6583 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z377 u6 6),Z4132,(R Z7518 u88 88),(R Z377 u6 6)⟩,⟨(R u26 Z1308 26),(R Z4954 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2176,Z5818,Z2176,Z2176⟩,⟨Z3201,(R Z6799 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z4456 u112 112),Z7698,(R u79 Z647 79)⟩,⟨Z1496,Z5097,Z1496,Z1496⟩,⟨(R u102 Z2382 102),(R Z6114 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3392,Z7106,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z786 79),Z4706,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6300,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3633,(R Z7215 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3990,Z7421,(R u36 Z159 36)⟩,⟨(R Z1180 u88 88),Z4856,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2060 102),Z5635,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R (R Z3014 u90 90) u124 124),Z6640,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4182 u124 124),(R (R Z7547 u44 44) u88 88),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z4989 u76 76) u124 124),Z1375,Z1375⟩,⟨(R Z2214 u44 44),Z5844,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3225,(R Z6876 u44 44),Z3225,Z3225⟩⟩,⟨⟨(R u70 Z702 70),(R Z4500 u112 112),(R Z7736 u44 44),(R u70 Z702 70)⟩,⟨(R u26 Z1513 26),Z5131,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2475 u44 44),Z6162,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3456,Z7127,Z3456,Z3456⟩⟩,⟨⟨Z940,(R Z4736 u76 76),Z940,Z940⟩,⟨(R u36 Z1825 36),Z5304,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2750,(R (R Z6384 u44 44) u88 88),Z2750,Z2750⟩,⟨Z3710,(R Z7236 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4038,Z7459,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1207,(R Z4894 u112 112),Z1207,Z1207⟩,⟨Z2122,(R Z5683 u112 112),Z2122,Z2122⟩,⟨(R (R Z3092 u44 44) u52 52),Z6696,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R Z507 u76 76),Z4252,Z7577,(R Z507 u76 76)⟩,⟨Z1404,(R (R Z5034 u76 76) u124 124),Z1404,Z1404⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z5865 u112 112),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨(R u127 Z3250 127),(R Z7052 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4544,Z7770,(R u15 Z730 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5173,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6194 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3538,Z7172,Z3538,Z3538⟩⟩,⟨⟨Z978,Z4760,Z978,Z978⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5442,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u63 Z2826 63),(R Z6432 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3762,(R Z7255 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7293 u88 88),(R u65 Z31 65)⟩,⟨(R u22 Z1077 22),Z4801,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2001,(R Z5490 u112 112),Z2001,Z2001⟩,⟨(R u116 Z2891 116),Z6535,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4104 u76 76),(R Z7503 u88 88),(R u79 Z340 79)⟩,⟨(R u26 Z1296 26),(R Z4920 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2163,(R Z5739 u112 112),Z2163,Z2163⟩,⟨Z3177,Z6768,Z3177,Z3177⟩⟩,⟨⟨Z586,Z4366,(R Z7662 u44 44),Z586⟩,⟨Z1470,Z5061,Z1470,Z1470⟩,⟨Z2355,(R Z6011 u44 44),Z2355,Z2355⟩,⟨(R u63 Z3270 63),(R Z7089 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4668 u124 124),(R Z7845 u44 44),(R u79 Z757 79)⟩,⟨Z1655,Z5219,Z1655,Z1655⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6230 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3594,(R (R Z7202 u82 82) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R Z7400 u88 88),(R u65 Z116 65)⟩,⟨Z1135,Z4838,Z1135,Z1135⟩,⟨(R u36 Z2035 36),Z5591,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2956 113),Z6598,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u70 Z383 70),Z4146,(R Z7524 u88 88),(R u70 Z383 70)⟩,⟨Z1341,(R Z4960 u76 76),Z1341,Z1341⟩,⟨Z2180,(R Z5824 u112 112),Z2180,Z2180⟩,⟨Z3210,Z6806,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z658 79),Z4466,Z7716,(R u79 Z658 79)⟩,⟨(R u26 Z1501 26),Z5101,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u102 Z2392 102),Z6126,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3397,Z7111,Z3397,Z3397⟩⟩,⟨⟨Z811,(R (R Z4714 u112 112) u124 124),Z811,Z811⟩,⟨(R Z1762 u100 100),Z5267,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,(R Z6331 u44 44),Z2700,Z2700⟩,⟨Z3641,(R Z7220 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z179,Z4002,Z7432,Z179⟩,⟨(R u22 Z1186 22),Z4878,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2083,(R Z5645 u124 124),Z2083,Z2083⟩,⟨Z3018,(R Z6656 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4194,(R Z7553 u88 88),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5000 u76 76) u124 124),Z1388,Z1388⟩,⟨Z2224,(R (R Z5848 u112 112) u124 124),Z2224,Z2224⟩,⟨Z3229,(R (R Z7039 u82 82) u88 88),Z3229,Z3229⟩⟩,⟨⟨Z709,(R Z4508 u124 124),Z7747,Z709⟩,⟨(R u26 (R u22 Z1517 22) 26),Z5140,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R Z2479 u44 44),Z6168,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3463,Z7139,Z3463,Z3463⟩⟩,⟨⟨Z950,(R Z4743 u76 76),Z950,Z950⟩,⟨(R Z1892 u38 38),(R (R Z5308 u112 112) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6399 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3722,(R Z7240 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4046,Z7478,(R u70 Z275 70)⟩,⟨Z1273,(R Z4898 u112 112),Z1273,Z1273⟩,⟨Z2133,(R Z5698 u112 112),Z2133,Z2133⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6734 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4326,Z7587,(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1408 26),(R (R Z5038 u76 76) u112 112),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2304,(R (R Z5869 u112 112) u124 124),Z2304,Z2304⟩,⟨(R u127 Z3254 127),Z7067,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4552,Z7786,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5177,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6199 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3550,(R Z7177 u82 82),Z3550,Z3550⟩⟩,⟨⟨Z987,Z4765,Z987,Z987⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z5452 u124 124),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z2841 127),Z6447,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3769,(R Z7263 u82 82),Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35175 ok35175)
