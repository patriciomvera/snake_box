import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 1564823) (lf 105558753935400) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 123159665246294) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 93468420816916) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 810727101253877776) (lf 11476770955) (lf 11476770955)) (node (lf 1351139265865949196) (lf 918839882200645676) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 100949364644900102929465358) (lf 14966390792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872528070709319761976) (lf 7453313361573549899818) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1204243) (lf 1008923973939544080) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 981894682009878580) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 630578719991365640) (lf 136904298930377) (lf 136904298930377)) (node (lf 1958079) (lf 120958627840056) (lf 1958079) (lf 1958079))) (node (node (lf 972878685320413320) (lf 1135017067730141212) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 68723570860077) (lf 963880283903017018) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 6789149493632830849036) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522861))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 1080976068271767592) (lf 12953329809) (lf 12953329809)) (node (lf 1044953874296258696) (lf 123158993207372) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943823) (lf 118757188632596) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017446539126980612) (lf 783705505637187600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817455) (lf 123158993141804) (lf 16174817455) (lf 16174817455)) (node (lf 1513254010252525584) (lf 14966669354) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8389615675) (lf 111062083518506) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 810733698323677212) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 9150512901047276126260) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 6936741458422261956616) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952545) (lf 115461338054716) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537050976269) (lf 1134992876326518812) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 918844288031883328) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 6936777489418304241676) (lf 7315726437) (lf 7315726437)) (lf 3277113))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 1117012562409111592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 1135020364117213262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17248952553) (lf 7969822193439333613606) (lf 17248952553) (lf 17248952553))) (node (node (lf 918820095555379332) (lf 7527091316375616405520) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133602945179827) (lf 1008905284254859310) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241853525) (lf 1004418179181199434) (lf 6241853525) (lf 6241853525)) (node (lf 14020102025499227553852) (lf 111062620389426) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5838659591) (lf 7896017197248293535772) (lf 5838659591) (lf 5838659591)) (node (lf 12953526453) (lf 9150666023434607001652) (lf 12953526453) (lf 12953526453)) (node (lf 51132995575837) (lf 8560117987306438590472) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178765) (lf 972888576092667978) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 117653515894824) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 981890277923520576) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 8560136003903971360780) (lf 15503777959) (lf 15503777959)) (lf 3260741))) (node (node (node (lf 1188972292462395396) (lf 3441023) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 32438747504683) (lf 963869282075574316) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625501773) (lf 1135039055815114836) (lf 59929625501773) (lf 59929625501773)) (node (lf 16712130791) (lf 111061815083046) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361898509) (lf 1080973871396290576) (lf 44531361898509) (lf 44531361898509)) (node (lf 1387141674337476628) (lf 1008906384169156660) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 135804116066455) (lf 14967046232) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007727) (lf 108863999754296) (lf 1007727) (lf 1007727))) (node (node (lf 14564139159) (lf 9297996768450533867548) (lf 14564139159) (lf 14564139159)) (node (lf 138001260109995) (lf 123157516812342) (lf 138001260109995) (lf 138001260109995)) (node (lf 9298167940976811278492) (lf 74774039101448) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3490077) (lf 127550597431376) (lf 3490077) (lf 3490077))) (node (node (lf 270359) (lf 1135006070465789992) (lf 270359) (lf 270359)) (node (lf 17248559265) (lf 1080976074177642572) (lf 17248559265) (lf 17248559265)) (node (lf 1117020816129425608) (lf 76973062357004) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178833)))) (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 8191210140627507527822) (lf 1135012667535654952) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 1080983770759037018) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016382146554406048989228) (lf 846758099175309332) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476885643) (lf 109960826781712) (lf 11476885643) (lf 11476885643)) (node (lf 11745452199) (lf 1135012667535654956) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 1004403881905946644) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956185305) (lf 101166478721066) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570224147) (lf 85764860084252) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 1135017069340753972) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570696) (lf 76974940848136) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8658067569) (lf 8560181066288524214332) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 1008918477186629660) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 1135017069743407162) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 747674509326467084) (lf 942183) (lf 942183)) (lf 3162419))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 1080977167783411752) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 1008923977966075980) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 6789167522324991524902) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 900818891184701456) (lf 86321394720907) (lf 86321394720907)) (node (lf 16107700398) (lf 123159127375916) (lf 16107700398) (lf 16107700398)) (node (lf 50033618231379) (lf 14966734898) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 115460130095146) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981059645553156114) (lf 85767544471580) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737953542185) (lf 1116991671688134708) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191345281055680184474) (lf 8117333079141820743688) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 990895279363031100) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 1080987066341130268) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557138589) (lf 981894682815184960) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892455) (lf 7453313345080875483148) (lf 1892455) (lf 1892455)) (lf 3326269))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 100067236438150) (lf 138553498501160) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436448843) (lf 1135030265225117774) (lf 5436448843) (lf 5436448843)) (node (lf 7718199347) (lf 7305757421183091310630) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 900825488254566416) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 918844286823923758) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 14966931530) (lf 1761367) (lf 1761367)) (node (lf 14020102025498287898684) (lf 120958225186866) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1237127) (lf 9297969746852769595420) (lf 1237127) (lf 1237127)) (node (lf 1116998273120780468) (lf 864791189650931766) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139103322218715) (lf 846751502105542664) (lf 139103322218715) (lf 139103322218715)) (node (lf 3408145) (lf 115462277578826) (lf 3408145) (lf 3408145))) (node (node (lf 121508719763613) (lf 136347495268392) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 1135012667535818816) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820840) (lf 891789699281633292) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211591))) (node (node (node (lf 110510650499207) (lf 113255335444515) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167055019) (lf 864791188308672556) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315496973) (lf 1080987070501879898) (lf 7315496973) (lf 7315496973)) (node (lf 16577880247) (lf 115459861659686) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 1008918476381323280) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12685058227) (lf 9150422829054728552500) (lf 12685058227) (lf 12685058227)) (node (lf 9076798002144061472918) (lf 14967079004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105591) (lf 909828287046959160) (lf 2105591) (lf 2105591))) (node (node (lf 12416360585) (lf 1008911880116764700) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029098) (lf 1117015865104990262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 972852293551194120) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 120960372670546) (lf 3522847) (lf 3522847))) (node (node (lf 188431) (lf 100061195714600) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 963883583377424462) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 8560262104693537964044) (lf 7449976939) (lf 7449976939)) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 4362346513) (lf 117661166649384) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 136354475868280) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 111060607123476) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1080943082922639376) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 117661166649388) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998050958) (lf 122605479264276) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153058410315186392) (lf 8117414162626811232298) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013707411) (lf 864776894657396764) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1008918478797242420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104575551798932480008470554) (lf 6272640657369000624136) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657969217) (lf 8560199080687033729084) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 927827290783072284) (lf 14698127515) (lf 14698127515)) (node (lf 33538661785629) (lf 123157785247802) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 91268860657676) (lf 1925349) (lf 1925349)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 1867956) (lf 131948912214056) (lf 1867956) (lf 1867956)) (node (lf 129206509478091) (lf 1080987069562355788) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856913489) (lf 765703201487142950) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112709673787525) (lf 7896017190651223769104) (lf 112709673787525) (lf 112709673787525)) (node (lf 16107700368) (lf 123159664312364) (lf 16107700368) (lf 16107700368)) (node (lf 1089990970954113218) (lf 14966784056) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846250203) (lf 1044928579286925354) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312403) (lf 1134992876326191132) (lf 10537312403) (lf 10537312403)) (node (lf 11511056563710617616424) (lf 9150548929844295155764) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810525) (lf 6789203534629336137736) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 12617351228) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 9298275991627431346204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864795044787683484) (lf 1135017070146060352) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16040927463) (lf 8560117989505461846028) (lf 16040927463) (lf 16040927463)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652230) (lf 109962840096812) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315497035) (lf 1135024762163740756) (lf 7315497035) (lf 7315497035)) (node (lf 16846315699) (lf 8560136018197622521894) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 9150449830861283524624) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376486105234) (lf 1008919577906233390) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 103367511432038939215151126) (lf 1826896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754468946108) (lf 7453331383668640809016) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12282159239) (lf 9150404801462079504412) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 927851486615552054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 846751503984590856) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522833) (lf 1044946171472969802) (lf 3522833) (lf 3522833))) (node (node (lf 121508719730829) (lf 1116988373152940072) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 1135030264285593664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915977) (lf 8117477196528920117260) (lf 136904835915977) (lf 136904835915977)) (lf 3162443))) (node (node (node (lf 13490069641) (lf 7084252365015470014480) (lf 13490069641) (lf 13490069641)) (node (lf 128654538793098) (lf 123157516566572) (lf 128654538793098) (lf 128654538793098)) (node (lf 120960038027404) (lf 1135039062526099568) (lf 120960038027404) (lf 120960038027404)) (node (lf 9150697582724241866934) (lf 8560280133385698639910) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512712200) (lf 927820693713305616) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 103916265447573) (lf 864790090139303988) (lf 103916265447573) (lf 103916265447573)) (node (lf 189121973370964) (lf 1826924) (lf 189121973370964) (lf 189121973370964)) (node (lf 2056439) (lf 12348686392) (lf 2056439) (lf 2056439))) (node (node (lf 14563942537) (lf 918844285615964188) (lf 14563942537) (lf 14563942537)) (node (lf 1548349) (lf 864793388674187322) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 1044909887589253128) (lf 1827035) (lf 1827035)) (node (lf 3424553) (lf 120960775323736) (lf 3424553) (lf 3424553))) (node (node (lf 1319055) (lf 864793387331960872) (lf 1319055) (lf 1319055)) (node (lf 178127595274244) (lf 1135020369217814606) (lf 178127595274244) (lf 178127595274244)) (node (lf 7181262891) (lf 990868891083964428) (lf 7181262891) (lf 7181262891)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 136352864600104) (lf 15100813469) (lf 15100813469)) (node (lf 128107668906121) (lf 1135043458961997944) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194347) (lf 9932767252) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217707533) (lf 918813493921415184) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 136352864600108) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523155985) (lf 14966489108) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445854497302006923448) (lf 891806190077001770) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12013756563) (lf 123155771621404) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 7896134304032744914996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 8117315064743311228936) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050817) (lf 1044938474622943292) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111115) (lf 981870486714220572) (lf 14698111115) (lf 14698111115)) (node (lf 95509714816837451367415836) (lf 1117015865373425722) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990887) (lf 765688907835981836) (lf 1990887) (lf 1990887)) (lf 3506485))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 1080981565829988392) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 963883575726997582) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242064) (lf 97867675353126) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7526974222789667537028) (lf 9150395787665754980368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92487031301390908245950482) (lf 131956428636204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 122608834936902) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 828760195219259442) (lf 2072701) (lf 2072701))) (node (node (lf 12147990677) (lf 900818891990007836) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297269) (lf 9298140896832749518900) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605901) (lf 7453313342881852227592) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 120959567364166) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 105557411594280) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671898681500) (lf 9298077853035035983936) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 16040911047) (lf 846753701128798220) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 837768490630152236) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 1135026961187029076) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147479) (lf 891803992932794406) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 109960827142160) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834773) (lf 1116988373153251374) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415315) (lf 14093639762) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056891) (lf 846777892263657528) (lf 1056891) (lf 1056891))) (node (node (lf 12416376981) (lf 837755298235498524) (lf 12416376981) (lf 12416376981)) (node (lf 103916399583387) (lf 918834385179476022) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053652125) (lf 108860778528776) (lf 139103053652125) (lf 139103053652125)) (node (lf 3227927) (lf 14093533264) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 918833285130780712) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559201) (lf 112163608494156) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803273) (lf 945832893065330700) (lf 136905372803273) (lf 136905372803273)) (lf 3490125))) (node (node (node (lf 5033271307) (lf 1008892088101863440) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 918836583665713196) (lf 59926403964941) (lf 59926403964941)) (node (lf 14765629580) (lf 1004384089891045384) (lf 14765629580) (lf 14765629580)) (node (lf 13872528070710259417144) (lf 11140956198) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731940489) (lf 123154966675472) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 918844287226576948) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 6789032397843495747592) (lf 15101272279) (lf 15101272279)) (node (lf 2023663) (lf 972878681830260792) (lf 2023663) (lf 2023663))) (node (node (lf 972865490509791368) (lf 981894680399265820) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890961569) (lf 6936642381429482881036) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309867) (lf 1044956067077619804) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 1080966172666970152) (lf 1269903) (lf 1269903)) (node (lf 1468229559387799623) (lf 131954818023508) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16846250155) (lf 9396125708) (lf 16846250155) (lf 16846250155)) (lf 3539287))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 90117) (lf 90117)) (node (lf 1826967) (lf 123158187737128) (lf 1826967) (lf 1826967)) (node (lf 127007486189767) (lf 1117010368754810966) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722466349) (lf 97866467393556) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 819734300642836496) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 105558753935404) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 122604942622732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775456473) (lf 828755795293700138) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1543675923) (lf 1080987065535823888) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 123158725558324) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 7969624018563054534664) (lf 15101272265) (lf 15101272265)) (node (lf 9445859000902036996286) (lf 1044936275868319800) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 7600977378459460927516) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 981894682412531770) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 6936723446222775697420) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359023))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 15100813457) (lf 1117004865827602472) (lf 15100813457) (lf 15100813457)) (node (lf 1044953874296258696) (lf 1080976068271833164) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943791) (lf 120956211920916) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136398098442) (lf 1008901983706660880) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174669969) (lf 1080976068271767596) (lf 16174669969) (lf 16174669969)) (node (lf 12396716465226540220432) (lf 1004418177570586674) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8255135803) (lf 1044928579018293290) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 864776894657429532) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558569) (lf 9298086853637220974644) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410684874907) (lf 7305676339897124077576) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248952513) (lf 8560262131081817030716) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237020685) (lf 1008923974744850460) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399665309) (lf 927851487286640704) (lf 103916399665309) (lf 103916399665309)) (node (lf 860261) (lf 97865930522636) (lf 860261) (lf 860261)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3473785) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 1135026961187029032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058123378647646346) (lf 1008923978100293710) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140753663541480) (lf 8560118003799113007142) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 819734302656217104) (lf 1171471) (lf 1171471)) (node (lf 102816485367955) (lf 9150395804158429397038) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385237) (lf 1004423676739420234) (lf 5973385237) (lf 5973385237)) (node (lf 14020102025499227422780) (lf 11946033202) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5838921751) (lf 8043591149838238384156) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 9298276004821570879540) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718556701) (lf 828737105475076104) (lf 68725718556701) (lf 68725718556701)) (node (lf 3244301) (lf 1044946171204337738) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 119852807585832) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581247) (lf 123158187900992) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 846753703007846412) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 1188972292932182022) (lf 3506559) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 90068884478223274941366282) (lf 123157382332460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 1135043453861691476) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712130775) (lf 1044926379995037734) (lf 16712130775) (lf 16712130775))) (node (node (lf 44531361898505) (lf 1117002668415320080) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447603) (lf 9150404814656219037748) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 122610311331932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974959) (lf 909828285167910968) (lf 974959) (lf 974959))) (node (node (lf 10805747849) (lf 900825489059872796) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109979) (lf 1116992771199762486) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763637916) (lf 9127460872) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522845) (lf 15570108496) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 864791188308672552) (lf 270351) (lf 270351)) (node (lf 9445602264933595545760) (lf 1117004871196672076) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117024664621465800) (lf 9395896332) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211601)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 112163608428584) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1117012567778066522) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016824881924623630434348) (lf 846758101054357524) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624369291) (lf 918813493921382416) (lf 13624369291) (lf 13624369291)) (node (lf 11745452175) (lf 112163608428588) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717199) (lf 1004406080929234964) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303956185273) (lf 7305757423382114566186) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 810733698323644444) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 7600977391653600460852) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 6789068426640514777096) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 891816087560699964) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 8855355975473992138780) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 918836584202731578) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 7969741114352389636108) (lf 942187) (lf 942187)) (lf 3227955))) (node (node (node (lf 106501) (lf 3375473) (lf 106501) (lf 106501)) (node (lf 417827) (lf 1117005965339246632) (lf 417827) (lf 417827)) (node (lf 12175328513094859710474) (lf 8855401037858544992332) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8855513644349823500462) (lf 6936741474914936373286) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112709673787531) (lf 7527082309176361648144) (lf 112709673787531) (lf 112709673787531)) (node (lf 16107552912) (lf 15033073708) (lf 16107552912) (lf 16107552912)) (node (lf 12470404365078758055954) (lf 1004406083345154104) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16980598971) (lf 972870985248866346) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981059645083369476) (lf 123155771654172) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 1135006070466052148) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 8560054936911655288840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 120958896275516) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 1117015863360159772) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472885) (lf 123158725656640) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047274567) (lf 828739302619283468) (lf 7047274567) (lf 7047274567)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 126456052433063) (lf 1117024657037197352) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132727140427) (lf 981902372551442516) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577880275) (lf 7453331373773036159014) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 7527136352371890192400) (lf 9731956875) (lf 9731956875)) (node (lf 837769598330101906) (lf 109962840408110) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48934106587159) (lf 122610311200848) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067049149) (lf 127555295051826) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1499287) (lf 7084369465202851627036) (lf 1499287) (lf 1499287)) (node (lf 1531963) (lf 1008911881861595190) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 7748479262460251439112) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440913) (lf 972888577434910794) (lf 3440913) (lf 3440913))) (node (node (lf 103914386137229) (lf 138546786959400) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 9298140903429819285568) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040680) (lf 108861046964236) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227975))) (node (node (node (lf 13490004103) (lf 136347495596067) (lf 13490004103) (lf 13490004103)) (node (lf 129204361715851) (lf 109963377033260) (lf 129204361715851) (lf 129204361715851)) (node (lf 100344827939109294114947084) (lf 1135030266030424154) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781975) (lf 8560262118987189125158) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389073414974177288) (lf 8855355968876922372112) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996995733) (lf 9297996781644673400884) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 15570108511) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 990893079265935416) (lf 2105583) (lf 2105583))) (node (node (lf 14563844233) (lf 8855301932278463594524) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029082) (lf 1135030263614505014) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 118756383326216) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 127557442535506) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614215221262) (lf 123157516566568) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 178127595274316) (lf 123159128375374) (lf 178127595274316) (lf 178127595274316)) (node (lf 8255283307) (lf 972854492574449676) (lf 8255283307) (lf 8255283307)) (lf 3293523)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 1319069) (lf 119860189937704) (lf 1319069) (lf 1319069)) (node (lf 128107668906183) (lf 138553499123836) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584211023) (lf 990873288056635412) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559941) (lf 1116971880478474256) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452239) (lf 119860189937708) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998018190) (lf 122605479493652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153058410315186360) (lf 8560136020396645777450) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 109961632088092) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9150503893848021368884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 6789149491433807593480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050873) (lf 909830486070214716) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 1008919576698273820) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 1135009369000935482) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 6789167508031340363788) (lf 1990885) (lf 1990885)) (lf 3391797))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 1867908) (lf 136347495596072) (lf 1867908) (lf 1867908)) (node (lf 113813212455051) (lf 1117015866581385292) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722695761) (lf 8560054953404329705510) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112710479126669) (lf 8043591143241168617488) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466419) (lf 1117010363385823276) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 990896933999181884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250171) (lf 127554758180906) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147925139) (lf 900815593455075356) (lf 12147925139) (lf 12147925139)) (node (lf 11511308769138242404404) (lf 9298122882434240004148) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 51133398294605) (lf 97865662087176) (lf 51133398294605) (lf 51133398294605)) (node (lf 3318163) (lf 1044943972181082182) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736230924) (lf 98959536521256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898730676) (lf 918839882737614912) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16577798375) (lf 828739304498331660) (lf 16577798375) (lf 16577798375)) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 123156979630124) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996941) (lf 123159932780628) (lf 5167996941) (lf 5167996941)) (node (lf 16309182643) (lf 846767996659007526) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 9298023783451228373008) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322962) (lf 963865983540953134) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215052822) (lf 1004423677276291154) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606779068) (lf 846777890384609336) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429642887) (lf 7084387479601361141788) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 109963377279030) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218701) (lf 103363220307976) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277077) (lf 127556905664586) (lf 3277077) (lf 3277077))) (node (node (lf 6936696433977169445004) (lf 819754091852234792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601568) (lf 9298239982621621616704) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 8560199054298754662412) (lf 136905372803301) (lf 136905372803301)) (lf 3195211))) (node (node (node (lf 900799099506311300) (lf 900805697044971536) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 128655344099466) (lf 1116992771199516716) (lf 128655344099466) (lf 128655344099466)) (node (lf 13758972044) (lf 1135043460572610680) (lf 13758972044) (lf 13758972044)) (node (lf 2039929) (lf 120957419880486) (lf 2039929) (lf 2039929))) (node (node (lf 9731956877) (lf 1008919575892967440) (lf 9731956877) (lf 9731956877)) (node (lf 12416622741) (lf 1008911881727377460) (lf 12416622741) (lf 12416622741)) (node (lf 1549304248486510676) (lf 5460866824533992112136) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056431) (lf 8117513249515194957880) (lf 2056431) (lf 2056431))) (node (node (lf 14564139169) (lf 927851484870721564) (lf 14564139169) (lf 14564139169)) (node (lf 35738222026805) (lf 1008911882130030650) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 127552476479496) (lf 1827031) (lf 1827031)) (node (lf 3162411) (lf 1044953868054364248) (lf 3162411) (lf 3162411))) (node (node (lf 1564833) (lf 109963645501480) (lf 1564833) (lf 1564833)) (node (lf 1459221260487196676) (lf 117661166649428) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040943819) (lf 120955675049996) (lf 16040943819) (lf 16040943819)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 138551887888424) (lf 1319057) (lf 1319057)) (node (lf 127557845983430) (lf 1008919579919499340) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175194343) (lf 8117513229723985657876) (lf 16175194343) (lf 16175194343))) (node (node (lf 42334217805837) (lf 79170474704912) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 138551887888428) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434513) (lf 122606687453222) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153058409375531192) (lf 8560181056392919564330) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14161240211) (lf 1080949679992406044) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 8043708256622689763380) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 747672312182259720) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018097) (lf 103361341423676) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698373275) (lf 123155771981852) (lf 14698373275) (lf 14698373275)) (node (lf 95509714830349899516968988) (lf 1135030263882940474) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990891) (lf 7969759128750899150860) (lf 1990891) (lf 1990891)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 1117010363385823272) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 981897974504915022) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323209296) (lf 6936804525309719674918) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 918813498284261508) (lf 9297969740255699828752) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319405306755432466) (lf 136354475212844) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973385299) (lf 13288333382) (lf 5973385299) (lf 5973385299)) (node (lf 70926889492541) (lf 101167015591986) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12147925125) (lf 7527082315773431414812) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 1080987067951743028) (lf 12953526455) (lf 12953526455)) (node (lf 51133398229021) (lf 828737103596027912) (lf 51133398229021) (lf 51133398229021)) (node (lf 3260681) (lf 1044943972449714246) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186381) (lf 13422133288) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 927847081992372288) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 7748479264659274694668) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 22541129293831) (lf 3359103) (lf 22541129293831) (lf 22541129293831)) (node (lf 1333096278779019272) (lf 864790088797028396) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 6241787981) (lf 131956428636244) (lf 6241787981) (lf 6241787981)) (node (lf 8121147447) (lf 108862791794726) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 963880281084444688) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286613) (lf 1135002771931168814) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 14966997074) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056887) (lf 103366441533496) (lf 1056887) (lf 1056887))) (node (node (lf 14563860629) (lf 1008908581581832220) (lf 14563860629) (lf 14563860629)) (node (lf 138001394393259) (lf 1008918478931460150) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520908) (lf 909801896888844296) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3391773) (lf 14496235600) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 123157382332456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559293) (lf 963882483865796684) (lf 17248559293) (lf 17248559293)) (node (lf 9150666052579048063176) (lf 972854491232206860) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359055))) (node (node (node (lf 5033517067) (lf 9297861653864642740240) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723149) (lf 123157785034796) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 122604674187272) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259286072) (lf 97867943788586) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10805715085) (lf 1080943082922999824) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 927851486481334324) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 6936606350433440595976) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023647) (lf 118759604551736) (lf 2023647) (lf 2023647))) (node (node (lf 972878685320429716) (lf 123158725361692) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 33539064504365) (lf 918844287629230138) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564942040) (lf 666609716033650700) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 127558113624156) (lf 3391789) (lf 3391789))) (node (node (lf 1564827) (lf 1135009369000722472) (lf 1564827) (lf 1564827)) (node (lf 1468220762757849094) (lf 136352864600148) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15772246187) (lf 91269397528596) (lf 15772246187) (lf 15772246187)) (lf 3211609))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 1564815) (lf 1080969471201902632) (lf 1564815) (lf 1564815)) (node (lf 113812943986823) (lf 1135024767264325718) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792233005) (lf 828743702544842772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 837748699420753936) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 123158187737132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644899552838074382) (lf 9396019212) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905775456441) (lf 8560118005998136262698) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422724115) (lf 1117015862554853392) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669491) (lf 1080973873812209716) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950553) (lf 8559919828922833928200) (lf 16711950553) (lf 16711950553)) (node (lf 2105473) (lf 127555697705016) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 918820091528314908) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 1080973874214862906) (lf 35738221977645) (lf 35738221977645)) (node (lf 876645) (lf 7305658327697637818380) (lf 876645) (lf 876645)) (lf 3457327))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 15101075617) (lf 1135019264605519912) (lf 15101075617) (lf 15101075617)) (node (lf 127557845983368) (lf 1117004865827668044) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040911055) (lf 127553281785876) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136196747268) (lf 6715425569931664982032) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174817425) (lf 1117004865827602476) (lf 16174817425) (lf 16174817425)) (node (lf 1513271052884082704) (lf 122607492759602) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16980599027) (lf 93465736773674) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931262867980292) (lf 109961632120860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 981883680853753908) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 7453250292487068925960) (lf 138003407790235) (lf 138003407790235)) (node (lf 17248821441) (lf 972880880853516348) (lf 17248821441) (lf 17248821441))) (node (node (lf 51131384569877) (lf 1008926173768138780) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021045) (lf 109964048367680) (lf 139100906021045) (lf 139100906021045)) (node (lf 893029) (lf 6936804511016068513804) (lf 893029) (lf 893029)) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 131956428636200) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1080987069696573518) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 828753598149492774) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 9150404794865009737744) (lf 3154255887) (lf 3154255887)) (node (lf 133603213615283) (lf 900825490267832366) (lf 133603213615283) (lf 133603213615283)) (node (lf 6241820693) (lf 122609103372362) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672121417788) (lf 115460666966066) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10256777044238822162438) (lf 1008905283046899740) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622837) (lf 900825490804703286) (lf 16711622837) (lf 16711622837)) (node (lf 68725718491165) (lf 101164197019656) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326221) (lf 111057922818122) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 15032746024) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564859) (lf 1080969471202066496) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 103363488743436) (lf 66528037642281) (lf 66528037642281)) (lf 3342661))) (node (node (node (lf 1188972292932182020) (lf 1116999922052169780) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 90068884532266470469812234) (lf 1116991671687872556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315628109) (lf 1080987070233444438) (lf 7315628109) (lf 7315628109)) (node (lf 16712130743) (lf 91266713518118) (lf 16712130743) (lf 16712130743))) (node (node (lf 44531361882121) (lf 1135017066924834832) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622771) (lf 7084387492795500675124) (lf 12416622771) (lf 12416622771)) (node (lf 8191327264458147414166) (lf 14764703807) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138689183988937637950) (lf 8117477220718175928376) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416458901) (lf 7527136358968959959068) (lf 12416458901) (lf 12416458901)) (node (lf 138001260044443) (lf 1135007169977679926) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232406172) (lf 115457848393736) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3359007) (lf 884816) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 109963377033256) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1135019269706186828) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449416) (lf 115458116829196) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 113263120072744) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 1135026966287581274) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824868412175078228012) (lf 103364025614356) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624500363) (lf 79170474672144) (lf 13624500363) (lf 13624500363)) (node (lf 16040452267) (lf 113263120072748) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 1004411578487455764) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956054201) (lf 846770193803214890) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 819740897712603164) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 918833285667848244) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 666607517010395144) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034801) (lf 108864268189756) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 9150503880653881835548) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 9298077849736501100602) (lf 68723839311917) (lf 68723839311917)) (node (lf 13060808272824844976162) (lf 8560036924712169029644) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3309875))) (node (node (node (lf 172037) (lf 3408241) (lf 172037) (lf 172037)) (node (lf 15369412741) (lf 119852807913512) (lf 15369412741) (lf 15369412741)) (node (lf 12175328519691929477130) (lf 1008926176989364300) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1974385) (lf 7305676356389798494246) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093899) (lf 7600869285471334072336) (lf 112710479093899) (lf 112710479093899)) (node (lf 131954281660560) (lf 136347495596076) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512451469814947858) (lf 1004411580903374904) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16846315739) (lf 118758665027626) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371454885892) (lf 1080949679992438812) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119913) (lf 8043744285419708792884) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 765686710691774472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 1044938474891575356) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 1135030261869674524) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 1080973874617516096) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 7969822179145682452492) (lf 7047274535) (lf 7047274535)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 126455515504774) (lf 1135039055815114792) (lf 126455515504774) (lf 126455515504774)) (node (lf 59928820162635) (lf 123159664312404) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577880243) (lf 846767994779959334) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 864770298930003984) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620331187) (lf 1008918478394589230) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 65426780905495) (lf 14966161488) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224522429) (lf 11946262578) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1761431) (lf 900819991501651996) (lf 1761431) (lf 1761431)) (node (lf 33539064487979) (lf 9150449851752004452406) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766861) (lf 7969840191345168711688) (lf 139103053766861) (lf 139103053766861)) (node (lf 3457297) (lf 118760812511306) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 95663149137960) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 1080987068757049408) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803303) (lf 909804095912099852) (lf 136905372803303) (lf 136905372803303)) (lf 3293511))) (node (node (node (lf 9731907717) (lf 702640709391581200) (lf 9731907717) (lf 9731907717)) (node (lf 102266259726474) (lf 918834384642424876) (lf 102266259726474) (lf 102266259726474)) (node (lf 121509793849485) (lf 9298276025712291807322) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781943) (lf 972868786225610790) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728588) (lf 9150503874056812068880) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12148170901) (lf 900825490670485556) (lf 12148170901) (lf 12148170901)) (node (lf 1777753) (lf 15571083368) (lf 1777753) (lf 1777753)) (node (lf 2105567) (lf 1044936275599687736) (lf 2105567) (lf 2105567))) (node (node (lf 14564139157) (lf 9150449837458353291292) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150619963546) (lf 900825491073138746) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 8560280116893024223240) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 14093746258) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 1080963973643681832) (lf 1319067) (lf 1319067)) (node (lf 178126521466884) (lf 1080977173689270350) (lf 178126521466884) (lf 178126521466884)) (node (lf 7315742795) (lf 118756651761676) (lf 7315742795) (lf 7315742795)) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 15034023976) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125705) (lf 1117024662405972080) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584210991) (lf 1044916484390387732) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 1134986279256391696) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 15034023980) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 12819005460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315055288) (lf 846770195682263082) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013723795) (lf 918820090991149084) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9298077846437966217268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 6936723444023752441864) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050865) (lf 111063291478076) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 9150512887853136592924) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 9150566947541339553850) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 6936741460621285212172) (lf 1876163) (lf 1876163)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 15302295684) (lf 138546787287080) (lf 15302295684) (lf 15302295684)) (node (lf 129207314784459) (lf 1135030265090900044) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 765703203366191142) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112710479093893) (lf 1008905282241593360) (lf 112710479093893) (lf 112710479093893)) (node (lf 32439284441139) (lf 123159932780588) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 12819333180) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846119099) (lf 11409391658) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516339626131) (lf 783712102706954268) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1008926175378751540) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718605909) (lf 6936804508817045258248) (lf 68725718605909) (lf 68725718605909)) (node (lf 3350935) (lf 108858899562566) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 100059182366760) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135012671898730652) (lf 1008918479602548800) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257863) (lf 101164465455116) (lf 15638257863) (lf 15638257863)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 1116988373152940076) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625469003) (lf 1080983764853276756) (lf 59929625469003) (lf 59929625469003)) (node (lf 1126035163082014898) (lf 103365233573926) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13892706443) (lf 918844284810657808) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 981880382318870574) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 122609640243282) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104999932092) (lf 8117414170323392626744) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 14429905047) (lf 900822190524940316) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 1080973873946427446) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890863261) (lf 8560181037701221892104) (lf 123709890863261) (lf 123709890863261)) (node (lf 3293461) (lf 13556875338) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 864790088797028392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 9298276011418640646208) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789388489) (lf 909804097791148044) (lf 132506789388489) (lf 132506789388489)) (lf 3244363))) (node (node (node (lf 1138699) (lf 7526974222785304559632) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 864793387331960876) (lf 33538124898317) (lf 33538124898317)) (node (lf 120960038027404) (lf 122605479125012) (lf 120960038027404) (lf 120960038027404)) (node (lf 66527500640313) (lf 1044926380263669798) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956873) (lf 963849490866536464) (lf 9731956873) (lf 9731956873)) (node (lf 12685058197) (lf 9150449850652492824628) (lf 12685058197) (lf 12685058197)) (node (lf 123709622509769) (lf 6124949611188743929864) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056415) (lf 115461069619256) (lf 2056415) (lf 2056415))) (node (node (lf 14564139145) (lf 109961632448540) (lf 14564139145) (lf 14564139145)) (node (lf 35738222026797) (lf 8855301948771138011194) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 9127690248) (lf 1827023) (lf 1827023)) (node (lf 3244331) (lf 127557845188696) (lf 3244331) (lf 3244331))) (node (node (lf 1826977) (lf 102260219002920) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 119860189937748) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1044912086612508684) (lf 16040943787) (lf 16040943787)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 1581217) (lf 112155823800360) (lf 1581217) (lf 1581217)) (node (lf 118760746303624) (lf 963882476215369804) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194319) (lf 115458653700116) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 123154966347792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 927853678659469356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 12819152934) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056315) (lf 891806191956049962) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 1116978477548240924) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 1008919578308886580) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 91268592222216) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018081) (lf 12617121852) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 1080949679992766492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187765) (lf 9298239979323086733370) (lf 106115557187765) (lf 106115557187765)) (node (lf 1089999768121016514) (lf 8560054939110678544396) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 56628540153895) (lf 123159932780584) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058124478226456770) (lf 123159127425102) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13577380161132188991568) (lf 7305739406784581795878) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 918820095555379338) (lf 7084369458605781860368) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816619602099) (lf 138553498501164) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241820755) (lf 14966898758) (lf 6241820755) (lf 6241820755)) (node (lf 68726792364093) (lf 103366038880306) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99516339626117) (lf 7600869292068403839004) (lf 99516339626117) (lf 99516339626117)) (node (lf 136902151184567) (lf 1117015864970772532) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 7748461248061741924360) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 112155286667304) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 1008919579114192960) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 7969840193544191967244) (lf 16577781959) (lf 16577781959)) (lf 3195205))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1333122668064743432) (lf 109963242799148) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7315529805) (lf 136354475212884) (lf 7315529805) (lf 7315529805)) (node (lf 7986667575) (lf 8560199068592405823526) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 981894679593959440) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1387141674337476658) (lf 7084369478396991160372) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 135804250415303) (lf 122610042896472) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056879) (lf 8560181064089500958776) (lf 1056879) (lf 1056879))) (node (node (lf 12416376969) (lf 8855274910680699322396) (lf 12416376969) (lf 12416376969)) (node (lf 138001394393243) (lf 9150503894947532996662) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008927827197264028) (lf 909801898767892488) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3440925) (lf 120953527566416) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615890572) (lf 1080962874132037672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953526433) (lf 981896882375311436) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621465828) (lf 990868890010124300) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408207))) (node (node (node (lf 9597722763) (lf 79167790317584) (lf 9597722763) (lf 9597722763)) (node (lf 1351112876580225036) (lf 1135009369000722476) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 44535523139655) (lf 12818907144) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872496543862660726840) (lf 6936804527508742930474) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805715081) (lf 1116971880478834704) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 109963243061300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 7305541231908302716936) (lf 14564384969) (lf 14564384969)) (node (lf 2023615) (lf 8560280143281303289912) (lf 2023615) (lf 2023615))) (node (node (lf 972878684649324680) (lf 1080973872201596956) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 68723570860085) (lf 927851486883987514) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013431976714764448) (lf 81373255860236) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457325) (lf 14764834908) (lf 3457325) (lf 3457325))) (node (node (lf 1826971) (lf 109964048203816) (lf 1826971) (lf 1826971)) (node (lf 1468229558850871302) (lf 138551887888468) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1126030764498567338) (lf 6789167512429386874900) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 1826959) (lf 1116998268757737512) (lf 1826959) (lf 1826959)) (node (lf 127008023060679) (lf 123159933681754) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630988) (lf 101165002326036) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624270987) (lf 864770297587630096) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 1116998268757737516) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 14966423564) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775325369) (lf 828755797172748330) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570207763) (lf 1135030261064368144) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 1117002670831239220) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 630578721870413832) (lf 16711885001) (lf 16711885001)) (node (lf 8658067577) (lf 12348915768) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 7896125283639350624284) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 1117002671233892410) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 7453232280287582666764) (lf 876647) (lf 876647)) (lf 3522863))) (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (node (lf 319523) (lf 123159127375912) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 1135019264605585484) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 9932996628) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136398098436) (lf 7084360451406527102992) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12886327440) (lf 1135019264605519916) (lf 12886327440) (lf 12886327440)) (node (lf 1728595) (lf 12819251250) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 11409162282) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046450943836164) (lf 918820090991181852) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136297) (lf 123157382594612) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 765686708812726280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9482761497348356702400) (lf 118759872987196) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 51131384569869) (lf 9150566931048665137180) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 963880284305670208) (lf 139100906021021) (lf 139100906021021)) (node (lf 1908965) (lf 7305739392490930634764) (lf 1908965) (lf 1908965)) (lf 3506491))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 136354475212840) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1117015866715603022) (lf 1679437) (lf 1679437)) (node (lf 8255332403) (lf 101166210285606) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 837748701165731856) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 864786791604420654) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544200349672429731860) (lf 13556768842) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14020088513050138345532) (lf 118759201898546) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1237139) (lf 9150395794262824747036) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 7527136373262611120182) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977997) (lf 7305757404690416893960) (lf 123709890977997) (lf 123709890977997)) (node (lf 3375377) (lf 13556645962) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682637) (lf 131948911886376) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 1116998268757901376) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 8560181039900245147660) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162439))) (node (node (node (lf 9731907719) (lf 113263120072739) (lf 9731907719) (lf 9731907719)) (node (lf 102816082649227) (lf 1135006070465789996) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241755149) (lf 1135030265761988694) (lf 6241755149) (lf 6241755149)) (node (lf 16577880279) (lf 11140726822) (lf 16577880279) (lf 16577880279))) (node (node (lf 44532435656713) (lf 918813494458548240) (lf 44532435656713) (lf 44532435656713)) (node (lf 101716973740181) (lf 1008908583192444980) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 14764728412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 8560199078488010473528) (lf 2105595) (lf 2105595))) (node (node (lf 14563942549) (lf 864776895999770652) (lf 14563942549) (lf 14563942549)) (node (lf 7010609527555859234970) (lf 8855401025763917086774) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 8560262102494514708488) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 118761349382226) (lf 3490079) (lf 3490079))) (node (node (lf 221199) (lf 918834384642424872) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 113263120121934) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 8117540246923703418892) (lf 1925227) (lf 1925227)) (lf 3162451)))) (node (node (node (node (lf 9518673074317735018500) (lf 3162467) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 4362346525) (lf 13422460968) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 131956429357168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623227781164) (lf 108861583835156) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7453250302387237781643) (lf 123154966315024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745419407) (lf 13422460972) (lf 11745419407) (lf 11745419407)) (node (lf 999912930287337614) (lf 1004413777510744084) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136904835801273) (lf 7969840210036866383914) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 837755296490520604) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 7896125296833490157620) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961290) (lf 81372987424776) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658034753) (lf 8117477222917199183932) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 9298077833243826683932) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 981886979388637242) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 747674511205515276) (lf 1892581) (lf 1892581)) (lf 3326259))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 1474692) (lf 15033073704) (lf 1474692) (lf 1474692)) (node (lf 120410416455883) (lf 8855419052257054507084) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946257) (lf 7453250308979743342630) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86321394720901) (lf 810727103401459728) (lf 86321394720901) (lf 86321394720901)) (node (lf 131954281660560) (lf 138546787287084) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512453668838203410) (lf 122607895412792) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16846315707) (lf 120957688315946) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156100) (lf 1116978477548273692) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524816023593) (lf 1008923976355463220) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 93467615510536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 127555966140476) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 9298239962830412316700) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100905971869) (lf 1117002671636545600) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 8117396131735627300876) (lf 6912794663) (lf 6912794663)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 126456052375686) (lf 1135043453861691432) (lf 126456052375686) (lf 126456052375686)) (node (lf 6241755211) (lf 1117010363385823316) (lf 6241755211) (lf 6241755211)) (node (lf 16846315731) (lf 7969840207837843128358) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 1008911879311458320) (lf 11745239183) (lf 11745239183)) (node (lf 1089971177462849682) (lf 927837186387722286) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 103367511432038939215151174) (lf 778320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754468946140) (lf 7305757431078695960632) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282159251) (lf 1008906382558543900) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 918844287360794678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733389981) (lf 8560136001704948105224) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490065) (lf 990902975944425546) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730837) (lf 123156979630120) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705601592) (lf 1117015865776078912) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789404873) (lf 7969903243938975268876) (lf 132506789404873) (lf 132506789404873)) (lf 3342663))) (node (node (node (lf 13490004101) (lf 6641530507245635469328) (lf 13490004101) (lf 13490004101)) (node (lf 128655344124075) (lf 963870381587218476) (lf 128655344124075) (lf 128655344124075)) (node (lf 14765629642) (lf 1117024664016584816) (lf 14765629642) (lf 14765629642)) (node (lf 16577650871) (lf 118758396592166) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728584) (lf 9298077826646756917264) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12685090997) (lf 7527136372163099492404) (lf 12685090997) (lf 12685090997)) (node (lf 66526426882133) (lf 884831) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105535) (lf 101162318168120) (lf 2105535) (lf 2105535))) (node (node (lf 12416458889) (lf 9298023790048298139676) (lf 12416458889) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 7527136375461634375738) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 120955406614536) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 8560280160873489334360) (lf 3326247) (lf 3326247))) (node (node (lf 1319063) (lf 1116992771199516712) (lf 1319063) (lf 1319063)) (node (lf 178127595208708) (lf 1117005970708299854) (lf 178127595208708) (lf 178127595208708)) (node (lf 7315742763) (lf 8560280119092047478796) (lf 7315742763) (lf 7315742763)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 131954818023464) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147913) (lf 1135039060915486832) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449731119) (lf 81371108868116) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 109960826814480) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 131954818023468) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434573) (lf 9932890132) (lf 62127843434573) (lf 62127843434573)) (node (lf 1121531562716496056) (lf 103365502009386) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161207443) (lf 85767544438812) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 927840484922605620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 7969741112153366380552) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050849) (lf 990895278289190972) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 963856087936303132) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 1080987068354396218) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 7305676342096147333132) (lf 1925351) (lf 1925351)) (lf 3473717))) (node (node (node (lf 1155205) (lf 3539313) (lf 1155205) (lf 1155205)) (node (lf 15302295684) (lf 123159664312360) (lf 15302295684) (lf 15302295684)) (node (lf 120410282221707) (lf 9298276018015710412876) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577312605488510992464) (lf 93469628776486) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 702640716170477700) (lf 8855247882485865283600) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92484965266054652776169490) (lf 1117012562409111596) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970752647314) (lf 14966816828) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9298289549712696230074) (lf 828760193340211250) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312389) (lf 7084360458003596869660) (lf 10537312389) (lf 10537312389)) (node (lf 12416639157) (lf 9150566944242804670516) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294557) (lf 7305739390291907379208) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178761) (lf 13288210502) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 102258474057768) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135011022429913244) (lf 9150503900445091135552) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638257831) (lf 7305757406889440149516) (lf 15638257831) (lf 15638257831)) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 819754091852234796) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688525) (lf 1117012562409111636) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023543) (lf 891803991053746214) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 927851484065415184) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 123156979941422) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 14094426194) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468700348) (lf 8560136028093227171896) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 10134659209) (lf 7527109337371195686940) (lf 10134659209) (lf 10134659209)) (node (lf 138001394393267) (lf 1117002670965456950) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 891787500258377736) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326229) (lf 115455969345616) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939732) (lf 109963242799144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559225) (lf 927853686846767180) (lf 12953559225) (lf 12953559225)) (node (lf 136904835899593) (lf 111060070252556) (lf 136904835899593) (lf 136904835899593)) (lf 3293515))) (node (node (node (lf 2885787659) (lf 702640712344371216) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 109963645501484) (lf 59927477723179) (lf 59927477723179)) (node (lf 120960038027404) (lf 1564767) (lf 120960038027404) (lf 120960038027404)) (node (lf 13872528070710259417176) (lf 127554489745446) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 88520417976457) (lf 981863889644453904) (lf 88520417976457) (lf 88520417976457)) (node (lf 846777897163571348) (lf 9298023803242437673012) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 136904298930391) (lf 6272523563778688778248) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056383) (lf 8560262128882793775160) (lf 2056383) (lf 2056383))) (node (node (lf 828750302433935496) (lf 963880281889751068) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738222026781) (lf 9150449853951027707962) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474265) (lf 6789068428839538032652) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260715) (lf 14496399448) (lf 3260715) (lf 3260715))) (node (node (lf 1269911) (lf 123157785034792) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 15034024020) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 127552744914956) (lf 16846250187) (lf 16846250187)) (lf 3490135)))) (node (node (node (node (lf 873778601320824964) (lf 3178861) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1843361) (lf 123158993141800) (lf 1843361) (lf 1843361)) (node (lf 127556839325832) (lf 981896874993287244) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194287) (lf 8117540251321749930004) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000833945388945089052676) (lf 1134986279256424464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953444497) (lf 112155823800364) (lf 12953444497) (lf 12953444497)) (node (lf 1513271052884099148) (lf 14966636582) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8389615707) (lf 8560199070791429079082) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 1134992876326158364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 8855364995867386429492) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 6789167505832317108232) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 8117513251714218213436) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1116978477548601372) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 9298276008120105762874) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 93467883945996) (lf 1876069) (lf 1876069)) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 1080983764853276712) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8043708269824413548682) (lf 1117005965339295822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194345) (lf 828753596270444582) (lf 16175194345) (lf 16175194345))) (node (node (lf 918820095354028164) (lf 900819990696345616) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 100617462112403) (lf 1135039055815114796) (lf 100617462112403) (lf 100617462112403)) (node (lf 5704933397) (lf 122609103142986) (lf 5704933397) (lf 5704933397)) (node (lf 14020102025499227553884) (lf 108863597101106) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 810733704834072708) (lf 810733700471226396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622839) (lf 1135030263480287284) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556749) (lf 7969822176946659196936) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326217) (lf 13288439878) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730843) (lf 5637505064) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 963875879145603136) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 8117414146134136815628) (lf 16577781927) (lf 16577781927)) (lf 3227973))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 98961684070444) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 138553498501204) (lf 5436448781) (lf 5436448781)) (node (lf 16712130803) (lf 909818391442309158) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 123158725263376) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608782356) (lf 900819993112264756) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441649815) (lf 14496292952) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 891813888537444408) (lf 1007735) (lf 1007735))) (node (node (lf 14563860617) (lf 9150422815860589019164) (lf 14563860617) (lf 14563860617)) (node (lf 102816351084699) (lf 981884780365381686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 111059801817096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3473693) (lf 14764703824) (lf 3473693) (lf 3473693))) (node (node (lf 270363) (lf 1116991671687872552) (lf 270363) (lf 270363)) (node (lf 17248559289) (lf 123158994157644) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 1044912086343876620) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539279))) (node (node (node (lf 10403029131) (lf 783705503087001616) (lf 10403029131) (lf 10403029131)) (node (lf 11068532865973856059404) (lf 109964048203820) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806791) (lf 9127583752) (lf 61028331806791) (lf 61028331806791)) (node (lf 113643749955258445145505848) (lf 7305739408983605051434) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 720655664502898824) (lf 1134986279256752144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 963880283500363828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 7453115184498247565320) (lf 16711885015) (lf 16711885015)) (node (lf 1958111) (lf 990893080339775544) (lf 1958111) (lf 1958111))) (node (node (lf 972878685320429704) (lf 1117002669220626460) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 33539064438813) (lf 109963645714490) (lf 33539064438813) (lf 33539064438813)) (node (lf 9445746397716005191840) (lf 6272640659568023879692) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506477) (lf 15570141288) (lf 3506477) (lf 3506477))) (node (node (lf 1237135) (lf 918839882200645672) (lf 1237135) (lf 1237135)) (node (lf 1468229559387742214) (lf 981902379933450326) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 68727060930637) (lf 6936741465019331723284) (lf 68727060930637) (lf 68727060930637)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p33810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb41f850ffa18204b23b8c8410ee143f629a8b288f3f1e7c3fbc80d0fed1e76420879ca1f71ad459b50f98a062cf287bc16902da109287ac38d14c943ce08290c2a1e30a2c877c08504e143b62df85b70d2543ae024805508410a6e381829b041143a602a85c10821035e06b80d3003d005e00b85950465439e1e3866502960c5225ac3e90969439601990a521c7163c11950e18b6e3e84008824ea1bf066406582088ec71ee43b150dd83121a8c2548512a1b7086c0bb50d98d560da286bc4ef146d43562b9856f0a11434e2db85e0a1a3186c30c859ca19f0f1c0a58310907f210441f50cd8b6e1772865c2910c7e0aa2864c45108d2375a863ce23097e3da2862c6e90de21b3a861c02d0256430682f83f0896b194c25a50bf8ae63e5c852866b09d142f66fd84bf1cd142ee64c84bf19b542e670684bf1e4142de10f850302f512d608e84b4a16b061c2548510a1670f9c2fd859ca16300d47e350af8ade140c10f87170afd0dae1e2836aa15b07b40fb8176a15707d41018176a153427c10981f703ad429e08984b6a14b012412750a38ae215cc25850a18b7e16ec38142b984560ae284fc21302ed42761f481130969426e355836a83bb1c540ee50998e320f8a84bc3e90969425640d873d90161cf2849c21b02fd42460a58316a11f0f9420985b5081942362db824a9f630f0c10e83ab07c51e0e7d88782a1170314143436d878a0db2844c3c50d560db2843c18f03b142162fd808d04e5420e38386c2a103189c311859ca0ff08a403b82648b071c842c1507d91aa25c404a8a8aa0d309e4834507b920a02544d5504b96822cdc8258b429ba3374483d84511be141ee2278dd0a0f3168c1f84dd19baa11946e850779f5a1d0283ac6f10dce1a62839c14d09cd1cce2f8873320d941c6015906aa0df07b40fb8178a0db08a403d8264a0d716941f9506988d216942f7822900ee00ac132877307e51f0e40587c2a0cf07b40fb817e8eab202c3aa50658c8218fc3815063806e08ba830c037046d417e3e287578f561d5a82ec6f30dce169c321505b84321bd437385550b0141662cb85990d6d415e2c885930d6d3e5e2e08f96a0ab048c0d6505387861c9411283e2a0a31c942c0504f8e321b4a826c61507820314142504b8e121a7c2ff85390d8a18e4824c84f10a220b2823c6150c0218e2822c70b07a1410e22e85a507dd410603b8feea07f0f942ba8573082140d63929034a07b1a143458702a0770a7404380db088140e603d82628f1321243c4503785e608d601c8234a06b15bc1128582a067086c818c0d101fd06062d28f6482fb05f40f78180a05f047425c42fd877e0bf2816c02707de017439cc7390f7940ae01383eea0530f9402780db0821409e02a902585220932811c3011f2d4086041843ea03f1eb480ec85d0f05406e0f9820501fd1d6e428875aa033087480bc14d02fd030635386a50b3902f605e801301813d1604184409b9b373422984511bc137367a284691b99356e6b084511ab540560f380eca0271aa42a886d2a023061c28a500f8c2a18ea806c61504760a1a248c57501b61242805c0830885402623284671bc13d766ee84691eb9401e2d39005806e08ca801c035021a007a800c14b043a0cec0bf4fff8d4606241a74ffd878a1acc0eec6190e05076e0ed81ed03b93fb62c68fed0c193fee2d7804307fd3fe610d80fe8e73212c39c4ff7806a072c09f4ff5807e018234dc6ab0e051a5e34d86e90d2d3fce38a86ce9fe31aa43674fef8046118c07280a09fdb207c424880e9fd70a0c1264fe98bda18227f3c02f01f202ea7f2c5ef04f218227f1c21302f53f5e0198fd69fc302dc0da81c104113f7e1ac82089fbb0fbc3068fdb8f7e208e41c88229fb30a0c06f862d05553f5e07c80b681ef071407b80b69fa7164413847739fa61dca7eac66f02aa0c523e8c7d11fa721243dd4fd18032004c0394fcf82c6055c1044fcd8cde0554273475390521d4a7e5c67f0f36217441d4fc98b4e08c27e3c081016d3f162b785829f4b11347d24fc38d061a243814fbf87ce3efa307c3070c17014412745858c1e16143054fc182ca05641044fbf8bf602342204fbd9c1a0bbc7034fbb85d2380a7d7c6b306d10436087810d04111dae7d7876a892318a424846d78aea18a424a46d58daa1b9c36b4fa580063e927dcc14b066e05da7dbc57509211dbe13b8faa8e6b1cd43b74fb58eda1f3640587cc9f671b9431d885b1f63217441547c790921f42395c72b0f8d001e00380010b5a09027d7c849102d3eb642487728f931f243e94fab800e000c2f782629f53053410447e985ea08ba398c7310fd13e9e00088198b560ff2396c72d10311f2639687c89f4b17b42154fa385e608ba7d0c5a704651cce21587330ef11f5e088813e8e671ccc3eb4f9f8e1a19ea7cec8490ed51e2e3c5877590721dd23a6c8330e993e6e0a8814f003d3e660a48147003d11ae302809908d53e5e02a824e9f2b15c42178490969b1e8c42e884c87a70eec1e94a0782220b3a4f7c09501d1278e4f1832b063a0ca44f749e393c62d3418f8a0693c70c8419689e29f27084c0a5817e9f2306340c884429f1f114c2348ee89f1b07c40fc81d89f1712f477a4f898dde1b9c0c7836a9f0f125c5f54f85809a01441044f83806a04fa70dc4bb0982386a7c0c4c307d9) (ReplayFast.packedGroup 6 0x84404c917ca31f04dc8b9518d8a5a2cda8c5c4f9202d45260c89148a3131c5c2a9912ca30f07fc0bb45158d4610a428a51859f360c5a3a8c75101d9460e35a852e89a719740a184d2a303052c18a517f818a45f61e9913701d944be8978638a2f7066c29651798ec621628bbc1890d460d423a6c1af0e9a03b27c0cf81167945d60c48514a2e704c400f503b884e10bc81d8b36a2e307c40ff8178a2df030c06882850c2e2c828b6c5b722d70124126516983fe05ea80ad015035d3e067c091098e4244228b3c72121bd459630f8642a2c716dc12651618e160f4a823c74f0ec2411a8afc5310a8e2cdc34f86c2a21b13b40f084f906762cc457184a9224219748868802a08f411c074515d8a062c1a7c0cf811679456e0c8852ca2b3184c24051518b820f927c0cf8122a22c1c2aa8219229d455e0ea915583f203fa8a8d1090e4a1c5c1dc50f9844615f487c8b06a253061c29e904b8d3e14527c0cb3d162644243828b4106e21c5c3928b4315ea17fc7c088b9042212741e987af0f66205441486390dc244a43624f819682442438286eb16261c5c3928f8106e245445838219229e2d045a185ff0a96412c3098b2101a23edc24984270802454e8a68b30a2a32d0488487050dd62c4c38b87251f0208645a185ff06e2125c5908b0701a23edc249842708022cc48a6914f8a0615f28a6c5310a962cdc594869f09521b14287914b8f56215a7c0caf5168617fc1b889470a8a44fc7c087aea29310bc2965147843e16028a2c42f0921450e350885f0c2a0984892c82b203a1e8c8928284a28308642aa85808c7b100424986f909d118de31e86dd0c6d44fe107871107a544f62a58580a2771b143708638a273030c0678ac30c2a098414251378e9e1ed2895c557225544268848b3ca26b00cc11b513382960d22898c083017d44be3db8836a25b088c2c0512b84321602894c53f1651449e0e88580a24b079c1a85123a0f201ca890c1870d3e12a4289511f8c2618ea88ec3d70771446e2a18b28a233185c14351178b6e429288ac0ef0ea218ea889c1af01e21d363a6875e8e631cc43e051118d3e144a887d0490d8944363fa84d0a21707fc0bf5109960e437e28190dd843e3f1285ac0b303a942462d38236a11711e4239842f0abd41e6022804704111e063c08858902707ac409507181da18e43a8c751106d414630e8492a08f079c0d750458c3a190a820c40109d140ee34f880aa073031c0775011806608ba804c11d0ca60b427f0c0111f77006c09f4f81902a1b2214dc3c905353d7601a8fe093df0f1c848486387ce40ea430c5692169217e384904690bb40247ae485b841a27ba428c57121bd213e2b490dc909711a48384849804e41e20eec6a703b91cce03d873290830f0484548398ade4142419c3bb208920c62f89038901b09e4820480b8ad2404207bc02f01ed201e17a8fba856f08ac15b43d587760f52142c3c105090996114826484c708a413142ff877e0bfa121c227048508fe113823e8483089c120428787820a1a15dc22b05750f461dd83d0879f0eec1e743cd87760f323dcc02d1f0114462b485108a2b15a428a44818ada1202287c5690a1d1d663dc87588f6f1ee43db47878f721e1a3c0c7b90f011d463dc875083d720340f54761901a1d823ecc80d0fb11eae40688068e9f20343a747a98f561ea23a2c7ab0e891cfe3d5873e8f1f1eac3c747eb90161faa414c83310611e1641987848efb20cc3be47ed90821fb23cac8410f291fd642087f4902b2144427480190a220023c9c8510f251dee428877a901f2174407472f90ba1cba3ffc85d0ffd1fc642e87f08fb721743ed47a390ba1e8a3cdc85d0f351ff641487fc8f4320a43d047e590721f923eac8390fa91d0e41c87428ff7212c3fd47e390961f8a3b4c8490ed11ca642487288fcf21243f346e590be1b92409c8630dc9204643086e4901f216c372458d902216323b4c80f0b191d9e40a858c8ecb204c2c641eb8ece07aa3acc76903d51cbe3b281ea828b1d640a2400f8e5e003a394c729001d436623c8442869f0ef41a74351877a0d42289c5690a25133e2b584ce89a315ac26844d58ad61352269c56b09a512162b68484890715b42414e1b8986386a853c3c521b1160e2b78582a1330f0c84c50738ae641ca84dc3c5213541b61f490a69f630d047d850238b82408a817c5f120d940861f39020a017194c8174fff87ce402a7d7c3bd1ffd3d161f38f449f470f147d7452780723e8a14ec3c9053912562ba8494897315c4293444587ce111221fc3e7087d10f61f3843c891f15d4247448d8aea1232249c57509250c4e1e38312862f0f1c18b4319878e0c62258c3e909610dbe1e2836e86d30f141b44367878a0d9a259c3e90971103e1f484b287cb0f9420744eb8ae613aa274c57309d1139e2b984e686230f1c1884315878e0c52208c3e5082110361f2840c88130f94204440b87ca102a220c3e70881110e1f38442896f0fa425b44e38ae6138a272c57309c90f8e1e183e28aff15bc2bf4f958c3a3e52297c5710a5d14ae2b8852a8a5315c4294452d8ae214b27c8c3e71f2115f62b7857c8af715bc2bd45818ade1602874c3e521d1439e19f90e6a1470fa48514fcd8ae63f327eac3c71fa9441e026824ca04f170481351059b02391413c8e28a20737ec2618e6ea203)) (q (ReplayFast.packedGroup 6 0x317a8bdcf7f0cea3c1a88fc5c5223d45de30086c8a2eb0554275516f8cb219ea8afc18b03a53d3e6e8845308d23d3a8aec11b022e08227a5cf4b08a637aa8a9c34102ed45360c783a303a545264828499188d44e61e2818f0411446e0c7836ca21b238c60a849b17dd2b0e13886211585442663789050936311a87ec62901b6124a598c143166143ee1ba826122ed42261d39088a1f31a8c8ba50f5831e426a82dc31d118941560c3853720a92ca6594819b22f60db22f2c1f921e20db22f1c5e30b1e179280ac20d0e9e1d8480a503b805e02da7c0c03d048536fe2fc82728d8b1a7c3624b43856a3eba5a0c15509d12cf60a684e8966f063c0eb4b318cba0bf2594c437033214b2583c42f160d2c86384820d0c0202548384813828619744094b13832a0822583c6e70dd62bd629681f91f6d2ba68bc81ae8f4f1d843d34ae3806a02da532c14d2081251e05088b98e8a1f123c1c72d0f7911ae3c18a6508d62cf4432c219233511ae2358a650f062cf410c912b0b022d0c392894688d72d0423588b90f0608545328b07229e2cf2235ca650f0611ac7c08865093a126c5898b3d160e2c8410c912b20b616042be8b430e0a1c9427a8af516622ca410883d30f6a1eac8a48b370d3e12a429a8f1f0a26213c805818306d62ba2532c783207622e487a8a6515c636fa532c78314ca36fe87e8b4294cb2cf481d88b90f0636fc589821521ea0a9457a870b14ca181487c8b2101a218747db84270e4245347e284f9166143e65838b3d0a96160c59b84f50852454a87ac783167a2c1c8958b4321ea29941c6848115e943d63c18dbf16262d0459e912b168617fc7c08f30a07736fc589878308d612745a08b3d160e086428185829b7f1e0c2aa8b3c95c70a944a3d0f515e91e1e0189079003d1e0e3c1878721f22cf23c3c787167a471458347878f0e2d044a38b06958717ec7db49df8b7a0f924a3d16716791e1e3c38b13128e46fc57a820f168645843d7877b0e160e3c298878308d63e0424b85ff167a2c1c590919704461a74350869f15d22cdc0cd836d04be01c4818809104fe29923c3c947237e2bd41078b43071e45fc59e47838f0e1e0c59e90af160d1e0e3c3846b1172277c58987831679277e2a98b3c8f0f22e48df8af5128e3e045a1838f0f0e277c58980970a8a02f46df49df91721e1c59e89df16821c848a349df8f0e251c8df8af5041e45843da87610f5611ac24d8b2113be024488d838f041e40ec0d791a1030e463487d8ae893bf251c88d846b09362c843c38947237e2bd410791610f6a1eac81d84748f0f2cf44a391bf15ea083c8b087af102a1c2c1c7846b22be2c4c3c1c49d22122d02240c503206911ae831848121fa1e0c57a8a6508d6120410a8f8116861c2c1c68db9167a1e1c59b869f13be2d041518721233e16047e28531232e1b1459481df10ae1eac27c851309522cc24efcb430f062bd4532838d1f0246f23c1d063090243f42358481042a2d0c3c1901101fd1f7e0a5817a8f0711ac1528b41053e2b0c532885f1056407430087090782277c24082151f02219406181f90196033489c916f0f06074c574825f15c60d9c1638039003d1e1e0c8854b03b1120659e910d0e2e11ac24080fb22ba3f12240ca65235e2c4c4a3809b221a11ac7c08db907160dfc57a8ae904421c6484c829f0d562b0c59e90350b02152459b817508d63e0407f9031018607e4590836d0902097c3ef878722dd471638b90dea35f11ac8869189167945ee138826d0bf645ea8cfc2791d1a443e117823100263f4a886c947168644345898b431f0229941cb86051e35443688689471f0229941cb91aea21b251c88785311f02083c59e8af50a8e414c81a8b37221a2ca2887c531128e11ac59e8547166e1a7c532839722fe2bd414f82a51586443c5a0517fa2c21c2c3d7881522bd443e3008709221e217a8bec6a704e511ae8cf846b21fb44ac59e47d984be0db2235d19f14ca3e045a191c515ea0e3459e821908d6160439091bd168111ae5a191c515ea22e41088a65071a1c2c87e809122fa031c590917f1586124459e842707a61ed43ec919f0a6215542358b12a1fb29945a191c515ea0e3445c919f1f0236e459e809921fa2c4a8e2d063233e085c5a18a6511723e0459e90530e4a40d42c08555162602646dc838115d2063c0b681d2a33f299445c8f81128e02548cf8b43237e2bd41c58db9017a2cf42a986d4a38714c438b9146a383154c2c0519f94ca22e44a38095233e2bd48dfcb3d22ba40d28dec6011e3546ee10c8555233546e6254850ea1fb08647c0855503b2421c0c88ae9166e0de487e8f16a36f0cec82951b587a606bc8d9c7610f6946c606380eca33f22e410691610f6a1d843a7838f233e03b480a8ac3018e151429e8b211626451459b51afa2363c5a895c717225546b60a684eaa01b169c2f04351830a0d423c1c615201a1e0c31c51ab8316063400f435187060d428c6c183030e4632185c20906160a723eec8010fb942260c7908889070fd424151918c1a209e3a288268c2f1c2c1c69190890310a430b8480a353193438151a7842e421a8d2c02b0149468e062861520e146860c28377035d45861c79160a33f0314076519d807205da1a8c6a106a1466e39085809f5315cc7d451998e16465e1e991958d8a464e40a87aea323) (q (ReplayFast.packedGroup 6 0x2afc28685270dda073401b86f50ade1bec2b8869308e232842af858f0da20bd483044718dda1bec3498abf006e33b42b9857508e23eec20d90e324c13eee2b78c1099431bd4376856f0ae205ac2af90d5083e1b4481f82f51f7531b623e8bec957f115c643450d8dea1bb43678c9908ae14346438abf179733c467486bd196d2afe17a90628a1b326467480390fd21432521c2cf06dd143637686fb0a4e1a4c521929919b6143465b8ced0dfe1bb46788cc9254e32843218cd104ee18cc55f4a4383ea149c37683e30ae231b45e58cb10ae20cbc5214fed82220bb41688593046d338e177822e8ecf042c324876698f700e4119445788ae32622c6c53d18a5115e6768cf108ae16349538ca108d200ac2d083ef0bde09e403b8469005631ea2c6c58d19bb4a9c650458d99da4a6466e85a119d216343228cdb097a19248348ca90696044417682d099bb33b4425c5ad0b5630ba2c6c469005617bc13c82290b1a1da47f687430f7647f42a1884a99971e4c1704caf807208ba647c47d256531ee2b78571195d115e6648457191e338c63d85ed00f211a40158ced0b4215bc2b88ccb195f1f143df874510460294306819f254132962d6803d04ae090264dc2f50da131ee0158caf18f6326c66292b900f233743dd87c50e8a00e4652813f033e114c0524ca582020444394822b1949337695c8039046e167c6654caf99da05a465786ed0df605ac34c8cdd0cea333437f86ed0ade15d4321910900e2304265cc5a307dd326e2b98575007e00f465c90e919354ae637a86ed0ade15c417a86d10272157a671ccf104f632dc6478ce180721fa266ac4731861334e1eb82f10771332e6648cc388a60fba45cc8b907dd33061eb82b0992700cc15883a9045d323e6498c8f19da114c04886ff0dda15bc3218c9108e618cc618445788ae326223ac03d04ae0182238cce10cea32c222bc47508e2332467685a32532336c233802b097a115c3e883f288e34a642388cc10bda3352238c47508ce12f4048856f08e23082617c5730aea327c8748cbc985704441684475998611d494c8cd319da1bfc37685730ae2338c22c8ccb0c8618cc6178c2b0952308a23ac09108e94ade1a6902e902320fc40852b588da4082959c0430b5e0ff2007c00f0faa499a958c59104e54abe025903ea55b166416752ab8ade317a954c6f50dda1b3a953c5710aea4a9604685fb0889049e0148107097e049c951c7530f82212a950c6b90abd4a7e00c80b6a53b15cc2b8929489e313c43fdc7fb0f794a6e8c986c2a53315cc2b892978226103a94ac3e920154a4e1778230a523012c205528f80e20ac2946c6b503360db28cbc70b0d3e465a91ec5a52479454602a9150a5170e9484d52898e361a6234dc7150d351e0e3c185caa2ab07b48aa5287869609ca942c043048148de34785e088af01e422b9236a50716d420652818b3609ca3f5c7eb0f1949fe38d869124fb1be432144b98d5212e293dc5fb088549e6144824ca4ef03947b2527588c60394053527380f211640505271802609c2937c17302c20822936c55b0322159290ec5ed0c664872933c0790bda499a935c5ab007e0ff28f7c5ab23dd41fe2f7827920fd49a635586d09f0316b47c0526788b210aa932c46907dd498e045808d06d945d63379174a4c31024208804b0849497e38783d124aa19ea92ed1610e5e1eb28dac20f2369496e41f875c895f042c32484aea4b30414092525786f2296a92ac7b7108d484623692108ecf0aec3c78766a4a71c3c33d88470f6e0f52928c70f07a9493e1c78a7ca49b1f143ab8126a4971cd43e2524987062dc2923c7c50eae04aa922c015003a02ea921c5ef0c11490600c80baa47f16642c985e0a47b0fcc7ed8608a47717bc3068383205d48e61e483c3055d48de286842ca45f16ac01f85cb00be126c1fe51ef807e48ba64ec7010dde32748f752358c66172a919c05f246342542e5522f88fa0ff23c5c34d0f151f2623e8fa50f923e9a916c5ab0b9548ae3e4842aa453190c157522784b2009c912c7c50e7e0182911c0110465484e1e283c7079209bc909826c96c70c8c5b152218a2e12c204ec7410139487e03b80a0a43b11343044c9da42e327290dc5f108552fae5f5849911bd48662e0805504a1485e1e383c9211948562ec8690a427165c00c8250a36746cc0d652118a2e3ffa907c04b07c9483603d85f10859482e03c8fee97270ddc1c78b92a4130e0c53a51ef87920f0c8f75207840207cc0bb478b80060014132878b057548161e283c923f1480e137826d240316440098232a3db47b47d051ffa00e47ba8fec077014947ee1a685ef20fd1e7e3cf919ea3f3020413651f78b5600fc1ff51f589ae42728f9c5b507c947c6324810b095947be32182a8a3db00cc0bb51eb859a0b2c2c98015046d47a61e383c923cf012412451e5877a1a8440751e3981e2fac24d88dea35319448d451e1812e08340d751df8e4244b28eec2230b05476e87e8444a3b305340bc51d7810e01f423951d5807a009c03091d38e720fb28e8c19b0d6a14aa8e7c71d0d29473606580cd003d472e0c6818b239301b4033801ea38f087c8e0c7172381216e42d91c5a26e0f528dfc6a1069d46f61128838a35f088c7e2519f8cba050c17f47a58f3a1e928c6cf9b003e0afc18a50038102400a8bfc53d0a6e) (ReplayFast.packedGroup 6 0x299208ec11d096d2296452934911a1229682d832b064a229282dd05b08d54fce09c909ea78b0af49e2836aa7e3196c192933490f721ec1c4838f10dd21ee43d83871175015e2028056a6e31bcc37c9370a6b7083c99a532d8e021bfc37c831904124cb438086ff022a4d6a9f7cf0308d236c29f6c70f07a12dce4b48b7307062f429f5c37912a94fa62dc8410a7cf1c3c5e653358e1e4cd29f2c0cd00ad2d9e32c865b16cd2f4e2dc84088c57163c3154b7585b23aea4b5cbd312d60e0c5ba53e386562d5a9f0cba7175e13bc5d253df979a2ef424b8bb48c5716443154b95830e06145ca53dd8a8a14f461653db8b4a4c5a9ecc5f308814e8638793a0a7af1c0437f93bb80fe01f41044fdf8e021bfc9dd90ef1fbd4f56027840ca7a717d413853d1856a2cc29e7c41f084a13f420853cd811208229e5c4fd16794ea67cc93a9003d4f26174836ea78f06d405f4faf85663eba9e2c1f706294f0e0088019017d4f062ab91dea77f02f46f053bd83de0c529ddc5f504dd4ee63fb87b4a76f00dc7e3531587460b1498a53b5870e41529d9d26108354ec628291dca75f0dcc4db53ad8b62177a9d5c20f070e0f429d4c13302ed1a0619b86809067083c1c7883324aa4e229d3c18306dd4e962ab83af0da54e8e2cc859b0c554e862b685150d461b92273c1ef09cd4e7e18a831302a2093297bd2f706d54e6e0cb827085931bcc37c82c927360c628bcc54322f14e7696a84728ecf08ac3b3539b83ee0dba9ccc18f07460af41b553978bea32829cac6f30dd60ebc3685393a3ca1a841c19391909a1b0a9c7c56b22421a7c372c8010dc94e362d885dca5831894960538b858a0daa9c4c7070cf5248e1ca8922a70f066c1da4dad9df211a46d65385802200649c1c1bd017d1b6e19280a68d030b048c0467d8d021b6c33e5381832212da9bfc6eb0df20d14349537d832207529bdc3790d421b0a9bcc0dd04114dde09184c6a6eb08ec85e5373a12e14ba9b8c52f03ee13aa9b7c69f030e45e6361917903592b461c7892a959b2b3424c8ad0a6db025c492536b857a3f529b4c15506314d9e11291c0a6cb0eac9a653638286134219ec33d0d254d861d083ab05a11f363e6919ea6bf0af4945535da1d2107a98ec03f263a48b2537c65b14dd4d6e08c8208a157165485553598336064c25b535782aa0c5a942c83f0ced467e2d792849f973f2c8cf535582324cb29a9c20f071e20ca9a8c8010f5d4d3e8ae84b683bf061c57486c483671a3c2f141b18362077c0d9534d8de61bac368534ba672015431492d2a69322f419088a693db281419289eca68f0d1c2f1532980fe4ca29a2c04709d54d0e1779010a683308c3008c26a67f18043018be4a67b1534367533b83360dba99cc05504991ce639c8064a66f18043018a248ed716b4652876b0b954cd61e89333a4aa19fa998c19b03220eda997c05309be0f92996c35505a14cae2e5876b04854a7e008929ea65306ec05b4ffb88a240aa3e6c76d0f9a3fea993c07f037602fa992c4f916790bfe3dd872b07fd078641d88470f361edc17f81e107a14c8e1ac8272a6430c944dc531f83a202f298ed09500bd4c6e00e80b6814f196c33f40a3814e000c0515317804e4c5a98cc41700964a0a98bc05f0e7240aa98ac18f06d54c4e2368f4494fb1f0c9744297852e18aa53aca7507120dcc53e4a7594ea0df45445311810202ea987caa714f20de4540530d822a0b3a985c36d2236065c05f4fbb804e00f46528fbb00bd4c2601780baa60f08540e95305938e28843028a4ca6070a0c65253018096103297fc5ad0b96205c40d8f9d0f86001c1f752fd8f060fba97dca09072e244297cc01904e14bde0448270a5eb438c3dd485b8422216a7eec5a51fb9330e0158cc2a46b168491a5275804649d28bbc70922ed2ca635a8b28a2870e048a151278432449a431c3c910c54b762d292dca593046496451018b46440234dc3c50d3548762d0921ca3f709dc8fd5153843a454a28ac1890a29448629b912090c314dc43052e784f24b9a979c38b227d3e0612b8f80a27b086489e5161841e45828c5c21f231520e61108838906308a441852f180663e82977c0d120a13ec638c8fb0a5db0ecc975c3b9031e0dba974c5a320554b9e03b85ef04c54b96086813e968319bc5a052e38b6216cc38152798b6e49e2970c65b05f94b7e2a58864a5bb11441f552db843215f296cc05308154b5e0fb81ef03a94b562f98444a5a716e420652d1809e0822967c215019a0822966c33904954b2e2d68240a59307f40fd92c7a3520b42962c57501a20822961c46508a23c3a960c6210b392c1e2a3842f160e16040f681f10a5a4afe3798fb6a57b18043848638a577022c28f8442a573020413952a78dd61bcc36752a1843621448e48b138ae22c4a8d0c21707c542ae7cc8176a147083c8d04cdd99ba3322834c47d07f1328e08381051945402e19d817a993f417c09646fb85aa08c21f4c1210ae615c41f490bb193e103c8518015003616642c99069046d0fa609082030ae61bec2b890bb193e0fa480590a321560c542cc90a49feb00947fa52878da2157a8fec0330465438e3c4822b0ed20aec2f39286a1ab00bc07c8072a0d30cdc12750618036093a81fc7bf1046181a238c12108e13eee7ce8736994302041384abf8396334a286cc9908e3)))) (q (q (ReplayFast.packedGroup 6 0xe0c4f849af86f226ba4cac99516e5462610d81392396074a661c5a319850a5e2fa8296a1eb1c349f346818cd21a02740c6af2629395e33793569937170499c4b69874e43d25aec27724750c2e1e4830a968f012c9a246118c22304228aca2f16d22f0a1d2c51500ce01b4a0b93f9074a5024a1390a301be1be481289ef2696326a410c6290c3a0aa21d2d42728220e9431f92f2874b50443758515225a15248c480fd01ea03e49fc90a30d72037c38086ff0df243ec0af806d00ce082481289ef0466167c2c8934d074a2d1c045808910412d1e22182731043373441089e793ce2d745a38bb696bb0c8c1978b5c9043373472b8f07285e3a043198820a823145497886f927f2145407c80fd0e0203d437f815f041201b4a1390fb254e08cc00b91cb2542164c2ae8473172a50844994b47864e2d1a72bcdcd1cae3c1a9a5d41116af2d5c193832f168916ee2dd934a96af2d5c1918bae993750ac35c8c9b1f4208cc2cf8591269a3bec1d28f0728620a341375431a85e395c31994310f7e208c30385ef1d1150c682187b9005635da6e6cdcd1bab11746ea542f8b4a50ba72bcdab1cae3a0aa17cdb11cae3a12a15d42b08ba11a46d5542d84f23a0aa15ceef08be36ca1f5cfdb07d5208625286070fc620829fec46708b636aa308c61117ed44c62369130950317cc21e492795024ff44934dd588be11246ea542982ba0822a13c0710a2950962008b40a847130c25d8e1ca84316e42439300a83f01248c8541d8a76314aa0dc08b0a460672a0ccf6b097e3892a0bc0f90a2b14549fc8b9f1936436a4f4c32513d15056111903096972d2c5b4c323065e2da2a09c5bb049550464fe8a19064a2792a07c31705a50a5e2dd82968b6316c4a06c5a70bbd3a062f685ef1d01502e69582551a21500e682825519e950064dc89c9064a26d24f3ca2313fe0c944f34d1b9cea35c412a8d1a9ceb09641298e74a7e3350c7228f871e054e362d3938c9b9f118c2268dcea0ef203483b92e6a72b34d471d82571dad4e1606780fe96972f3c1938b4aa6eb280c4f58325148d486e03d921aa6e312f46b250a384420eac84c4ba39f32436a28ac515214603cc07d86f30df21c0437f9065083e186c30e86eb272a1b4436783a5174529a6197832714d14d9608384bf2185428e85190049ab7356c224845d1ab9397e2248e5ea32316ec12650258b764092855c72b191d428e37586f30d9e4d9415486290b1e03ec079934d074a4e5428a9007083e2e8e5d193ce9f0f095c7dd4d3b897e3bd25d1c7010dfe006400d8053278608245cdc54d03392d9e68784bf1ac92d3e12b8ac588ba4f6a4f6c7bb0f8e10b24b9c5c511a518462778c008a2b03ec28a80ab01621842499d1ad0a11184680293f9193642aa28ac6f90c221bcc38086ff20ca14549a682ef0dd61a4c64d80fb1d49145630882a3054a1bcc37c87010dfe419407d80f32782477c2988549269a145417790fa8a2b4d341d283710c364f0c126861d0df202444b9900505de326c1748593273e2e544998515158a2e949ba8b448a2b083c28a832f06462d5a499c97512664dd44a64973943227f4489940313e520de1bb94008c733e1c5ef462393da292a308c6110c464d32313ca1921ae283a311c2ef193605f2308c6111f620aa431186270c523d1407d80f30dd61be431c88372322401c34946398e021bfc9539385068a0584284820926e206f42ae461181f61bac30890a3235e160427685310a922e6c14f86230c520a447ff934d06e20e9431c883709f214142f193f921b6052c5b38973169e125c6ad8b7d96fa09641298e6296fb3bb412b8e3e969f2f8c5a78971174217149ff46399416285c4dd86030c712d467768e3f04ae34ea4b9cba312e62fbc5a88b7d041e17141bb93f096cf2d9c5d652f38a0a178a77bce411dee095c69f4b9b9f620aa241bc16d02b604e45cd463993fa285c5068a0b1376125c31c88370f6e4bcc50a912b12254e1638086ff265e4b4c9c2820895932d3c5ec93751591502637586f90d294e867cc817e8e7340ac01387389caf00ac72b519184363a9208ec6530239326e37986eb1935395e2f7827900ee46440504c09807e00f472b4b67877630545b38bed17c230249d08b84a80b50144b18a7f06fe2db2a03c4fd202d5016a02838b06ee29daa02c92506ea2552a01c70f280306148da53ff841e4fc29b8c7011f52146c9b84ea582ee05f40a685089707061c0c28b829bc3378478d82751d494ff61bb838b14f1234e38788d307a94fee1bf8b6ea74b457420750a38de61bac9d24f879f0e303a5cac7010dfe4d3a28ac3cd0f6a1eb43b085150f461c3c5ca91b52146061c5c153f985de4d329ebc26115954e6e38883d48c731c4431c52e1905218d287dc6eb0df21a4a787d0a72736426a5cfc1ef03fe03fa5cdc17727ae04ec05f4b9592f2255449990fb1249133e32c84ce934f116c2248f0e932b26541bc838f12b526565cd83771359257e34f81870a7a144a28ac7ab0ec22e544ca895f131a14544d34b95972a06ba4d8c9b106f20e3c4af49b193620ddc5cf4f4f843e1bac27c8fc4869f4b840f2834e9ba337442338f4ea4ab154c23c48d3a4aa19f2453c8d3072a229a9fbd00922e9090e0218242a7eb152c8ad5349805e02e2622c499188945be92a916ea0b713e40bd4a6589fa) (ReplayFast.packedGroup 6 0x3a5a16ec37d05b94d3e06d864b269d4f361368085279952f628c84b0a97734ec7034ac99592282aa5cd4b91bf211746f152c3823a45d261bc70b0e1e30da4d3c9a725863c6aa42c10b290952e622f94a588d23d927a5c45f08d23d827a0c6f9283e0c5a5c6c45d29492a9e5c68aa706f229e25c6c38d06ea2e326e7c45f1b9d376e2d285a31efd373e45c80a288b33d2c6e78f4108b2376aa5bc6030c0a3182a5ac5970b221772a59cfcd1f2d52c65a08c9b1cad52be195838905bd52b63328314857f0afc18854aba356074aa20c701040a1bbc0f983c907860aa4321900728820a9aa54d0072881529e2d685caa94b217422f845b1be1528e01892e503723f3a964c14b078e1c0c4f78319066e0d8c96454a18bde1832a4fc0391f4108a611480770e51251e24d8aa88f23251c815434f9c0612fc7624195832a047a16ec321056a1a841a7879105b90d3e3cd87a3069d527664d80db28e11b8636086e10c69200629a884e8fe720043f9549b8b6a102295fc4fd20e506660cc92be894300bc2505499829a525e109817895d32ba436153ed8d86464c9f64fa588023e92a4ac549228d524e1928832a923066c35a836aa91f0d1ca46c21d07c5522e42c87b707a5237e5ef88df093a303aa43c81f2485410637586e920814eb62008a650df2123295fc195003d46561a2817ca30718749d6517383ee07fc95f852e9f4f07e4244852e9f4b139427181ff0df2124a677c215206133ae10f858289cf44bc33184e687a346541e84ce78e2e4372201c4030c4a124a66fc1f90a5d33660cd91828d5b1ab4358859c997718747db4c9781a2124a642c289193531de01b80b68fcb1f943e54bf38e2e46ba3e9c7e30fa51ee638d86428e63020c7f345db8e42190a2cac19f0251159e04180ba89e313d481a44ab85060aaa250c083003d127e03f8fce87f316541fc43fb80fa020c7db43f98942325c016856d093e337c1fc8ceb0b4613c21fcc3f90942325c016856d0ad6104c20c8cbb18fe00fc1fd87cf0e7e0174072949287f312ac66f83f90ace169c67545678ada128464b802d0956337c1fc859f09e352341f744ab8942325c24fc56b098613c43dc43f98942325c2558cd9005a15b42b38ce7098a0fb43dd87bd0e561f8c24f862d190a15ac1fc8cbb09ae2fca2b3c4a1192e12ac66c8c770ada15a42b587310f761ef439587e3093e18b4677863319d6159c1fc8cbb09ae30042a38bfe87f315b42b583f90b52177a2b3c5690ace15ac5ee8bdf17b614642bb84f70bb51cc62508c97005a5242255c02d097e0fb439885690ad6041c25541138226007a663c72120893216a458cea8b2b117467744a1894231fca4a8ceb290e3214a4780390ada03e48028cef0b2a18cc24f87e10fc61cac3e387bd20863e947d38cc71976020c025917315c55256a439493a00e3212a43d48718fe00ac22f856d19de410c3de87e3093e18cc9788ceaa90f00ac22f856d01ca524a250c0390ada521ca4a8c8508be12843f187bd25d23e846755495804e521c2b6948f292712843f187bd2923410c677548f8072116c2248ce7198e073489854878ada037c0728c85200e521c67592e9291b1ef43f1849f291718cc6775487888e116ca4380bca913009c912d22507dd521e0e68ce6a90b192415c548380ce424a216c5ed0859489e01e9226a90313fc032547f89362c72a3ec033009201ca5f5cbeb17bd51ee2a491bca8f30f1c3328702a4f7023493d547180aa51c2a3bc21f0af951d61d786d4a8e7174c2e6859c9f0b3e14128536d81324db2a38c5c1081919ae33584e89b7f0d6c6df546f8b2e16442f047a7a3520b321a8c18506a21e9c8f0464b8c9e192c381546d85de3f22a35c5b7049d2d3638386a106a22d343615469894a519e3f287bea2df0844387916f07a951961068397012a06baa31cfff0d6617ec1b646bf8d3e14d435f546184220e341e9545f8bb2190aa2ec135027a035aa2dc36b023e1ad435784b0a233032488c545984762102a2bc21f0e2e3f5427c8fcd0afe152408e43cd8eb61ebc1e654558cc2197c2ce54538e3e0d0ca2540ef842203ba8e7c665067e473aa28c33f13dd4106200904103fe124aa27c5d9251103be8e280eea89b036c31494350921512e1d491a0a89317442eb80c0a88f1c4c3675445880243f2a21c6e30c75510697880fe904f161441380a2a87f187438a864325e2034430e8715042a03fc0578fa10c85019633184e880c701940008062a87b0e8c88d543b94fe0cbc54c543988122f4ca1bc5bd0e05176e97185daa84f1c74282857ea7f312f47b543e7826e04c41e480d7041206348c74219a7f2155410c9427286e033c07f83e70afa05ac8e581d4a86f15548de91bb05612bee24d8afaa86b421414e54338aaa4b6aa18c04f0815509e2aa91bb284e20e4154542f84220f4aa13d1bb055550868e280eca82f052c0bb48d38422234a1f3c3e708dd04be309812ea82301cc022804b09254fe68dd80b30aaa46f4158525787ca013c7db4a5994b2495c53353e7809601ca4b9c32f12e54cce99983d483bf08341cb809503bd4d5e2fb843ca68b0ea41a091a0a6731bcc3738642a62b173c2ea80c0a5e7174c2e680c0a477087c282912f8e3a3f12097c711225e0f3a094c12f000a04a2487c379121d2dce4f9891306ee27f24f8c9111412)) (q (ReplayFast.packedGroup 6 0x3c2250c01709411ab600b86ac8333005c0cc54ab802e52aa8d5c0172355512600b9448a5e7005c9795455802e5152a2ec01728b90f9e00b83e6a30b005c8c25315802e4c52a39c01728e54e8600b93a09747005c5d153a9802e4ea2960c01725814a8600b92a0a393005c8e451cb802e472a8e6c0172399463600b918ca31f005c8c75003802e400a840c01721011e1e00b8786a1a3005c86840c1802e03027cdc0171f353e6600b8f98803f005c00f459d802e16728a7c21f229d410682090dea84f14c4a1355ab8826177a41cc5471071517e30e945ea8871714a2155a98b4a40b2ad3c3a52b25568ead18472a513176433184fb251154e60fd953890031c2c40055a5871e5622aa0c38d2a8154de2d29536a9870a347ef42c783260b1aa5ec64f2979520e19d94c2857f0524a41414f829e0afa273c4f709cd333e1fc8cce81af005c06b536f8a7a4dba7efc5f51fbd4dee385937aa83b1504a0e405781b2015a9dac20f27691b6e38786daab4711e4ad0c54f0889567e2d28606aa23087ca88559d8faa486aacdc14b0631133632c880e890b15b43ed91e50e5e1334242559983de0f8a84cc21d2131565e2e2863aa9030534a405595875e547aa30c70b28c1564e38a8642a8bf1c6ca2f40ef818e03baac8c2112735563e81a82b0ab1b151c222558b83fe0a72400c379285d1fce3f9884e8fbb1974400442988521f72ac4c53d2a7d449638780ee8d93005c10d8137231e473405480fe8d8f1b2436c86c68c6b098430a91250c69561e00b92f320c9456637886e9073a45641b542c7858e0dba8c4c01701f24622ac2c62927b1560e26b9150ab030dac1b3957f8bf23282abec2890551435e86b8a2eaa5b304c4bd853d180d3bce26284bf1de50fc601683f0a49b00b408383f1a49a0fc2a11d4232a594a6e385929b079d263e1c4898eaaf7095c85e5579802e1abc3599472aaef34cc3248d64aaeb3d643248ec2aae714dc2a18c6a9c1336e478b81a31c1155c6107820d119d55be1088968aad7036cab5556d81b60d1cab5c0d1054d14a629785290d521592595d041208924fe49f8389070e268249fcb2b071e24faab4d15503a5559e1a382b0a42b1c6c90a51cf8a0a473aaa8c65d2aa155963898692aac71c7c38d82aca4bb0eec0c3925caac30e7c8d0555f865645baaaec21d06761c641d083e2aab71eec1f7555984aa399aaabc65b06424e22aaac4a909a20794888467b8cb60c9433d54cb830e14ec1c594ca900355443f98800aaa70ddc1e946e58cb21b94427555189524d8aaa7c72328952cde1d18b36aa9b0d9c1b481ed2a971b9c1f15361a6c24262a63c38f298d552625d8ef4aa8f084c0e9954583ee05ea3fdc7fb07d93ece2e28fb2aa871eb49cd51b3a36650baaa0c70b079d06b61078187035954fe34f870b0d8554f604a91b4aa770a8c039553983fa1c0aa9bc47d29fa1f449335487831e0d9a418c83108a23eb4a43553599b2158a8f8d0350abd0fde08583ed0f761f1c3f3872908560fdc8f84e4f8bda11443044d8b9b1609ec7274ffb8b4a3feaa99c5a504f218247ed902aaa631bc43738694848716bc121552f87960ac2a96ce21097e3d9aa95c6f10da1445638680c70936184c2e29114aa530eb4a4755278682414aa92c3a1291d45660f683e29017085c1d690988fbb45643ee880aa9a3025ca685179824645e2a91c14d09fa1392a13c21f284d548630e848c8daf036c36b551f842604e40eb551d8cca0c4c876939ea7231a7c89087070ffe4e42a8dc64f0961546610b83a903ad545e19f87deaa2b084c89c537d84264df2a6ec54313111486381852129b9519ea3384a286bb4cc41ae9058aa27483ca88c4f90b05390e11d8e42aa1f3f3c0ea550d93e60b7450d550b89f240d29bcce19097e3d62897c08b08892e76111912e935f4eec9bc496b8a2e157a4aec96b135e25741c78b9c935f0ddc4d752db839a4b6a771c4511dc5542637c86eb0d31541e10983e702f5541679384c31c19540e1e480d301160822934c71924d1540671384c31eed53fe138826d0bf20daaa7ec45f00560fba7a5cf4b1bea3d2c22e8ddea9f710442cb8444a9f3162c15d43eb87d61612a7bd4f71c4a130c7ba54f785e63c123f5c7eb05752ef624c8bbca9eb126451354f3805a0fba566c0d101961102451cacd11454bfe2d192fea9e300ac443c5a30b5a4bf2441c887064a220aa77c02d08ce131464fcc9f07dd53b630e93e8a9d7034465d54e98b6e539a56ec32715b9539e0a5860aa183430409453698cde4da2a72c5170239530e10e941696873c1ca618db48f4b1acc1b7437d86fa0ad45a187a51661538e01e94e2a96752cc87450378b4e40daa71c25300c14db69b68896a9c317dc28e8442a9bf02342fd8270a9bb192c25b54db8a3a4d5aa6cc517096d535e19b82f6a8a31994a2854d589de19fa89bd13701d5534e1ca86c8a9a306141c181aea91f1c7ca4753f7a7ee3f52440c07111012bae5758af706ea299aa67d1a905a5533609187490eb606a2a65c09b2369078e147824c822708540eb40f18062044a075c0eb03c603c2a21c70d0f621ecc41f8829288619faa64c1f3040205e2a63c70b030e14f48da4af5885e153430e8af4a7171abc9c554c58a6246f2827c6ab209d4be612582490b2e4be2a61c2791d11530679894bf84f2) (q (ReplayFast.packedGroup 6 0x3f0699f8be10c0a305a4eacaf307422b9a4e9c9e313a611ac19289d481c7038c8834f8581c6573a7aec0e325a116e607185b899e3038ca144ced81c6561a3d3c0e30f4d33a60719502935f038c4d74cdd81c6543a290c0e30a41336e0719514802f038c00b4cd581c63f0a668c0e324dd333607193cc9993038ca674cc581c64b2224fc0e3093d32f607194a29973038c9d24cb781c64b1a1f3c0e307cd32c607193ba8c97038c3254cad81c650e2655c0e31f0932a607191229947038ca3c4c9981c64b92645c0e31f9d322607192ce990f038c9714c8381c6419234dc0e30d3531d607191a8985f038c89c4ac381c6400a425c0e322b91e1e07187868617038c185484981c641e214dc0e305351c0e0718f5c83bb038c0ee46ff81c64282376c0e32079172e0718ffc8b1b038c7e0410d81c604322b7c0e30e05082607182088a1b06143508ae8879b083c1c383cd2769115ea2a86948857512c11843fd89222b0a0fac0e325a21032002c00d000a0282071c1f501c60ff4978845687fb321c07190070a190fb692383ec846b162c2c4842b00120ff2071cc75046a038c2138cd1005a33b44248cb90f7e208c2d18cf1190e33741f4c6331fc908d66648cd119da322437f86ed0c8633b442485cb07d230bc12a856f19aa07d411a900501f2163c158858d255e0d0465643e999a200b4676884919721f143ab87bb0e56212c11a8c8f07d211f4ad883fc9093334422e8449198a334422f845d01c6320a2e5c02d19a2172c8218c7519da168c65c94fd0892212464345cb98ea1ef43968ced1096168c2e58ced19a232263198cf098eb4bc40fa484981c633122bad149186515c6072845f2059038e0718ce90ae215d495a46f5807e56a2238c4ef165d080e2c985dc83fb0ba47e441f583fa080c0fa8177293e11c22b9c0151f41081e177911c83fb212428686f50dda07f464086d118ea08d40718ce90ade15cc2b8855f0ab6067c2239063200a0b942c98ca3096242ec36941fd909231d437f82070dda07d432180ff198207f2640c2ef20c521268038fc905de31d40fec1f503fa074c0718ce90dea1bb42b78571250d08d64248235190251b46764c818b8608d442482d50dfe081c37681f50c863304831934301fd08d611a8c81253a32a2640ccb7192233b42868c81190e06844248c7519b642ec2d1924c99030b548314849909232c21fbc01d04e508d616a823505b23f242864235996e21246589343046a3204012812104560b542b985710aea418c6438cf108d24a4c671858f0b22164c0088013002a11142598411199242ec66d8cbd00f217b41fb42359092322c11a8c8928da1432645cc8b193211c46454c99909240dc65548499092324616a8fc8991b0044126484985aa33b4286884907d244043e2873f2022323464048498a1a0b5c2388ced05aa15cc2b88ca9252a42ec8088c81244e2122646c259004a01847fa902098f316dc2ef4c75a06e11c20d1c1a329dd2d8e2cb916a8ea700b486046d3805a04b482f83ec8b2b03943c8458d8ade2cea242d3eb13010fce2d1802d07e511fe1978b628897574461e40e381c614c495440e381c611fc22592aa88ff15bc2b8957308fe14d44d6447f8ae215bcab989a48897038c2b7899b0ade15c42c640e381c63332073c0c70c26180483840e3a3aa080c2b7857303ea49042ca850d01c614241a291ec81c747542ca8c750a1a490464c86d307460ea41d7844b0a6207f40fa81d501660dc42b785730ae215d420c841318f2324464688f917862e4461e8c53189a317c07180e70e1650bc23e847f031212143d645958b2a1d4c3e0802d1932112c22383ec8b2b326416a8594993347542628c98a483490417786d2994715cc2b88101081e328a920c1f523aa080c0bd51d5846a1b4a5e5c0ff056108d617a82348da714c40fa81fd03ae4a6466d86d323aa14c45e551d58ade15cc2b88c6718d612a462f46d38a621bd437686d29f6719643868fb2889714c437a86ed0d9e112a11ac2350b4e11c2810c03d185d333629881f503fa3f24831847103a932fe26291d48897112c2b78571185a30d429a8c2088c30044920444ba042112c2308455197d112e662844b199940862b88575204211942338c82aaab0c5c18c833705a14d3e314857507924d3a361c5430d8544b62a4912ca7d74fac4b1536390ae1eac42987f52aa9197632e9362a2b30cd48ac93c5062a1b9cacc412f892e04ba7f8c7131fe1428e1a190a2a85302240b79428aba3126c62d55cf87861c8c32555b799362d02256c107097e12b299ec6a926793f1633186948a0314f4adb44f78e3a3edc24681f11f8a140427b83e4a9a308342a294d0ab9b1c948a055cb9f3205e285ac54f032242d2968c05325a157262eb85d10b39077e29e81dea02b025c80a55c783361ad48e884b506d5513e283944eab8b46ac0ea55c38dce1bccabc8642a16b085485a55c1842642b40e955bf81b2007a3efc3370fbd56f60579306a20f0dbc1048295220d56ee10981f703a656e605480af1f3156de0c3911126a24d4aadacc9b092251c2ad9c49b111d56c6000800b02551b6e35486d083c31c3c36d83250cb607829e3c07f278d56be8e8931319b156b69fb94711cad1b2609886c8aa0f02ac07f5437804a01822dcc5b9286d1fce3f99550802f005ca8340f1802e) (ReplayFast.packedGroup 6 0x410a724c03f007a3922b4fcd2104f233eab4ecdb904f23a32b4dce831b5609e477753999a3e350c13c8cf8a6bf13242844fcb8e1e3f2a93cc3c70b3a583c63a939e85cf0a8c7e492f11f42480c5cf91550022004c93c82710bf251bc17382bd26be4e64188820706d5566623e9598ad1717e42b742f188fa499c3e984a285cf455480d85d50b9e190431f82a50546086cb4580ff2c5643c4378859b2d0613f4a0391d906920bc4173836aa7d73d749f58208ad3309ec13b8d9cad2f102420592238b1e488ab4ace531aa2095c7965693ad2609ec13a8e86ad273b6413c8e7cad23157436d8564ad1f08c4117859100261102900c43d240210fab46ced908d2369256ed36928e22d024e9c9d308d60cbc56e568b84de165c2fc856f04de33342cd814d0ce15a2664082e9273d5a1e17482ef06294cb6164932cad0b00448b156838b6619c25b7c21b2752436a4b0c375071a2582553caa716de0e045dc568187160e5c1bf8b78acfb59f45d8838116d959fe38a86d0acfb0e341ba8b88acf70e141c8839312dd48c69188062acf3386416b8ec2acef583c18a5675ac1e4602b39c1ff03e2457420c817aa7930ed49e483b8a6470224991567188f2151c9525665a15a505cb3245fd8bfa1672b2fc3b92cbe0ed2ae4c08904e51ace35986af2b9159be01a817cacdb1c3433f566b8e0e31c2b34c0b101562e8ab33c4c31c4559962db8caaa75304ec9d453c7806a4f1ab15c3c50ade172cb1556638d5e0dbab30c3fb017d596e378965aabff57fc666565f85c60dbab2ed0ed0d261994128435b8bf20d6ab2dc5fd2c1d596608a92b4a6771ad499d565788e611e421a855eacab59046515653996202fab28cf5d08210d6e1ad826eac9f192c84b564d86de0ed2270c4331f6d1226270848904110cf638f833cac9740142c7939eac933d741f250d7a1ae291ab23c0510491524e10a81d48d9b196ca4946cb8d961b32b22c1f122723ee2b21d60f0add590637883570629038e15e80e2ac7f0ce4349563d876a0e941d8549989fa5262b1dc3ab074258e6117823100264ac2b1bc4df041158d60dd80af2be958ce3898ca2aba308bc11880112ba158c619b9180ac5f1bfc127562d841a223a801c4c5200558ae357859cac53164c25848c7806e4c42461c8ff115e23f446182dd118d589eb0e8d7cac4b087464c562384e6581e2cb9606a2f745ec7bb562188e6153c952561f8a2e4a92b0ec4bf1bc9586e42590968d9b1b342b75619a1fa4a92b0bc35903760ed2b0ac56512d611cab09cfbd2c231314780560f8cda19a42ce560d8792099c1ac8f990411582e139859b05a558262fb856eac0f166c33856058b224ae266ec21319b9580e3d3811eac030d641d855ff86b20822afec6870d1a15baafdcca10b224012afcc6510d6d57de5a28321175d57d61e48f99224557ce0f881ff227205daaf8ccc905ed138602984e0abdf021406e55ed9db63cbc33a8f26abd7084c0e955e980564bf2af3cd2d1d623a74af2c0270b464c72af1c8191db15786a2a8692abbf026c04c8872abbb056c0b3820889bf107c26f84249a5334a422d8d26abb73efc6e655d9ab9e1bc4ab255d78102560413655d580fe02daae9c715262a1b42ae8c58f049d4e0e03f93829033206479655cf8e261b42ad8cddb0e7156be12791ab1f360822accc5a508ba519c815558783f207c40eb55158de21b9c3495429aa1e50a44b1550f871a0e2c4c05503838e06f410447e18fc20e341c589a08fc32f241cb8966846b128c3f0872b0f8e08d43b454ef810217ec84295af08894bee97d838b071a247aa67c47d24d61f963f284a2a947519c974547984263ea2a1ccf9919b550a61cb8bb0a7d7137c20552fd8b464bf29e6c16f02ba32c29ddc16f276b057410447838b461e0ca7e5233807a16b491953a582be05c4104533f996202ea975d1ab04114b96088801ea5c703ec079820895d3061c34f8ae8a5a308540c781d4a59f1ab49554fe39f323f8a45fc8bf11c60c9446444b3803612ca296c6f70a594b2637e86ef0d294b1e045808719153f2e32d8fca8e83487c1148740a56b31d416752af93de51442d985e0a55717dc2224cc5a8a245642f085b319894aa67758ed30d7a3bba94ec6ad0a594a661e295790add1d9e2f68766a52b0d1c38f8694a50f4304104526f832e007a923c3c30e46321a920c3b10d360ee2860c1970326007a4efc6950cbe0b3a270c4e113bd058e01a815702c632c486080b9036a21227e5c23b064e3f2a8f6c071042a140ca3b918725b6475609b81312353473407f5187842a05e4add81d1173d45760f89186a2b30f1c0a58208a2974bac1b45149867e199428387130d2944e6099813b01ad448e10d80cf0411337e21c86b119be125288ec33727e5441e15e839d22b1440685984728d8b1b148a59110a0130d4c80450c1996200d48c780b88aff1c5c2a4857ea177150c84150a18a861b1a82dc21f029a416a83cc39d2a4d419606b829c903b0a24a6f405180a201341044595804e117c2ca48199c16354412c8f0b007e417c39b873f0e561f1440e88191aa24ba42d1922d092e3c6a82fc03f04b250da81ec4971551408664c81b50411198e33184ff0d29400e71184bd1c393ff606d90509feb0224104433d8cca0cf27e7c217031e0e7c0e94fc39f822a5c54585ff1535))))) (q (q (q (ReplayFast.packedGroup 6 0x59ba3e4cdd31bbd113640c844d05ce0a8c1838643283e03f437982a50c5a1f24808803321f6149c9a182e51b291f2615187c890330b9c15182a5060e190c379844d283e03f430d86190c5a404401988190a4e4d0c17292f71b2b0da46cc8069278a365413c96be9b2b5acc6ca53c59bee3b7e13c8e9290331be4a0f87c92d725a6c40c827904ee5aec6d248199b265acc74247c9a9be5aa2226c2e7060e190c1d29010860f4bbc17382a5054618b437486e70e2a1c6c39087c901f20c1c2268edf20c657ec640841f05ca20647854edf889a355c79d8edf04b2107c50a444dabf6113406f841f1dba418c7a8cc8105ca0da4b3e8f309dbb107c01f9063200a163c2cf85911dba3d44b2596892bc53d469a5824b2bca391276ecf61205a111c2248f451ea11136afd841f089a418c64082e51aa220661b4967c889b350c9a590632c960af417682e92cfa2062183c2e70f9203e438d87150dde1b9c37482a5054618b4afd830720c6107c2268edd19020b941b4967d1e193b76802859f0b1e107c83180df1c7a5a249e2967d1d9e052cb604e3da696092c76e8e3d0a47009c919444d9a4609dc6a38c812b3234da11acd251cbe17b42268234860f18b417382a3054a4bbc37486e70dde1c5438d87210f9203e4b6595fb01f61c1406f841f2d9e418c802803719020b942c883692cfa3c74797830719624b8ca678f15088a148c27586110a123c9a183c03f0636024406f83071f32020c5d583cf0f5e1dec13e96c9169e392ab64c44d09450c1e0fb83072d915b3e20f906319020b941b4967d1aa55b2eafd80df01f65b2cb6790050b3e00fc84755e584ae5792b67d0050b1e418c20f96cf1d063bb413b95e51da62d44b44824aad9f418c9a5964b05da505ab66d429031e59f2b65d69d06e2107cb5b569d883e354c83182e92c964d2c6a25599a696052c971831503760d541da4e5dab3239727a1d69d1e8548ce12b9232ad93086cb2354cf889a533a98ec5a126395936175964cad6f59f488d9428ad5b019c8e590c107691f2617382a3054a4bbc37486e70e2a1c6c390862d0f925b145cf841f2d8e3724b608edf0a4e5ab4a6f92d12d6e3a72b63c41f22aa2e7cb6385272d5a537c9688de1260e0db4a028dc31aa25b2479656c7883e5b1c9a58d431b663c0c77796c9807e168c2b856c7862a0c5c64696872bc70af4176967d2bc55b1607e91fd0b1e167c2c8916b1e26537cb558eb91b923b7c74e93432d6f09d47854eb98066404475c852726860b941b48f3100d3254cb3e806929553ae66d98eef1c8a3a1cb49802b29fa010c17482f50f7608a475c81051c095aae8b5803320220c6cb55939f230a0af417482ed00323784a5589531e5a370c7858e530b5609543c14f1381be11cc6e696b71e7e365e8088d9726860b9497b8de106d22a9c78987e51ca5365e7778ee90fca39123e4c2e705460a9497786e90dce1c5438d87210c5a1f245cf841f2d6a537cad096c11cfe365c6d382770a4e4b446db4e7f84f209ec73f8e8b0a4e4b42b60c31b26960c5c18a8c8d05da436aad0d1552d6a537c20f8b9f01be5684b608b430a4e4b446cc930706da5014b4f803f2d871174ad456c186364d2c18b8315191a0af4174967d2d3e370412c95e4ab43537c20f8b9f01be09ecb6096c30a4e4b44b4f8d99007e118cad452d185de338c94982070766004c2c892d12b421102b61c2791a3e50ac37a56c184f609e418d934b062e0c54b608463191a0ba437a969e991b08c4117858f19195b0669385a51d46009c12c931cad6b107cb56c4731b9a2f7a3e4c2a3054a1c6c37486e70f923b8274cc27904f638b474c8e8b08ba00ac2d6934325fa095473f4ee1a3fa163c8b596b71b9647f42c8901104f209ec7708ecf1d160b9497bd2f724053b869a18ee08f930b9c31682a3054a1c6c39086e92d5a1f24a6f96b523fa163cb5c96bb2d7f367c13b8dc4ad7b364c13b8da4ad774d0c6da56b9a2d65ade18d89ef2d555ad617382a329be18b415286e90e361c84b56827923fa163c8b58eb32d6716ac13d82790f065acc74b93431d115ace12a8e36ad5f0ba499d83b48f931ba406f84731b9a5abc2d091fd0b1e45acb598dd70f921f946c356b381be5ac6a3494fcad5f47f42c7916b2d5e374e6c687e51ba55abe13d953720223c449a182e9273e279c77356adad52537c6cc901123fa4d0c174858f273e5a6cb55c07126955aa62398dcd00e22f7ab53c4450a3e11e26c3cd8708fa4362b52c08b033211126e3cdc704f23a6ab37c27101124e92a33d66f2741436622e94672085397e692847d1a451f4e72f8e64894711f425187d3243502c605890d88fcb323c23e87e4ad3b1144816568184c227ca86cc0ab1f3117c622485f121b148ae1dc83b505c64cea86cc07b08fa48ac6474d2d81f234b2847c45d20590b9e80382e69c93208c35c860692c3157c86c42e785ce3e840098011004200e47e482a312c125be7cc801f021a05ea173c2e70c8218fc1518fc925e23e8480d8039232a174c2e6868319aa58ac2fc826e85cf0a8c1738fc91f4200440098021007225868b18e4892a75a044b08953070225ba6cccd992d3939269788b9f01be40cc10d8b6f02f251b48478e492d475a8475a82751bf15a8613d82771b3d366613d82771b313926798969d2d3e392402e873f0f8a) (ReplayFast.packedGroup 6 0x14c0a6841080d31f2402182e7054a086c034844d173e406c8aa903301fe3d7406586070a4e05e440c84fd279e53b43f248198a4e010c17382a525a64f543f2c6430b1e1c54118823325260b94ade836712a63cc23e4c44d22aa406c5cf806905ce0a8c0218c9b054a40cc10d80ff1eba032c30385270fca10449f487c88fcb086c2268b9f0086455480d8f5d01fe032c303852702f240cc03482e70546326c15284fd081a4b4c3e4c58f0c861c54118915501be0bbc1728d99260e0d9c4a9969f297e360c01e96c28c0f436c5b78cae89471ba493e4069889a0b9c15194df29d601a425193cf0a47004400c8fd30465128e2c7859724e208ca183d15520360c1c07f40698546537ca75844d203601a4021444d85ce47f42c7804300661644038804b01ea03f4980920f208a53aca89814d0dde1c5410492a12356022c4b043079eba43c42cb8410846b0ed41dc81f5857a0dba034c21b22aa03fc0fa859721e1010e17382a5054618b406f83070c861bcc30d804301f24e5c03482351aae418c802841f074a167c22696b71e1508d6173804301f201a4183864305464e5c07d86190de64bbc152862d01be418c20f83a5046a128c7a886f921f63b72251c0df1ac2148c6ad84a31ab9148e1d280831e8a4b5405996af2852354211ad063074a4e5c38080df1a5a579c758825704b238d4743919119020144b668e9480d30b9c18386430546010c07d80f90c36186497782a50c5a037c8319005083e0e942cf8069046a148c13b86071e1a113637c844c8c0f1be46a38c812d123a6469b4523a00a167c83193970e021be46918027246638b4a0991912d120144b668e8a846b18b417382a3054a4bbc18386430c32186c02180f901f601a4802859f20c60e9420f86f30df2037c11a86070f92148ca09963f066e5b2a291c2770fca533c291808326263d1496a8b291caa095cb40876a8a47148c72547e5abca39323e4d063074a1bcc37c8c8121f65b2a303c62d05ce0a8c15292ef060e190c30c804301f2186c07d8069046a00fc83183a5083e4e5c38080df0c0e1f248c880512d9a5b0c74647c981be0b9c15182a5060e190c30d8043272e418c07c841f200a18b4977861901f601a411a803f0c0e167c1d287c9299e1f949898f4523be02cc50a942904ae38aa3f2c5231c5d1f26af28e308c0f1be4640968921f6504c9a58e83169e38a211ac5ab200a167c831841f272e08d413b86071902354a303c6f921f65a7211ac0df1a4e181c11a8e5f10cd181e1d280831e8a4b5405996af28523482034d0050b3e107c83193970df2037c0348d551d3609dc784844d99025a2487d8e3c80d3418c1d293970e021be46b9806928264644b4480512d9a3cba034d00520c60e9406f806904ee11340418f4525aa02ccb578f2e889b00fc2cf8f432d92397422e8f11262e32041298ee680d300fc06f8e331d46117456287e504a63a7c7428f45190202cca148e9280870b9c18386430c321be497782a5054618b406f8069173e010c20f8819089a3cec6e48d571d3a008c2d1827524663c2c72c94132d0e3232226d1550e021bcc37c80df089a504c8c88c8d00a20e94b1f82232d8d1136303844d1b1e5794683444d889a168c011803f246615c4732444d9ac2168c22646079ec235c46fa803f1bb615c2021c06905ce0c1c321861925de0a94151862d22aa2e7c38086f901be107c40c80431b8e181ca099191191a5a1cb1f805119120e9411196c128525ad473f8db68c0f16843038d850a4633f2303c5a104f2348c6cb8e2c8087107c30391550e021bcc37c804328264644646963f00a20e9411195a08c0f111c6e68605159a4f6407f8013044608bc1d28c128087206406f881b0c0e16843e485271a0a33d402187e519ee17bc13b8cff169e33ec67992d1005a0fbc35c903e99ff11cc75c8cfe99ef148c67b4cf581be33d46bf802707de17bc13b8d870f7e360c72492d09a0b3404af28d888f932e7c37c83171d322d0a303c0df1a0a377cb4c8dc11b3a36343e4803f0bde16940138ac507de094c3df8b431046149c30386b925a1206e5cf80df04f209ec6ca82f11a5616842d58dd31dc2344433985c710361f0ca7e4d11845e005400982310b26149c8aa8b9f0de61be406f8d111a4a0d2410d915906320b4496a93d90bca11e42a692d09dc309ec17794be9a4b11cc6928eb984ae282a688c6f51a21374e37c80df062e374c74cd0fb2695374e9cc8e291b2f008c9194d2b81be34ac7198e9f1d2600fc56282531d0a149c67192d100264a9c96a854d27b1365669380271d4638c412b931c9033537c87784731b9a03fc1118bde80d301a417382a3060e190ca0f86f30df20a9431688191e76372479a8e5908be00ac2d685a307de1ef439685c7202219cc1d296c4903301a417382a3060e190ca0f80fd0c36186437986f9054a18b480891fd074a167c40c8eb906361a4cb554819a0220e94a0f86f30df2037ca6f84731b9a3c4c6cb831b21f51136a7e845f28d101a622682e705460c1c321941f01fa186437986f9054a18b48088033074a3b8487d852726860b9497b83691b8e01a474c8db6889b11349d8844d23ba0b9c15183070c86186c37c82a50c5a47f42cf881902ea3654b5c96bb2d79365606f8d9508c65ac26cad6b92d3520668ee82e701ea190c30c87010546)) (q (ReplayFast.packedGroup 6 0x4ec44978345172a086c8318cff8a4e348a5cac34520212b360c991c8957f1c6ca84864281fb45649aa90ce81a303f40688abf0436418c1178b9f23392afe07e9010956b46443214a8785d6505a534d15901164722486ca69150e0c8c53946c9878a34b207ec0fd01a21b2497880fc8d93086c36482f502ed1b2610d81ff295103f636480fd1219298628191dc921b569c15284a30296447467a46c980860a9406880fd121a26ec36482a314c2477c111872109f20bd490390db215a45740a38b9f2b72591c5288a6b151e401401b91ff226208ec85e85932c7a34445ca4a61957e243607e80d1083e086c17a90db173e40142c7890c81fb1b24226815f00da019c07a80fd054a082469696ad239658f4ac94a09874a190a364c961084a1b224b0c0710d93477455f4319a8823352183c1772b722e7a164c71b21f6190a163c66f0a11034618380d109f213f455f40d192c20c1c0b081750d92034415282ef06920b1ca368043054a0ec41e2821b0e2a0a8c32190450946186c7ef8509238e44b45048a8106320b249aa92e319fd0b1ea369167060e03440218961054a0bbc1a486c9076205840ba821b0e2a0c6c1518643208a186430d8fdf058e21445308a6290a3474425a933a858f0ec43558fdf058e298c428933d14c121467ef83c50aba28240cd88510592110468841e1950a294c4e28a71157608ec0f04a5f8472092c37fcc9d0dfd25861838043276224be2838a94860f477436480d10636010c1528acd05de0ec41a483c50d560c1c4b085c31906195c33790c50a9a297c531892f150a4d6c4954a5f94be2986542892b156a0f34555492f950e24bc55683cd156d297e530846b09de297a4b0c14b054a0ec4355821b0e2a0a8c32190451fbe0b1c682817912c23e0c23c49618a9a3e0c09f801327390c1e152804301a21b2456682ef06920ec435583c523ba35fc6418305152a0f14641866f0296086c038817912c20dbc96292e3060e10726bfc2a501a21b2456682ef0692052c1d8821b0e2a0a8c3218fdf1a0a149c0bc4d0581ea507c9964cd3a882212a566c3450762357493f46c981a20a941d78cd306920f1c0a58d7f0d9205b456693c1287e0854021915701fe15642a880cb154210fc6e64cd38d92141c06893c1157f010c54a46c98d9251046bf46c99b0a072c0db86c902b2406c64440d1957e0584152804301a20ee41a2821b19a634148ef872109f214c46ca8a9b153224945488a8f27222a4a6cac2a5076a0f14151922b10a24f4c138946f0c85341655f84ed054a03441dc8337068a010c55e8a8514e224ac3668aba957f010c66991dd1529034618d8043054a03448dd8abf02ea05b485a8d050a622af45428ab51b0f1a7c94d40d18436334c02180d123ba1c8489e912702ea40cc07f80cb087e33fa2e5d6830d6e320a068c5cb157e05b40b0817519a60a9402182ef07660d241e2818f01a24b8c55092d11b992b360dd92e28b972afc0b081750436334c15280430e361a1c1a283b3078a063c2e592e315992afea208d7f0436361455f91d49b0b086c0bc91872b724b5a6bfc21b1a0f03d48e593b499df16e4b2449d3953629fc49294c71525034610a83c705460344a7592ef19de326c4e981bb0912341a566c0ff159a33fa6b8c643208a4b526aec71b0c7e1a1494c4cff9b9a2a2a67bd5b726d1334e15282ef07720ecc10a83c5031e33fc1a4807102964b8c6448cd309fa33dca36841e99ef33dc6abc58f046133fe2ec8cfe9aab27cc4f28a1314221fcc5074d519a9e39441298ed69a8f093400c92ce9a6f088c07f4d2da1824e924abc1d903b600c48d5452d83f614b24a4c6c9260d023e0fb808f1f3524deb3d8937071a25221bac3750716255a683c0a9015e341a695c2bd06cd34a61fd84109a4f0feca334d2592c25772691cb9f02f1348608c82d29a231ad49b94d07878e3e6c00f820902320c62682c0b322aa524a669c21b212605e43648cd299ff01c4283842499fb0b3c9764cf7a2aa406c818965099eb0ee41da8cf3857a58c2616cc2d184214dc4c448378e1e20da4e9c01113a63d725a7c41f0b724f3a313c4ed202e189a504c24d0022274c02841f587720ed4b2081f493c7151448c49d3a64e45524b0d3c722a9219e9fe8eeb08be36ba40dc61f283d1f4ea2a929885cf157c23c40fb878a0822034c9e313a5010e173844d00d203ec07c82a30086326c1529063200a57ec2c7859120ba2434b3f8b4f12c2206cb4a8953016604e4add8aa725c63e446ad87d304ae3dfa40dc96100d20b9c07c9063054657ec802905d008603ec2c7890d169e59fc2c8859f089a326c152862d01be219c4a980b3027256ec55392e31f22356c3e9881b1efd258603482e701f2418c15195fb200a417402180fb0b1e24345a7967f0b3e113464d82a50c5a037c4b08a0904ee254cb3e80b3027256ec8b38aa725c649b46948e3704ae11747514b4f806e0da498582e505da59a2504cd5314122ca612b8e549413394478c803d211d2586802859f20c6037c4b092fb016650f4553860514120dd44fd49619aa6018c39f87c51652206c4b08e4c96533c644b0c45d2055243601b8c8105ea05dc5d18053010653aa433cd511e5a394c40dc5ad2461206601a8c988fcb13147be47c9923a243419289108e03072cb2683b8889b1bbc380864280a7) (q (ReplayFast.packedGroup 6 0x69c4134f11a1fa3efa785c8e91836126c61846918de21b9c3484aad937e17145564eebac2a11e2773c4732c3e11e26d7cdaf08f1080e2cc820296db12f47b34959871e2db21bcc95913420de44b34ee5948a56cc5134ee3a582124a770ca0b17c617145f04edd931617144c64c258a8e15dc82c86fe9847309450e85c518453ae610691149d6307bc0e94ea38e364a62215c72308550fa62d083e89d3f150c9bb4e9d8296555274dc4ef2abd1b0e1ca86c29d3314d49b14e95897e493272ec20f1cb939462348e50893f01f424f43e784260f9a6cacd9528e10786b3d81e09d270804b2c40a9815258d233dc70f0cf53a36065950686a315141a846af80723fb2162c6af0589337e386966a8c43188466f43c98792448a745c14b22393a1e38b912c9d0713d482046ff84721bfa73fc043054d204e2b588129cbf08348d94791804e1e4272ec56924b939661ca91789ca317bca994e4d8326516a725c70d223d20c62d288309c930e2ca9e4e3d8a6e4e424b0c5a312c138d638394d2969b0e0c5a6435187060d423b5c2570ed538c69c382349c5f124464d4e2d8a7e26b2715ca551335374e8d5903a9b9f475c06e4dc9888e576a6e3cfdb1fc936de6db845d1dc536de77484491ddd2986260966687db00b41f6445b88b629826d7d58d08e511fe23f8b49064e2f1a678c08519e1361619b89ee97a35a9c2394bb79b9a279a559cbd11b0a0e241c78944862b3e6c18a49ffa31e57aa4ecc9d913fe0cac1948a2293ff27fc1968bb693b327641948aee88b7116c5594d9d8b2e00641264d95882a52ca6c2caf3072a25a25e8c9ad17a20e1c59f4abd97920e544b34ab78e0e4fb218ed5f7063a4f8a559ceef08ca3baa4f4ca3313d2280253dc4511dc9299e76c845d1da5298677f845d1dd5296e08c8208858b0b141b44a599226286c1c789fc948700740cb8a4293f71c6c349494b92da0c9c4a549f188d2350a488c13302f5243e48789f1071e0ddc4fd490f923e243c4884a558a82151462f4a0985860d9a1e8c20f0e160f424dccc5f17220de45e146db8daa1b6c2ae49498b3617e4b41856e92470ddc5c445fda1a217f2490c65929a9242649c8aed071e2c223cfca671242296a2abca7514b107860f0892315111466a73821b00a2448c1264373806a04e405f42a580720bb411742a38496488c124413d8c3e504a068c08b087d02be028824c814314642ad404380860a940508371015e26e409e80d113960a8c484837715a226da151c3c706e20dcc4a489b3031e4eba09ec043054a02bc4dc80a1136a03444e58715138a477c8ee93b1225a155c27684f9139226fc4e1890913821c3c192820f2aa24ee41ea40d184360dc41c4838f06f226cc48489b702720f140c795bb1b3902be152804301a24774057850314fd02be06891dd23be140c0508371008602bc3cf813d124a0e1c52e413d81a22954050837123be4774057879f2762140c15282a3141251bc09e940494ab010c050837101a2477c8ee80af0f3e140c498479f878e252452a81bd22a902be06891dd09f213b49d885030e42028402182a5054624343cf93c1015e361252ac21b01f2019c036816b295502be06880430546028439091dd0a064ec427684f9054a24343cf91df04360dc48c49441015d1e7e498912d0f3e1c3c492820f07aa1ec43fa8a8f14d62a44aa88a928f3f29545568ab314e62adc11d879f2aa1294e10783d481a3010c15280d11509252610d814b22b2322497180f512910dce0a591892239034602180d1152904f615e8f0e81a304f405083712ba6034209ec0a1008604f4530813d01a20284151804314c60dcc53d910f211104f6ad380d18142010c09e80a1008603446ca432986520cbc23540d1843602841b88043054604e4add8a53157a03441bc8a7b031e3676971914c9b2f0ddc9274921871e24826caca6307122af26c2ca9b07122972691c13923293416979967e95a31aacb3f4a6194c60e1c495413d95a22af2057c0af173e455407f81d31912032c09a813d003d02be05480af037a3e649714a098e422822498ca9b071e24920f0c389070e24c2068c3c7193a08ec53840a18142010c4dd80a1008629844e240a183c20284691821b014234140f08043054a03444869417007208bc1768d1589464602068c0d103c2028415180430c5a3b647698d35004e169422e90430f7e208c9218fe91a29028697880a09aff456408c90ce814301c46828043054a50ec07c81e101a2010c15180df1da6369476b845f0056168ca7e87c50e8a028490f80791a2b39f4a6f8ed09a0b07846828d151a47086c7e48fa1295204ec8ae4d15a5e23412688cf1b08d236e2682c1e105912e565ca8d4f04a639425cac25904aa34524b0c02b1b9d078668281e1066e3f220f0cd050b86086c0f08961172a0a941518043200e40dc5cf817909da2a5427c8a9914fe29445358fcb152134160f08b9506360a9415180431a2208e464d92ef1a0934464b080d11a2107866bf8d230b8625845ca8043054a0a8c7e4841d09da459c19b81e09aff348c4b08413200e3f2480d8d7e95632aac55d84ef156135fe10d8b9f22aa03fc0bc8f5d019634b609d8133003d348e4b0841f054603444b08c9b1a233cbc5948d5292c305d44b04d05953229fc5288a8d0e1e446480f83ce9097212c25b4b958086) (ReplayFast.packedGroup 6 0x8060bf82011d1a34de81a8ceb1a6e0ac26a6c889012a244a69fd203073a443a693c2a11b7a443a681ca170c02286a5e5c6ff015d088e11193848c4f36fc6434201840205fc81a906702fa1c0c86e86e70e2e1c02100c17f043e3a3482982011796108e675817e840305fc8298d0320ce080410f8e8d041205248ac918b0e06519c2118d27008656e46f58bf32696189a693cceb056112560e680bc8847087c2c190df0dd60fec24a84229a070a9c833820102fe087c746820902924564a358d03053a1c0c2c18bca9a071bac86e4821a8e2340a313c17f20a61094a148fc11db1185e15385198e42459222cc0c70c2d0c866ff8d7904f2382a15fc9eb148e0c844ed417f9b5a1a5c0be8ce11ad23a3422c817f057e0ac4410909322f2052c7cb8492857f116410e83e30dd640640bf85191a4e271486b8d9a82ff11646b48dad0a3205fc15882bf2126053424a8423142912568748421a03e45e20bfc519043a05fc50a8dad084205f222ccd691d1a1c0c7fc845904023a340be9067043a40641f1817f0dd605246f48caf007208cc9d4858f011a592424a44598e0635a46d6851924621164158957d054e037c10d82830c4e26ec6a68d3e88b31c0c6d68519043a400431391dd13763bec50c845922f548c63818d691d1a48c47fccff9056148c66d6817d043a05fc210c039046610842c780528e073a340be87030102086ca3352278e464112911c21d0e460f8a6b4cd691b5a2afa6b4c17d2216488a6a6cd4d1ad1488e91180431b5a14640be893b0e2a37a44e292fb19c257b450c52238e4608740be8ce107c5455e30e804307f62b8a885c139195d3dce68b84929bd7086c6f5420183e608040bf4ef9848a0a9a381c035010248147cc8702936727244da832113653bde1ed835b0add3aae50c89e50642275a746c1f1221539b62ce9683163d220e44188928a331464720cdad0d2d345e2da96488a3336b4a20817d20ce345c7208caf05da00e4119858f0a320ac468a8de9152a05f4657813920ce510468b8e41007208cc2c78519049e4a7c17a82a7051237a49a58db29cd70ca45d7832d15d939066d68de902fa419c65782ed02720bd48678a9526964e54a14928b2809345e0be821d200205fc68b860b0b1e31ea68bd0191b5a37a43088d169bd73a34a33426b84d60a72539c32d063e29ca6f4c4251b5b527c0be426f929209ba36bc6290dae036ca1a49f1a7de36344f8846904ae39126c5c49301b2458a681ce5708124b642de831690db026c04c886c94fb32947c3876d013229f222cc5a51b3635346c58de91a060a0c73594df08b134fe69f8ef91b5a390401e93da9ad33dcc6b48deb1cda168c73580991f0d35362d28de91b16340c3b58ca50eda1f0c301902a9a07340c13d8d4c9cd7489c8154de99bd209ec7914d179a2e3bda6b3c6eb20c9345e6b38e6b1a2d36763148d9c9acf09541298d669cd709641298e6a9b7b0a841ce92029b37366c6de8eab04ea3c926dec27b04f23a3a6cdcd9b1bd609dc6de4d9d81b60a726c6d157280609641298d8c86a309841a8426d85124774153910704de367413651ff81064aaa8efc55f08de02f28eec28925f116e62b785b90ce1475600c819d00a146ceb078312a33b0e7414f91f8a32b13243fdc7fb09e5462600583eca30f159442e5179854e0ac4067829c9d0b4e7c8464e29a1fa0aaa702c02700b937f62d185a51e0535de7028dfd04f235da68fce851a3e095c71451579b6233e412b8d809b675a4cb5e8db2a25f0454169512d833a3d72893c35f0339448e04080be9c5f38bc874511f8c021c240ef426984d20a9a3b4c5ad0ed119ae14693d289cb01448b144e3a2a23f347cb84e309ca16fc3054153a962092464d824b02a619aa88ac633142d43d638f871b0561406e39191a097ab04541684b77a66e4c124d8c49d116925b62398479203642124aec90f12ba26c42e2896c957b4e6c1ea90f518dd25b64b68b7707062f5249fc93f157a2bc2154d11517620e544b142a785520a9a88ed0850921446623c84730a3a4aaa5c9cbaf0b8a2eb21bccb9306f249245e4511587120e1c4c05037a06e0f921e8c38f07a114062548500a1ff568c77550c7ace211ca4d8c90f12ba17144d8485d971a2172622c49d18892e4e5c98378977b2ef446750b58c8641149ec508f892e1274478504198e2241c24d8c489773317462d85c5145d2bbea0e899a931f53b4321493b854e4594158492992522bbc49d838f16290aa602182a8925324a45dc839512c924a61c3898e8fc31f845578a83071e24a24b6c9b112d9330e3b98cc2a06f41642dc5033a4f6124280fc82127d135c66b884728a23061c288501ba922157a758c1f71d6107260e481bf0411400e0cc852e9fdb07140dd82089fd31be4b2d4a5b805a43fa08ac11514b53f7e2378493225d3f4e4f2950d14313f2e80190c6887b26ec54c85c5152d046658f843c81f7046408a80fb05993e0e23589d70b8a2c127b3cb1f088517de2f985f70dda52d258fc5f32c1122de2f985f72bf922b645b849d092e22b245bc8b709322c7a7a8cb3b28fe22d27a1cca32c5d2bde1cb838b15ed3c4678894de9e7738942628f7a9e2f24c453f4e13878e590a6eecf171bba06847094f35a1fa372278dd49124f53c6684b94229e274f64a70856e8cdb19b48b548278d7a)))) (q (q (ReplayFast.packedGroup 6 0x151c20794bb23aa283a736c043029e08740be90ad240e4a7c236915d19764ce41378e451d4938ee71d814f094627bc9118043127601a415386eb276e189a71dc14f2446481c8ae90ad02fa010c316826f017a4a7c223846d267232ec7228e3b280a4edc1b64e3ba72a38ea722d16709fa2d3c9e787150b324dcc2af4e419c1a0b5c75e4dad810a57725dbca8515760c945384adf843e505a060c0c10da12a1e042801e94af11cc5db4a01ac1e27ba4f2c9fd1432279450d86cd1225172e19893f2829f3f240a791670b4e17842d9923f28de4abc80385cb0c82451c10f918b0c7e3e8463d94410026005452b8a012c9e11046e68a87054e189c6df82732b821a6ca9a4a87a2ce0a845644a7397422f6446a8be317b63a6c57c4a57a15a45747b94a01a40e505c6f445cb829e19048a38547238e459c8c590070b4e3e847e484730022004ca3792af0b9647cc8ed4949854201a22e5d167054e5104a37923f20f2172a18ecf99213d07ce18e81f28a5302147fa41f38a5211aa0a7c1f3029e4bba313d5f3053914a656f832515d909be00a931a83e718fc0f8826f054e0a740a781f30c82010c29485a71f42178400986268a5307c4153829d03e6401c29485a71f424abc2f080130b6a321c2498f352232279a294c1f328de07c4153829d200e084ca1585a71f42178400985b5190e09cc24986ab0d6a44645f58561255230d20a7c9491cda3f246d68413129207c42ea89ef2c1e18fc13782a7029e0a742fd821303da19a4867944109fa173c32090071e6a4404294927d184120de51989f5106e28024a4d49f1f92510431f86410baa173c0218dad09fa09bc153915d053a25242ce9007150e05dc0a3964f09da170c91883711f42004c139914d2c56195c53994bb11f2295cab8956e950f3f2431f8641288217542e78dad09fa09bc15381f1053a25242ce864b02ce082c27685c324620dc47d0801304e658ac32b8a5714e74dd44e1847e94af52ec62e9335178509be97b826f1f9126ce4d9873b94e611ac1938a56866302d40568f9884df488c10e826f150e433a137c6410c7e0f0c7d89223073a4d1410e94071c8a0a84021826f0662159405e885d14da159442e9301143d0cc610e82a10c8218fc911839d0786501c1378fb1268a0b5472283cb1c823e1463a900708e611e42af8437293e05dc7cc8021066227144e18aaa86634c045178b67217a00f4030873b0f420cc41a7c2fb069d4c0698082531aea342413c8d2ea60338dc73c92fb84f2364297cc15b25a1391672292f7843a4bbea4f8ea4a5a332c45714e45843a3914736d49f282d39167e483c30c8218fc736821d280e488c15080430c5a4d141ce80bd04de391293cc111196d39b67368fb11f9139b62ea85cf043a0a8491186410c7e39b486789ef282e49e4326811105d63fdc61595612cad39b69688fc89c8317542e786411cda11cc720846ea5b74ceca6f8cd8a5a30f0c320863f043a501c1509223073a09bc31690071c8941f6968907c9a5300dc69452d387ca592400c819c9e2f50a478b52d1abbe4db292bd203218e495c71f49c1938227ca70bc45f1eae12fc70b52c589b214824e1c9b5297527064f28a110fe6284a4dacb6704a642f23eec9b5139626dc4df89c30fba2702960cd1b1b1a09e471952a78e364a66021893aa517425ca5d488ba922156a436c86d122a02544454d1d9ae6095468e527d896a0a947e54909924a0e0c53b48a78e363a8c65b487b9f42527c00a95f090e321ec453887085530aa4484523dac22381a6d8d2052d164ae267cccf91b61347e4f88d431a3e00ac2f7923ca4e3021c2215203808618b4a158889240638fa7edcfdb07dd49763168e3f249a495e6a18d8d1a3e16946e394fca49f010c3168e3f2406222a926c0430c5a492671f9203111d023e0ff808e9c67502c12c82531c6534a605d80191a51480e9248cf901ca53c46894cf999f2009c9018d80a49335040728db0a40716b4901523198ea0bda901d2fd1b61477e04c809b10f1278e30289e31be1407e22384a310ba373482281191e26147c80f51d59e0a391c12b8d44a35f1dcca7e4e3f96a23bb471f94f11b55424e6a18d1f04f2363281fd11b251a4d5a80fce89010e58da6e7c6430c3211cc6e7808b17a1373e20f844d00863a247ae84df1b9e082280cd62108f13fe69ca8d4304f6363277fc5650a552a9e01b9329276e4f2253dcaa7261d113e227846514f53ba67ae801e889f3bfc2278ee89c773b5c69a8e3b004e221a7cdc8c7006e4192744c643083e3d74a764e459e0e3a246a28e511b691c063808a1e9c83010c98f846d03a2010c2fe86ad23bd382e2d2903f2085350e6a18e4504ae3c0a6ffccb1017137aeaa48efa9bd35a0c6414dbd8c9612c2480c8f9120213bc4824bbd977a2ed26bcc055230934de5d5832f18212fce73589fd13ae0cac50c490da4ae526a294c55d2c9e14a2238c46b08e22c9a380d4f5111d108e7cb824702aa34a47cd4201803647520bfc42302fe35e41588b9d1af23a34833817f043e456410087010e072434a004701884635e46f48dad05623a340be9067040205fc8d78d3717e64b6c37387030e0210f453f89311dad366e4e389cb0bfe26f2536caa5137a0c9c53642019c8208026bcd03502fd35a61ce905891cf239c04d809910ed239e4c2809511cd) (ReplayFast.packedGroup 6 0x30b65b394191f0242f25b6c8cd11fe0e3c43b496181ca2582512c65122350d8e104836317a9247e4728c1709362fc2260c4c10a86150451244c1923e14fc48a44bb898212ea491c923176113062608b6c95df2bbc616464fa51a047432744bb9ee212ec7b4464f86d20d9c32793588c6f171431b4d0b985a14cc2a089a4999326b429a89a4997f38ac6104b118236506a52bca35070627d2121cfb5048527a64d488790936264a07dc0fb059d278e87e8f971b3926c658889b11675270e122814b07ce427a4a8c239193a071c0de80510c0925268c7909e90f7070499f4605838e06f44d745f99fb618222e5c58f0b2e166461596748acf0dfc1cb8b8885cf06dc856412785ce0b24093452f873a523a1fbc99b012a23e21b0c5f906c20fdc664444d84aa096468c442b802a0074958823285cf0b9c093817f0d061c6ca28863f28823a8c7d08fc90026113443d42e7a00e049c0bf86830a0a13fc2ec85d30b9a51441e182a1190633b4356951b293e10ac2af82e710ba2b22227c6ad0a5d113631f8c83054e36fc31341f38c7e3a8a0a7c0d7054d049e302814f0b96113c0938139094627bc4d981f324463aac0e58d26824f113c2e58127029e18141098131026e2524021844d084a056c99f89c3089a084ca0392230e4606dc744444f8c0a172c09b8127029e010c227844712a1113e4a888670ace113a4a8d1d51e0e3c147238d450b42009c01e92249293113420f8479036a02b477445cb824e181410990ad03aa418c09385cb1292181410990a9282e0ea49a549498c0a084c856920722ba3ea4a0b89510c0a084c0a78e8912921c8c15349518c0a42a41d4821322ce010c84f90ad03aa0cc40a4920722ba3ea4a0b814f083e53b469485992c363f2c28a4459951e2e945ec88d917fa11645f345cb824e053c22d91d51c0e391c6a28cbf1e01049e4a885cb024e270e3028213029e010c251893b054e27bc3758a5700d204e4313914d2109049e09385cb029e475473641278b9605fc4a886050a9e0a9c316814f088e270c30282132376067c926925d08e638fc6a1901905164214015847b185e43640a3815b029a278c2078d3d024e342a2e5c9510b9618140e6909f028e053c021893b054e1bac7cd45cb8c0a172c8314951878618141099223039e45740df8fa9290607443919345029e25444d98d271d123aaa4a8c6052446074439193450542053c4a886050426053c9018d1f1cd91f264a587c888ff11fc4f44dcf83f208146774b51a57632ea553c50902fd2806500934a86eb0dd49fd89648e77477c4b54605829e181471d814f154e18146e792230e762d447d8821d07861c5425189ef1d56459c80f8a1e8e773ec4b1d8ce12582520c39d4b518c0a08741508dcf0e2a2a9c0a792551a3e2d4450a4f738e2a45926e7c6051b9e0a9c38a814f22c9373e3028aa7029e3ec44a88dcf1cdb50ac9274dcf9f62254410e82a10e2a010c31684471386353468fd0451b9d254610e83c3195e08bc11890ad22ba005468f85931f524a2a4a5c94b065e0c8c4a84cf9a06e006400d912c96fb2534192897e93c703945be49c39b1a33e24b5c89d012e24aa302c96b154e053c4f1916716a226ec0a78aa712d6278c8b38b510086270c83e8a1b141618146fc4e6b91d202544c44a6d8cea37da4f1c9e3138625ac553814f0aca128c42e89ef13cd278e91189c312d62a9c0a7856513c629b44e28d8d08d2346a536ca6d219e0a94a4149e38086349c4368a1f13c62922693cd272581270e5538479029e270c735918b22ce1c842a3929924460dc47b94e6b829e2a9c4e18e6b094627bc9ba896a9cd7087439182a1208a373c50a49c392d62a9c0a789c322ce2d4668d8d8d16a250ec5ab8e6b04f6433c1748b9496a3488c6938ce12582520c54c832714d527c66708ea49387053c25189ef154e25ac68d8d8d13861c0c13d8b9508fe585467089b49387087491187230542349c82292c11b9e2a524b6d4dd186925ae7368aa7029e010c31682a712d6270c4b688672125270e553814f008618b42238519249125ae73682a7154e053c021896b12da14646a18d8d13e22a847fc827b07723384b0988e692db053c28c856492d72a9c23c814f1cda0a9c28c861f154e25ac6708caf054a25b4313496b9cda0a9c5538473029e45943828b511b1a010c4b589c31e0a391c47c8bc304ae0384555885b133539b69118ce11cd935366a689ba9cdb2a9c0a780430c5a39b44338f851fea424e4de886d19f13fd60a791d49f0b2a9c23c8e6d954e053c0218e6d0aca459c901907d1b19347e911862d1b1a349c8498d1e9cdb1c8c553814f0c5a111c7369167208a495a736c21d078645748568fa90e462a9c0a78e6d1d12480a736d223154e053c3168d8d1a4e424c68f961513853916a2095dc9c771c5494c4aa7808602f4553846f1c67020c63b4aa7954e053c226803500865754571817f00fa5772553c0431c764c7c71d8e330086053c99c8aa69c6739b40a7817d215a481c0218e3b253e11b48ae8cbb267209bc7228371043a1c8c1508fa90c864e5c75291c70a8e103c7b98e3320c641e44da8b7f27ae2a3a7b9c913143228445078a1b1c7a284a736ce6d029e38ec79ad33900862a9e49d8715154d39b60a7817d215a481c021929f08da457465d933904de391410e8fa91cda)) (q (ReplayFast.packedGroup 6 0x52ca0b90e728a20914818462b93e214bca4782a7044603cca208fb50122010c31581212bba57640c18ff08c575764690452f93e251047da822301e6086c297814b282e439c17590208a5f33844f884ff1f6a088c079821b00862e6c69082a70e3e00dc8319669017e14bc87d856507f61cdc31c862a9a43010c4f196691f8618e450a8eef1ac209647b04b9b9736428c8314b9b8e26086c0bb8149215a51048318d21074a54547a149f19f6a086c752850913e22d361528fd493e3510411180f31f6a086c752815b20422e6c14f8fb113e24014152858f2a9a092c2b38043142a37bc6a8426184c22d325cdd441044603cc7da821b1d4a57740c1815b19623494810813302420244021909b054a2e6c7f8cf171fe1426e7da821b13e140c6658803525c93fc65d5897b041e06a43ad87af22c244fc6384b9b8daa429c5cd4fb584463ed41a290629f6b088c640906305ca0d047da80431bde3cba7dacf17214e5012784cf09059d088e10d80ff019a032c1118b9f0c0d39c668d93f09b8302241ac819d1fe20ed239bc177240e3f2c0a387369adb056c08695dd24de333264ec239193a505c8568caa8a4b14942214c2d9cae51442844b7f97b22a3c3018bf88fe73f2c3f943a580863ec41d291788e6f586c9d1964e8c5718ac547444d889a35b41298e708c6b180431a462b95962dfc5fc914317f9018e0318a0e869f166c2204063a17a52ec5b380630e6e3e741a78c2c844705b40b08dc109f23ed4111821b179e0cec07f80cd04920f7c1a080cb282a51040219031045e08c400a85910c56593c220903d9b9a2b22818c21b179e03fc1a080cb282a08c42c88dae9b83086c6e08341179d4066a0c8fbb96ce310c7dd90bc86bf022408a835f2c1537067d183d7068e086c07f9031019a08c47e4858f279e1034581804301be25ec6088a15152a0e4481e8dc09f47086c5e74bd581120d7c9408bd48fe73744610479f94ee2a3c5358a910fe62a4a07ec33b219e27bc374864d01fa0f8a162cfa3058907860f0879e9c0b501484d8f169a431bcc1d293c8926f009c8e98e048f3f24dc3cf4909a3fa0bdc2c98d208acf24242b38981070225527bcd01913dd24264848a9a9e134e8c7364df59dd202344f14defa5ee2852068c51f01a1353e2cd85b897a7454414e8d9d17a51bd67968f090dea353a233c4671bea11946f7446788d2119c7bc4dc19b823cb46a78f0908d21bd25b1d0cf16c659da1e3c3c722b2045489342e387ae0a9a166ccdb059a075c0fd818b17aa0cdc16942cd85c606ec8ac82cca6035104b2951278112449a162c2c50b392f3e5e780fea5ef304481ec5c5181d2f3e06782a688433e5c2104acd954240f455c4197832e2b32501cbcd179e171450152ef831a3e44b038f66a5834c5499c52b5851658328dac641163d378654291b5125536666cc8de0a56311749584cfb99f63702958c45f1b852bde6ba84651add071e05e81c7267d24de57b8936a55f0e348cc411f803e047c05b4e6d9cda4ad243dc0bd006a21ea954c09519f549f61a182b09b070d041584cfb99f6095c6c14c4396ce55eca0c44058022006c202456d8a864e4a2b5c56b0ada310a934d16b0b96479a92ec06b2b95495e37f825098cf319c4c489ad0a7226928e2c211238a03a2927c8f9093230f214ac2952bdd49369fc8f7aa49307c40ff913902f548c620f8c9b024d480e5938b3f0a6a2cd208fd1ab023d1f4e2e987d2a07f45b490140e78e12039a814d0291eb529d67df903e87d3118c1f4437b86f629d28d3c39f234d09ae069826aa1d70e8493445f58bea43aa912c7070ced038e1e380e29a4b05ac6924fb38ad63eca3a6c20d0e991f4e38d87d294d3086c5345203a40e5992574c53d15d1408601a9020a3e7130c86140e78936039a7f8c54d1fe1204e1df8812a3bf2d2c9ba4931aa1e24c237ec3c32c49122637e8488999333244cd51dba9ce05da225c44b11f14756314840509c144b6160960f062e4204ac54405880a3c2a6eed4bb2832095485e49479572251c44e4b79812a25121c2c66b0add0dee1c2837b07262de20d3c1a71bb928960888a07144a0b2a493cfb105610dd61ba89269137025c44d49bd812e26f21b0c3610add40ce8198d9ca203036c15649238c52036c49150eb853243ba86cc293055942a62cc8669273d424e037907180d6007a814c6751ec5407e9b88d6e9c83390476d50198df2419245ec32f064e22f264cc03919313fe608a82ca98cf4f746334dbb841a127404b90709a97352c0728dba9feb40a4874829c9fb713bc6144ee99f6e123c31283e49c13124464d8ee8834f069c7044fb5843e140c0bc4f8583f2124cb524f81a51a110a785c0d5092539b61e282ca89c3007c06a84e09af72fe42e28bfa997b32f40e94c6b84020932633cc350a7631aa359c6b306d5069e0d281a71af52daea2e895889a72dac2698c669a1739b478e4aef9a162bba774c48f091a03648c84e8989ae43a2736cec305b23862479c8f31e1525660fc81f103a5248e1b1953904111216242892312b20d2c1c184849c8f01e43c84c458492423487548f3988a23cc24b890281ab0354adf4e3f809a124a715cba1070e25c26e7d59b069134a64bf84ef12ed349ea5e8dcf19de146c65c4d1f8aca49b40b695ea8387070c0dc82089a332c14454849d15f1) (q (ReplayFast.packedGroup 6 0x3d7a097d6a508e618e2055c0ab09f2010c02980710bc605ac0af821b01ea5104097843d254232e4a0c8a8e825f014ca2080f5274a03e405584f902d6057c038806d00ce086c021812f22a240949508cb90bc647f42c88f851b9a11cc770941917b104be02980f50156057c0ba821b025e414c12280fd05d20c42122c0ab025e46f4298805302ea086ca20815f01ea13e402180710bc605ac036806709da091436492a1197252eca0c90bd04aa2702122c0ab00a605d4097905306e251040af80f5053e010c03885e300da019c36492a1044640447d88f05048a2d4c1938bfa848b28cc51889f5145a273451a870d0d4618d2111cd7b141d04be029944101ea057c0ba806d04360a9c950812f062235fc1e38f78825f086c0299441015613e407a815f254232e4036806700e21b249d2816b02ea13b4021812f202247f4484858f0b263f2cb1e83b50ce21b2a097ca0f280a35ec12240ab80a601c40ba815f0a1204bc07a91e900ce4a84111824f1f2e16642df80ab09d5088e8f4807104363f54031811514d256d2097c05302ea01c4616816b02be01b403380f901ea51049d286c9254240448fe89090b22164c99180ab074a157c23c885d1f963082086d11d13c502ae10d92a11095018e9618fd480af2f645bf8ba517f225d45f3838b025d014e10d80df044603cc029920500c62b0c0b68d25103200ec223805709fe13f41368e572bf6401414f859f2696108202bc21b044603cc029920500c62064aee810d1a4a05b4561815b006a020413693e500ae141428380ab291e0a9c803969707fa4514aec91312a5a3c5c79540aba33a370202bc06302b6088c029920501e6086c40c826d1a4a05b412f80910086015c28191c101563384176905306223c5c5ab8eda8157244c4dd8a0f1436340c1cb85430d8e1e0413f405780c6056c1118053240a03cc10d8ac3103209b49f282d51a4a111c01d816d01be142402b841305da57ec8028311053e167c2c88593257247d41a594ef0156477c8168d131a8234e469e8d310b5a1d9a055cddb205a35d2031c22300a64814079821b00c602ac0a68fa921b60a041a090628503020414040ab8446014c040844d0446014c040866b240a03cc66880ab06ca0cec14f83732c0e32821b2c22300a60204079920519a205840318281808655f49f28037003e064c21540638446014c0218063029a13f427c84dd09ae436c0d9814d21b603cc902821b1f520dcc64280df054e0a0c80c8bf680c7088c0298081089a088c02980810cd648140798cd10156018c19d829f07be3284abf8d4e80c7088c02980810cd603cc9028cd10156321410d80630a06104c1409063054e0a0c1b2961b0b2640121b2c21b1f72060c18d920504be024402180df200a16442c992b906ca16e438287270daa14c41e7901913362aac1c58bc2879f3cbc6f0827d0efa1ecc1e78a028503481404083592c024c8cb0b90851f72165c2cd8fb7279e586c338801b0501018e1118053010219ac079920519a202ac642821b0086037c0d9850900c63c5cb0b8f1d1e5e354c72a85a3007a40b422e8f30889b00dc5d14373810219ac14f83df2afe54e2140c3590d96421425c819c81574814343868d2bfa0d946d84063a3823a1c9e1927b0155014e02180530a0614142f18062848b2e945a9897527fe2fea031c22301e6014c27c85030436018c0ad80352602510440c91c10502111c658810d02da141406f801f27ca091414f91bd20f220e46128c6a848b00ec1538f17048a4d2c8028ce10b3e40b469a4281a882086c5e982a70e4a41e441c8cf881573ba42054063a882014c282850309f2088c079821b0086037c0558fb9050205dcb348037200a02fc2c785930106182cb0d83a51f860dcc14f905315920ba46db8d5b1cea018a1b9c2a726960a0c9f84281843651041118161050200dcb29428180a613e4281822301e602ac1a082a717a6086c7dc850509da010c06f84472382279478b82ef0dea3cc45c98f1d0c6625f45aa8c150d9a305a055d0630445014e1119007044603cc10d804301be14bc28384fd0c5600dc05583c3053e418c8028fb10b1e167c2c9841f2c36326c029815b1a4a33841528cb10c0e111caa690cf0076015c2b5828106e610848168d1c884340b46a243738ada273a140c04309a615b451740539f62086c02181772cd22e8c0298565010645cc7e58aef145e113422d8c231df902ae11180370c5614bc27e850701e60244276821b0086037c210812102b6107c1fa906302660bd41768373088e02ac5b7873728820a9c8029179074a00ec86782830b261bccb0d83690502243c4a9895d1ce21c0cad48d4085030a04269cb951db50dce0ad965306e61bbc1e286f701061b442b2852d15de26546594281a19e037c14085310a2a56c480f428180863b6c5db828112d2253c19289aa850306c43ae875f0eb61fd43be87af09a60a048b086011799145628a8eda8843086c021941702ee0524210841e939f295c48b473780aa007a2b6c9cf13d627dc5238a49148a246430a865b19be15b2315c52f09fa141c11180f3043605b4315944120c6401417283370682164c20f8f970e6e0a9cb0d829d05061bcc1b489f128320de479749f18086037c7dd8bb88e6f0d247cb83a48c573204111452f8446086c7da944113e214bca4782a70c56) (ReplayFast.packedGroup 6 0x1d0e8c4893687d70394761439b8a4e0fac75e839b28da3b2a1cdcecd07d63af46408da308d20e6c69985a105c640ac14187bb1f5a3e749738ca51cf6108471c43eb8e860fac83147438e86380a1f5c2f31c060bbc75e83eb0e87368c0d08ecd04f60e6c69985a508d240ac3e2874524ea3b0a393c5a70b6a104c91b46bd8b4a11742fc43eb873634cc1798e03004a0bbc75e8ecd200e4014765859f07d6037c761863308ba410c91987bf1c72208c2108e7b04ee490a1f5d0050b3e163c8038ecb073634cc1798e03004a0bbc75e8ecd06820cdc15882a70c5a0a0c3b58e39049e47742308e7b088e17bc13b85f887373b34653803319c63af41cd827704f608bc1198e7b1b46164404092b921e203e463b818f2a3e0574a81439ba0223b349788ecb0b4200cc6718ebd00b20c6c65382d505e6380c3a1809101f21e043ba87c50f7e1ea441193cd01760fac63b82151d92067c1cd43eb88da3b0c90e8ec087371af4262889f07360fac39385848f03111c2288fe701063b023bad4f31c051d0e1798e0325e23b2c2d08da308d21d0c41287c329e51d0e1798e030066338c75e8da303424bc47658ca7046615ac2c889591d621d0c66d8cf104e51d0e73d83e91d85029603b87750e86208c83f80a5070652823b3c08b274903de01793291fa203dc65447658dd21c8c6e7475f80a251aa3aec02d005635f21f5c5a50c660faa393d1372b211bd65ba8e068ddf395c64d93f68dab049c15746cd8dd254aa364d4492b9d1b1eb3b824f024d1a3622e8e0a81d308440744687802a006c92295c483cf419415541af9b7a580a070c1e701c206ba336d4730d2119ae44d8a9e8c6b00c40bd462b873a06721f3c15707cd182e01993e68c0f18cc2fc45b99c6a0cac31986788ad724ac2b5892d22ce24922b5c56b0c5a15b602982b08ad724ac24089248abb32bca41452f8f6e2002296c69f23710e166df838484cb17bc1324525805622e48d24515854e0b8c40544eb85d61f5a26dcf99093d134e09b8131003e46ac6d644b982b604dc0988213093e006404283e71ad912ce35e860c893f09cc13880d719b5116e9098051150e5772226c8e3012a25fa11ec649290a08f43b24421851209b4887440d97ee310c50a43fd80a6360a128d2191c7e09421e7cbe111aa126c5eb43c997ce126c46c43a5802a006c0394373808a03721b2c20d01cd0c0e184824a85bb284c50785371225088e5bb8d9a84373b7c79642158ab21b52059c0b3042a55a20e1c40d09ea10420d9c6df271103d64bf8baf1816531c60c40f39b922f7a067d4b7268103361818bd5041102a652e8a9b14d60b7453b407189b6586a036d2091511019e259841080af4cf495586ce80a75104029900700ad014e02b92f10086015c036805304362e7c07f91551912032c03381b3129101b60298071173e4554644805300e2455410d80ff019627fc5cf83731291019e02980cb019a463c8b8405780ae03e402b806d00ce014c10d80a902ae04c40e18957036e03d464540a98152015c038806d00ce014c10d80432956033c1d480f5054e472cafa93a522b23ea400e8222819f404402b40a980ae086c683805280af014c1b2813900ae0d941a0805302723e8c06780b3008602a4add80f319b6540c1a0834528ea3f0c7988f7f2cfa10f2054c3650682014c0548fa286cb418c029821b01fe2e7c06580cd1292014c10d80ff01964554066837313fd0c1e153833b049509fe5b4888a838747340e140a981520b8a067c0530436033c09c8137026209fcadc8306819f015c029821b019e04e40ac8137026209fc183d1cd204109fe10d91a8819f033c07980530166526410d804320c6401464091ed2b723a2c1a085910b26540c9718cdb054e586c7e594751f22043413f8acd27be317c1c68f31134e1804618427f93723c72067c053043603fc1b9895880af014c10d830680a7510402b92f100a6086c02b80cf200e03fa029c05725e2014c0bf805704fe3f220cbc147122102c636f867880af014c1b2869700a6015c0588157074a033c10d806700da0d944b78ce9093e322c14f819700e250140298ce108e63734af68be281630e94058829f0436015c03380cf00da014c1b2896f003a01c4021817b0fbe0534111c697269608cc2c9928b04463c121d2c0b1079e04cc02b815706ca01c40368053008631ec15291cd23924a8434b858f0b260f1c645807f20da45ac045808908e60e942b184bb07910f3e02b80b10436014c3ef836502f605340ff807100da010c8f382330d2e164cb0d94230793283c5fd8b53064e283c56582231c862d4a1e3c3110cda46021b2c05701f20d921c5cdef1e450d96021805300ae019c036807102d202c40ae836507920cdc0cb810d068250149a182331e6254142c88b7f2d4a11ca1b2c0b104ff0d0415340b1a022015e029817f0a4e014c1e3821b07160d045e78365008605e405882a702f20524837917123b20d0419b831b006e0b9413f8df500ad0f1e177838ba0c6014c10d8cfe86e70f5c5e7436580a61092140ca1109de286202bc0571c0a541213fc2f32b95015e02b8a8e848b022c2929538825f38ac57c40ab922625fc2e2897c80a7014c07a80ab0a0a13fc029815f00e201b4033804301f251049d292f1202247f4950858f0b224dfc9078f85192e11cc097855d15de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456a079c23701e607fc27f84b516d202bc2828053031e0f1410980a106de14a4a6195fd213e0a2c1b940f389fe12d405785050a0e063c1e2821327d632e4b0d9491267616642c98f11253a07440794237815e14140298507031e084c14c8c2f22b2051c11b948f03ae29d466c855b12120ac211bcbeb073e0e8c1d383e90ab61ad466c8fbf19fa166c2c98441002608da1f4c3a7073e103214cc0af0a0a014c2838beb05320e7c1d383e9081b3f2c22c43e985320e9c1d181ff015e14141e2855b0d6a336404393d9088257f42c89135213d0a660ff80af0a0a063c1e2821300a6075c0e98a75038e222c66c802f0ab645743559089053257f20f9c0530d120fa420640b580a61b52057c21300a602bc05a8c2f06623f3c0f9840d83960ac20f9c0af00a6084c05a8c2f06623f3c0f9889b056107ce0578213016a30bc1988fcf054d02d602980b501b6558c02981f3016a036c1f482ac83e702d438d83e901b639fa05ac0af031e0f1410980b503aa075c1cf81f3254e141c029868f01ee45720f9c053042602bc0c780b503ae0e7c15840b5816a0e7c2b6871b2532072e34181f2816b10341478213015e063c0e980b5081a035c0ff84ff1c9a12d40e5850700a6084c057818f03a602d41e2890e8397141428381750395103610980af031e074c056850703fe13fc282805312a256041b984b522ba072e347840c815f063c1e28131026e577406a84b90a9e07344928137031e0f14aee813101ae072c09c816d0426446ca4386e7144a514487680ae924b4a9423944b9826e063c1e295dd0262035c02980d5039604e40ad8213210e26bcac0804d28a22894503859b0971072e0e581cf08f124467e88372921f32a48ae4909874e2b4245cc34728a2520c024903f2cb90fa61a39560864307dc0fd95fe844308841f1421bad463cc419087bf1046371410d83e91d2d0c86a7983208453066425b409d80ee00a408281a1045202723d0cdb30f070ba48084779849e16648974569877a15a23bbcea704f2378a135c59d210209aa160c2c121510cce9588d1084c7009c2d2833304c6379445c87450f8a53f47ac47398b4e31e2199ccd708423aa413c82770b4a37947909005006e401c8318c8105ea0ba42c78f6b05aa3bd470e8135020a0ccc6b282590e710cce02480f903c64ca41f693a52845098e83182d508423aa480290071ed6167c2c782630ef21ddc7d687c30f42207c97492431aca18b487280f90f060ac417c887d1dea0f2c2e2833284c7108475485ef200a401c7b5859f0b1e098cad48d6522d60a0c7d586071eb1098e004803b1fd6098a45cd21f24e63aa440e8f48860b1ba41828e6c913f488c15546e58e1e0cbc99945698d4615a4372489b8e364592445c4610c0a02f2128d15121fa0942425c575177a0cbc380483983e245a218bc01d0026099c832416780a6059c0ad8dfe811f023c7f4831690630b9418095d0904b06842b548198b6e093400885a721224b3486648018bc6434c0934783866e42923bac47b250512ce23284b28c1346bc973445582ce11522e4c6652ac91256029813104dd115602992f887d7052c5b1439b80a60aaa11fc63f1e1504d609a823f20c6368a11fc1351f9208fc1cd8ebb1d96168c22a8d3304b20fac39c4455826a404211fc4691d9902961f780a50f7d01ce0298072826b115409a8da3047e34cc76685a50ae23b0a22ac23f1a6604d46d18ecd007e00f475f8e3919360a0c761907704da39ea11fc05325e23b2c09a8da31d9a115417a8ebd04f608fc1cd8ebb02d6055c76386970cea0ac44e4905304aa2ac471c8fd5217d115622a92f11d95115622a8ecd0b4208fc01981351b4611a41cd8ebb0466163c3ba87bb1f5a125471c916b08420a0c9738e7a892b09544e386331d851156766839b026a368c75d82791cf609b471c85ad04aa3b0c3198782847f00cc76681351b4611a41cd8ebb0c5a08fc13d82791f423af473d8ecb04da0bd43ae8e390b5a095497e423fa5e2115424a8ecd1d9616841cd862d026a368c2348ebb0eea1eec3de87bf1f3a1cb44118e4f1fca18247608e7b0b0e537c141823f051238e211fc255047e4c842e444959d9a3b2c2d0839b05ee18b409a8da308d20a8469f8e7b1b8e1dd222ac39b05ea488c8fe85a7073611540b5869688ab47f42d3839b1d763454381413580a604d20e0c03d158904d60e0813507360ac41d4813905ed070609a803707363aec65380b72baa01f41588fa11d96070412c82551a6638e48728c8b274a08743ef41c1826a3b3401b8fa11d960aac802858f056202dc0418ec1253e3b0c248863314523b9423e903503863afa09ac2d5073604d470182f70382115401b80b7010601f494f826f26520e6c75d90051f42163c2cf8593092a049c12793651faa425c7624495805a3b2c2238ca701ee4e94763841b197619d4261919524c111560e08447073604d417b8e031d9a0b540cf81d11d9200b4262906b0f8a1d5c09441c1873604d417b8037194e02ec05e88c700fa3fb41d490050b1e0a9c30f94e7053904d601b8ecd07360bd475e8135017602f424a88c70106406ca3a8ec9290e3b0422a8a7a826b00dc1cd8ca7100206d40e08135015a007c3c38051024d200617a839b24463b3417a8ebd216239ec13b8ae301063b04316883105060a9a3c0c4d71c5d) (ReplayFast.packedGroup 6 0x168431684ab23fa164464a80011c0243c42108dfb0b5a000c703825525fa529c3ae88172bf63e741418006800733c4139806b02de057494340019c4e4bc471285a10c5a404425e80030002381c7de82e504ee04d4921834d103e3eb41324001897a000471392f11c4a168431684b900860c6c2118e0d04ee490c40f8fad0ede0a0c44f82a68847389c9788e250b4218b480888070846134c6fd825505f64caa269d1fd0b1e404487294e709a5108e01992f11c4a108c80844bd8066389c9788e250b4218b425c85ef2022010c2fc82771c1a3ef499484bd084716ac2d68e0f1bf6012c64d90271f2e108c269c4a32d0d12f69788e251c4e16841f787bd0e5a18b48fe858f192a4bf42e382550cea37ec710804903c64e9225cc5ef1afa1d7413c85f8895712ac22392f11c4a00cc02193e71c1e16aca3e8dfb00e6011c0228fd1074a18b48fe90110b2212e413f8273093e4a7c6be95e904aa381c7de934315a23c5a25cc03325e23894316804327ce383c80884ab088e16aca3e8dfb192a0d04150889f1c0e03dc12a875d25f912ae01980431fa20e9471391fd1fce16446be846920fa2a2c26d82791c0112863dd8f9d004e16b401e8257110e18b42558240891f094c6fd448d83f23e447744455a2a23674a188bd28877458c0934313a6d64544189440da882103422a843a891743a4189445b81ce311a22cd1fd024d10ee2068ae300fa418c01a95d505e65104645817e881b04e4831415182a20c421f4c58f04990f9e7c58f00815302a454c43c58fa23fea1d3cccb10790e367f4918086f709fc8d0901b0dd6079a13fc2b1054e187c14e426b834a09a62628205805a327a0ebc21302f605f41d3954683934ae4ae481d2835f309c60f8b8b16b20df460e418b842601bc035815d039257120a7c2132bd6457c849906e81430dec0508aea815f084c0eb81db20de01fc0c5802f20e1028635c855707020e34572406580a6084c283817b029a0194a8b808505620aac38f810d0d3219849d940658a0e014c032956702f9019603285d10bae084c2839517222e028402985072592084c035806f12de4a3c94a865f04d60aaa050c05300de01ac8d5821302ba48e4104406580a659cc1a39101042607e4102850722e22124029806f010a545cb398345068e028400f81ff082e019434585d10bae037414986ed0d5a06ba050c0d3055d02161098053078a063c0508085029e02bc0bc8cdb02f621241a386850ada1764751861d0c3e3f4406e40af829e0284042826902fa357404280a104d202bc0be426981420f9c0a7808503fe084ca8b818f00a6057488b9531281209a41b7829d2ac63a4a134c0a1010a0574a98827f073e50240a78053056209a43e9427f82ba014caa3827f22350f9e0a780a125e2348a0a7c0a1029e1a5a1d3c05304ff00bc198931083e72a8444e84991551053e1a380530562028493f40f3949214e450f40af868e15b2042c131026e02141a38159029e336a042c137026202840c783c50426014c05a801901e60f9c04294510cca45b4ab18698810b0f140c780f3191602bc10980a1026204dc05a807d1f1a469c029801907ce021484481392a62290c976864d2ac61a52079c0a102fd021610983c5031e02840988137016a02bc040808519ba05fa05ac787274102be09c81310142063c0e7948f016a02bc07980fb039a073c09b81390262063c1e2821301ae099c65e93a081f7014c15640f3831e28941b340b5826e04c4050818f078a084c02994511f26456402880d701aa57bc8b69075223502be38d80af13be0daa057d57920e902860c783c50a0a13fc05780a1026204e409b95dd01ae035405a81cf04fe29d425a8cd90ab61c4c8448ad109a60134a288f08816b02bc28280530a0e0284098818f078a577409b80d517d6035c0b6815b02d613fc109887b234e02d4a2890e700a2116c25a918f010e37445508c210eee3d7c25e8f56816b0ab438d812721da32aa050c0af09fe1414283818f078a084c02981f301e6028405a80fb16d209fc2ad839f0d6a336496d843b2b0a43f4afe8489053327ec15840fb80a603cc14c90fd2ac602bc28280b5042603cc14c83a70ab61ad4029850709fe028466c862121fa07cc0c783c507d203ec19f814b282e3d0465143e98b2631d4af0848b19a103ee1e280af0a0a02d410980f305320e9c2ad86b500a6141c27f80a119b23c44a1e80fb261a122cafe9011213d0e9e0c783a70aa242240e99463046d0a6605a80af09fe1414283818f078a084c14c855b0e261aac677429981e613fc0c78213078a141cb24859922a251440298505015e028435a8cd91f4e10ec61780fb1f3200dc8a640b580a6084c283850509fe02bc07980a1031e0f140ea8b3703ae1a1c8e8839f074e0a6405a91512c92514495640b580a61184109868709fe141c87e83e91ffe12842cb88b70be6505c12880b487d31184774848d2a42436214cd1d105320fa493d823687d34bb43d286f31ffe123214cd1d1078a4544b2490330b2e328497695c3055502860c783c5096a2da40508687081e425c35a933b22b61664b248f10814312d41e280a10ab6145c1b78491046e59247ae859721de3ba211bc48d0bea123a079c0af09fe1414283821300a608dc25a829901e609fa14cc4b5031e07543438461081e102c35a933b1e22)) (q (ReplayFast.packedGroup 6 0xcc1198591066e4394177807306820114a2093bb04fe572456896cc8437111c6ed84730bea086c6cc46618342342232fcded1b961c9c6fb41c7a7064b8c0e346218b8a23822fdd605200917e617980008beb4214a6f94912c31008e07280230e7e1d1402e80091fdd044e93d9491210902fe041803705de0bcc80280bb017e16447c881128baf00dc89845d18bf63c6c95c459fa9224ae2065c0cb07ba0a9a07fc2bb0c923daa065d5fb221e03fc8aa82e5019653fa2cacfc92ac915c630a82868aaf1c34acb40b18db202c20f9cacd008607ca2a8c08701aa110229cc053017913fe029931e864307e419040fd843a03f2181c6f70605058ea20816289bf1c5ca4a43058df20c120f1c04d03c5134e1d0904e8973064c5044295809a0a52259cdaf21fd12860fc8fde891f4b14b2744458b4a17e21e1c4691c2d0d8e1e18ef6860719441b142f1a8824b42121c5b5121908fe12192b2847b127424c8bec844f167421a85fc840f20845a041c19fa6275a079c86d0ad626f443e40a38e1a1c2460c406789ae019a03bc50702fd017e38d898e800f25b465f400588d60c9c570400180be389c00380011a1e081c6fd8005200e389412b8e19084a4452002c2071bf6000468781c11c4e16946be846907de1eec3e28f9d0e7e538c703800504f63834a3682e326063892002c2071bf6000468781c11c4e16946be846907de1f1439f94e301e638947e48fbd040e37ec0008d0f0382389c2d28d7d08d20fbc3e2873f29c6381c0798e251f920b9409a82d51f42004c03b8e010e8a1eec00285870b16438c0068fef1c3100161038dfb0002343c0e08e270b4a35f423483ef0f8a1cfca718e0701e638947e482e5026a0b547d080130b4e01dc70087bf10461d143dd87890f8600f411380071fba12cc711823f047a38741789273000a028c70883830bf6537c28b82bb088a191487e85b521650bc606f8d82847f1694a4440f38002343c0e08e270b4a11a41f782071bf6095c25080df01e5081e71384211c0217bc000805f038216940bf831b047e389418180779c4e17bc0e085a51afa11a413c8077014a3f742928e0d0d72067c103405f9c4e169470c845d00be389431982f1097238040008d0f09a610846fd42f19c32389c02f8e250c66123c708845d000e0bc40008d0f09a637ecada8e0918da383a178c05f1c4a13fc2478e271c3211740008d0f083e134c6fd8f9720c610847178e0109be137413b82f080bf13fc70c8e270382410c3dd87c7091e3844803805f1f4235f4707801124ce104c3ba44ff9c4e123c70885ed1c3211740e085a50c0e13fc71241c1804e070227fc48f1c22389c70c845d0b4a4bc4687902b0f8a1d1490584fe891f001c24785391c4a104c2da940c8a73389c70c845d0b4a123c0008d0f20561efc41187bd0e5a1eec3c4863309a637ec7cb881d05f2380425c924304ee020c01b90631c1a1cdc16a8fbd100e040412c82b90b1248d2247ce271c32169470780011a1e00fc2478539200e15c46be45399c32000471380071c4a107c3198a96891f3864713845d0b4a0004687902b0f7a1cb43e2873f0f761cac013805f1c4a18cc269922f1bf6096440e8e071c0212e413b8c811c19017e713845d0b4a0004687902b0f8a1d1439f803f004e169c80382311afa0394406827b00be38047de826d091d134e01e85a504ae5222079c5a301e5118e978817e8383000468740f3a62e00243c840078382380407980071af903ce71385ef0002343c013862d04f21af470c40079c4e070470085ef0b4a0004687802708c618b48039005006e418c712858f000e0b5497e92e9110e17e42c485ab0f7637ec13b8e0f0f12134c70680551f2e326c18d880705d20be47ea80f3057210448a8810123a907060008d0f0382389471385a5004e118c31684211bf61dac443828308d257ec6be41c188c6389c0008d0f1c32401c2108d7d1bf603940e044638a72389470c8e270002343c2a88e07200e35f423182531bf618b42d284b9084238022a8c5391c4a386471380011a1e18b480385a71afa4a4c0118e0d04f615447008fa11f92004c16a82e50b4a165435e9043026a00342c3858b25e9154629c8e250002343c8038d7d1c4e169c9498e0d04f6008c70c862d0bde1af229cc0011a1e096412b8dfb09a7389c2d080011a1e18b42108e01004e17bc7288d7d0607418c0038fbd1c3209dc30342f1ad0e3832079c043248a187c7cd82891c02010c0008d0f017a4914230862d200a401c01b90630b3e389400f8e27004e4ba404185ef0bf21eec70882770f8e48347068fbd0a324c7c1d7825901e6388a11fd2f11a1e08fc14182891c023864713907709fd08fe713881905c638342db9163003600640088c9b1c1e0c0c64a862d190608fc70c84ff25e2343c64a827b08c6039441382f11c46384428e84d3088913fe8038d7c89a746d42fb44bd80a63302255c04900e5108e66a86ed02fd00069788e251c4e00043198e18814b1d7423480a48003404400092f11c4a389c2d080530562001c211875d09720fbc70087bd08421cb46fd94a704aa12f2211c0331c4e014c003800105560a0c15891fd0b1e40449788e25192a12ac6fd8423097b0d0470344ab8092078ca73821d041246acaea442384aa4bfa000ce270002001e22e8e18800300cc71392f11c4a) (q (ReplayFast.packedGroup 6 0x9ec19c40cb8bf20b9409a8105005a0b540658447014e376ca7980b30f890ce631986070b0a161c2c585e90bd61aec2e382bb0572196c9c483bd1021099613b834d00f609920c9cf531ec604d4afd90050922163c2c8859325720d2ca4882bb0962019c2c484c920d23cf2065c0a7088e000c2fc82ef05ca0b540cf8ddb0672032c09a8f2f1efe0414a7981a50f761efc7bd8fad0f12208c2368f5316ba3acc9db90052bf616442c9829f257238141a59491032612dc07f40cb85aa0b9417785f90006029c6ed84470196358c1bbcd7529e61efc41187bb0f1200b431981351aa6041424f40cb888e4ba43df88230f763eb416a82e505de17e400180a70672376c0cf80cb1e3a3d940d28f5f08da3d1c5ae8ea7276e1084afd80df1cce0a0c7c340cb888e4ba43de87e305aa0b9417785f90006029c19c819f019614c40d2846f1e62020c3198c7701be1292065c44725d21eec39582d505ca0bbc2fc8003014e0ce401680cb1e563cc423686331e2a47bc78695b51caa0dd612b8886819717e41728135020a111c97487bb0f121cac7d6831b05aa0bbc00180a7067200b46ed819f06863df42368f5523de3cfc1ba82bb0c8e0ddc1e88397205e3ad49db8a7f053e032a1bbc2e5026a17e408282d5088e4ba43dd878905de000c053833906ea0adc17c8f9d200a3e5c2c88e7904ae329450d89f305063c3a1bac19f06960dfc1bb834d1d6a4edc8fc829f14fd0d0e97487bf10461eec3c484b8867300b46ed844706720d0ca7987bb0f7e1e24411837507fa068409a8df9020a12e6319849f893e1a342c2858b06fe0aea24fc397070653e430343fd9bb6371422394f30f8a1d1401680e51e6218cc406923307e33a5c2108e5486eb19846a943439e3a06846f143399e5e06846fb425b84f615aa059c7570249029e05385a70b6a096c2f08339068602cc02190071aba11cc8428f97054e09fc4f193d4858b0434153425b85aa0bcc17282ef0bf2111c053872704b60976a82821a84b70d0405380b305de16d439385a700060b9417990052ba611e4239825b29220b14859938b1d0207b42c1855e84b711e4ae9825b1d62525a12dc3792846459cb0a40b3814e16d439385a7088e000c2fc82ef05ca0bcc16a85dd0bbe0d0c364825b01be02cc802915504ba1acc1ba425daa0a09721bacb9d132909763a18d5284b7029c2d385b524fa1772053c5a7200a029a0fdc54d2c29029e0fd825b09da0b9417785a707fa0d142e1831b04ba0dd492a847908e6151c213916717f62ff45fa87072252200c41f80a7066e2d4a1bac19f09da010c2e1847908e62fdcae985cf2c2a157c21a86ad0b3a19541a086572ae2317451786e5178509760fd825b05e60bbc2fc83fd068a09741ba849f08f20bcc17785f904ba067c23996152cfe1a941f8449f84b60d1427a847908e648fc1f8c57329b10dd612e819f06ea459c23c8473247e48821bac5092ba63baa12ed627034242e20fdc25b09da0ff41a281fb2376459c02185c3063621cc4bf88d30682258a0fdc25b09da0bcc17282ef0bf207ec1fe83450086170c16a8341066e57ac12e896310e625fc489894d0422196c372425dabd6574c23c96150abe52442b589531e6242e42d2875284b70bcc00185a707fa0d1420e923f21a210742f085b3247e107459e94c922e2320c23c847319d6124c28e92ab003a3c645fb40a58b4a029210dc135020a0fb20fdc1fb011611ca0fdc1f90b4e000c0fd85990b362f44249861d23061774347841c83f711e4239851f03f607e42d380031dc62f4488c92d50b2e17dc37685e1083a0cdc27e8de8823f29842628f70815f06940d08df2808f014c1e78ceb17d5000e0ba80af008e00cc1198591066e439417782e500a60d040ae816f288215b499f811f043643c467882730006524466d8ad120fa274a10dc56d054e187c13f906510c62dac25c8dcd06e9047e1a0856d054e187c029815d008e05bc0199441267e08cc2c8833721ca0bbc17985f500d6459ca55800320ca12e44a987150db5000ea2090f1000502be17282ef0bf24bc4a2082f32a0a011c01982330b22376c19b90e505aa014c1a0815d02de15b4153933f0c3e1d4c861819f0202041406b90651b42000c83e4047806608cc2c8833721ca4bc42fc82ef05ca0bcc10d80f9008e0d0412e817502de057407c85930b2201aca2093cd04b640ec08f801f033e02bc90881010a9e12c49d6860505160fc4a829501098609dc75643f19bb60fc2023c21b01f2011a12ec0731fa20e94022929f09b609fa023c0330466164419b90e505de0b94023821b012200cc11985930b224bc402c82ef05ca0bcc18d834102ba01ac0b79441279a096c81d811f0186561c10c92110a9e12c49d680dd0ada4594382889d238a2a1212dd3cd1ba6082210dc34105ca0bbc019833721ca08cc2c8821b008e4a3c17782f300660b9419b90e50466164410d804700d605bca55815d22ce11cc23c905d054e33a4b3f8674808f0cdc02c831b00e626ec53580190036011c0298341112e29fc1a2821115321c3c1ea87b10f5e1dc440a825b04ba08ec21e8a510c3e419424f82730ad652445688a9315363c5cac4421b85de0bcc97882e507fa010c019823308e611e482e821b2cfe4f9c0259167068205740b782a7295633a433ac55f2c2a065400f45f58086) (ReplayFast.packedGroup 6 0x14c00184ed007a17e4053802500ce002417782e505e60b5418d80ff2972029421085a5015e032c13d8de31bae364482180750f7642ac32f40cb95160d042818d1f05624b04b3f40a581fe52e401e80a7025603fc01e80a700ce0bcc13b80a5019504ae6cf8ea71d4209ec07285a51c8d03fe0298003001200dca2080bb00fe01f466840af820a02bc0ed80ff04b637ca065c0cb1bad03fe232826a81973fec3b98264817f221402189f8800717e4033810505e60b54001950121860fb46ed90072971000e2d285f900ce041416a91f306360bcc17785f90006002403380a7007a02fc2d28025020a0b54861811f284603fc7a6807b1d5a032c08bc7bb20863d6a065cfad23f6032a07fc5f900ce041416a831b05e60bbc0018009014e00f405f80251ff61f143ab81250342032e8038dec817f009416a80bf098653dc08f80cb1e9a3fec3dd87c51f5a1cfc1328ead084211d473740cba84601ec756864f069a10947ad845d16f502fe2d290f2807b17e4033810505de0bcc16a8f310b4a00f4a8290c2807b0bbc798803d08ba3c7201ec2ef01fe3cbc053800925d21eec39580cb1b8a40142c8803d1e1a49ac23d8f451e2a47bc78e403d85de3cc405380ff1e5e17e4012803d05de029c07f8f2f01963714802858f006e4ba43dd8789196a019c00482d51f2e183c17c81c7290a02fc3c08f2081970bbc05380ff1e5e4ba43e287451e6217e401280ca81ff0bbc79885a5014e00242fc82e505e60b548038dc508d240ac3e2874504ba1c9c7868f1d101a54dc74b81131e29029e00182ef1aa603fc001812d00060bcc17785f90012019c07f80a705aa041469782e5022e0d3413b85a5040a2d9c3278a78822f0b540d08d09033e34bc1a68105022e09dc01b8262814f03fc2fc8067020a000c16a80a7022f35bc57b85a504d5029e07f80090bf2019c082800305e60b542d280a71a120684234820516ce01ec6af846904f606842d280790a49029e07f8009014e0b942fd88c70456010c5b48fc281ff000c6ba40a7800635d400182ef1aa6045c2fc8067020a002400182ef05ca0bcc16a812b01fe16940c9819f034a35bc1158d2f025a53cc3dd87bf1f5a208c5ae80a684c74e0c89883671abe114453c422b806e448a0c9c5a5006e31f408282d514b613142618d6f1ad604b4a7987bb0f120aec322819304ee4e0c69795d7038e0a2c0f78070832753cc3e287a905aa29e41cc94910d7212c427a855a825b11746b1412b9a12068413d80a51a5e169423482690a4a35bc03c807b1abd045e2fc8067020a000c17282f305aa55dc5b381171a1200a40d092a30259045e00185f900ce041400482ef05ca0b5407f82bb0f1e1f1408b8d2f0ba24b746af4117820a0aec3c6875504ee17bc3c5812a81ff019c001834b069a17ec69740a78bae357a03dc51724f5019e172813480b74d34ac9400985de17e405380671bb6002422394f30f8a016c3a2802500f63cc46e280cb9e3a18cc406837507e101ee16a82ef0bf2029c1728135020a019c6ed8009088e032ca7987c500b60094001831b084a13b403a81a1016501d666794f30f7e208c3de872d0f761e240128135020a37e46f1863306ea364419c84212d41016e3a28f2f1efe37dc0d0827b24ea3d8a004c0a71bb617e41728135020a032c223800305de0b54212841f0012016c64d8f9705f253cc13587bb0f120ae4a42864504c63c8202dc00900f6029c6ed85f900ce0b9409a8105088e0bbc16a802504d63cbc01ecf1d00b63952004c0a71bb6019c22380090f7640aa004c7890196029c001841f084a00dc2fc8067004a0b9409a810504560bbc16a80090e5201d407f803d19363e5c39b82f905720adca428645069610ac1318f21069a3aa207fc7890e563eb403d80a70196000c2128ddb0bf20b9409a8105088e0bbc17982d51e5e3dec2368f530bda0994759819329e61efc4118105283203fc52d838306fe183201ec07b0196029c001841f084a376c2fc8067004a0b9409a822b088e0bbc17982d5022e11b401e83431e8e399caba85ed0ed10d0e01281050c660dd472a90bd0686296a01ec4d70079045e7af8e7300b718cc1ba403da00a51042c984b1212e153c28d811725c609ba004c7c70f1201ec06580a70006107c2128ddb0bf2019c01282e5026a041422382ef05e60b54004803d00b639547398e671cee11b41a18e610da610b485e90050a16135cb14405b8196029c001841f084a17e41728135020a0b547cb82f90572521402d8f7b1ed611b43c0405b8c8a032c0538003083e326c03384471bb617e4a7987bd0e5a01ec21282e500b6098e26b8e89228a12c202dc58904c655d402d923480f7032c0538003083e10946ed80670bf20b9409a8105088e0bbc16a8f7f1e6253cc13587bb1efa1f9c236807b007a39e47048e8921d23db42648649095901ee22381051e6209ac7be846d1eaa53cc3e287570f760094115872900f63ad41bb819f276e037c98b8257084239e21bbc02524b1019e0018d630006029c6b98d750b420bbc6a98c7f0bf20b9409a81050196111c17982d50636109420f84ed005a53cc3dd87bd0f7e1e24396882307a20ddc369826916ce0ce46b7827708da34bcafd90050922163c2c885930b3e019a1e8cd750b4253cc3df88230f7a1cb43dd8789005a31fc09a81051a12)))) (q (q (ReplayFast.packedGroup 6 0xa16262800084d72a5c04a897c84c7523c2b641dd84c6523c19f866500a60a640ee8fc884d300c43eb426383ba5144131871f04d209ac65186ff050a0a448b594831fc24642135c21d0e3e052ca2890e70ca20c0c147826a850b510410e871f28a20cfc65186ff052245ac1738bca84d35104131821d0e3e052ca2890e7067e0d54b2082090dfe078a131c2630296514419f866504d20214b208cf52c66432c1424269a88207740a590e7067e014c1d983b10e2645242ac8213288e1bcc1348cb7074a505a135c21d21ce30ac45c426383ba0cfc332828504c64a5434a871304d50a160ee833f0cca172419e826b99ea02141d94263a8a207740a590e7067e1994029868904c60444134820505220aaa134d4412caa49e2131c68903ba514413190cb28820774873866500a6328c1ab83b3076232dc36582130d0d098ea2885b70296439c19f821d207e078c1488303194507760a5866503ba5a1ca4741dda882199434091cf28a2439c19f80530ada1c6ca27826328fa3a2c856869321da198c2e99473200e12d40ee8b1f089e09962af84770fe5098e17690e680db254c2b58d9700d909766c289e684b70b6400042438a0a156a11bd441084508ae31c804317d50816a20863f114d07ae106820f00a6232a0e3d4410a5225ba0d6d44104264baa0d2c14b002d068e10f8fb8832700ac03d41458bda27b207bd44101ed050610994aa825b000c17b412b800644d2089d0fd054d042e87e94df046d042630e90fd1b15041e2d286088193014c83e4093a8820a241ad82a707b20f6c1908bca808318741219520801f003c8b3821912ea003c10f919b0a8e459c91d91c700a62ff446c8bfb17ea2a3c1068707072e0254574400f8432003c2408975237a151c04991c717fa04ac5fc400f8126010491d91c70432003c4cf899d12ce2684383849b042225d44c8914f288a2c1c29889971332196406483d5065e245a064c9a10d3e259c1dd83f90f5a203c31787e12331003e04991c7001e2f24630871109362ff4620914f160e14c462c81871c922aba007c00f019245845e240c98126003c8b080c9223e2a0a064c00f0126032424d8107160e45845e0400f81260834020923b043e0fe43d887b50f5a1ebc3fa879d107e1d8440a800f01921c2424d810721fa2c1c248862907ea2fd45e08c570866453c2819445080a0eec1c785311896038432c85b9164a34b43ef8b5f064a050c17e872f09aa1924257810b030a1faa083c05318760f2407fc547229d032662a8547229e2fe2007c7af102a1ed43d58761030e14f4825895f084e124400795a51789003e253853d041a014c24d83c910d22eec28190df071e06b437494c7232e0384014810720e6397400781411871024e91d91c70432014c43b88fd11fe03fc47b810309022db404980c88207014c46c40c980a623fc064887681ff014c47d8547160e453c1e440c980a603fa049c53d0d3e1ebc40a90828083471c10c8053088e024c43b88ff11f62284089861508f603241e48481229e23345b685310a8e083c8b088f70f6a1eb472e94c7232e1d8480e8601035a0a141438029020601043a04093a476471c10c83f9088e04b4240914f21be14c42a387050212024c4cf899d12ce24d44d089990936084430a869f13223a0c4cb8659122e203c19795428127042486f86e90e0a48ec1fc820d01262f246308adb18c6316424d8145227e0f541bc893f064a33cc5b2414598823a0c6288659030e392430a80c5041a1ed43d687ab03d64074407904d0d461ccc2888a35099617143724093841a042486f86e70dd21c1491d83f9012631545e08ad518ae126c8b080c50c2a30ec3d887ad0f5e3a0c3ce883f203a2054625904d0cb2097c2dc91e5164a2e3c6798b5f064a050c17e872f05664e9a049c10901262f148b087af102a5692084c3bb07822b1a049c49b0d3e083486f86e90e0a48ec1fc809315b22b3c5638e83071e45848cb8ad30f5a18bc26640938d3e061c10680c50c2a024c1bc893f071e33cc5dd8b491d06204c5df4093818a061c1068109187e21ac5e38e83227e531c8cb8e5f1cba313c3da8093020605043d5800f2095042634f8187041a0424426908282131854062869f203a1ffc397880f209a210482585130cb2196c90d804102121f540a2412da38e08640298bfd12ea2fe41e48b0702572fd488f8a8e8227471c02988f111fe2c1c47b869f022623d474188d88227014c47d88a10c2a0f048e388ff247623f4383821910ee0fe432c880f0f5a236424080ffa2c22332065c5b5201902ce6d583d71b7102ae21e80ab012a3534310844c816302c436040af91ce19ac2b540a78a7610a2052c7630fdd01e60019062801f01e4007409d80a6229203dc5ef088901d690b84e480cf16dc742403f8e22294a01ec2eb26a90096001901080133f24001c03d0bf2029c033810500120b5403a80ff00063dfc6fc81a11bb6029452d81a3097e3df47b6807b1d6a3d9413a8960800717e401e807501fe37e400180a700ce1c9c79f803f004a3ad413a92770139009603a800900061c9c79f85f9007a03fc6fc81a1014e0094033810505de0b9416a81131eaa10840598f651cf21f3c64740a5804a373405987c525d101d607f82ef00ea0b9400481130bf2019c001805329720b54179803d0b4a02bcb5080ca80eb) (ReplayFast.packedGroup 6 0x44410e936100a615bc2c0c1cf113d15be2af84eb2a96400a1a1c0310dfa0d0c7d8819923e105ee10e814b201503c6029814d202e41cc0bd804b1fa203c22a5c4b9284514ee00c8d7889b71a4ca8a866514bd123617c86ad099502e601a80b8890f3e542af4465a28e142221fc1e122360282205c30f0411102610f915887fb020481d43998dae0aaa1bec053124d0de6667875886a74b9418a434f826e06b214dc29b09c90cfe028824e860f052c0d6428594c2047c1428e1e859b1b9c38a92ec855f0fec7f3421987ae523a0b2c96b1541056619f85e0817302e40ac816507310736029840c837700ac2d292648313021c2c5414986a6433a06bc06f00d6463c7f14091a53215b2017c09101ae182427c821900a605241578609037608640af821300a600bc30481bb02ea08640a480d70a0613e4282912b00a60734a5c8a73237a3f3c8298bdd17c22f645ed8be515162dec7e0853106e212a405181890d8906ee0a486090a0614142f181490122035c30484f90432014c0dd82af8a96064489e937d237a1b9c9fa852b01064914156909721fa0d3a0ddc60909f2086402981bb081e491430484f90426052406b81bb078245740298cc112b1073631081490ad906ee10c912b0c12140c06b8149033e3f0c6ed80011d2a3db20d7c2110dc905260a481af0c2d06de64e8126835f1824282850325be1c840a4912b28de48fc0d781b702be336c35b81b9867e40320dbc6090a0a140ca378053036e09fc093816107a2336cae441b78c12141428185a721a506be06b92f1001245720a4c72125be024430485030a0a08640a4861d2a424114249946f24e1052639093452022182428180d705421c849a282132256141427c92df10ca06bc0db81b9029208645408053024e0584171858912b20f0481e41b98c36206c1838c9c836f0a84321946f247e1adc17c92470ce2520c8b58148835f035c304821900a655847e781610b1105260299483122203f2048c6090a0613e489582130122152c2bb8149035e133423286250bb618242818219042613e404885772256152c8a8814920660e6a0d7c609012213e428191510a960864109912b0aee052481980d70a0a014c0fc818f09b6012c0d792bb0ade121c2c89483198a48a20d7c0d703ee084c3048503012215dc27c912b0a96063c26d804b02ee0c6c10c9151029240cc0de81f90a76141465d8dcd01f6520c9a293471dc250640d741498bf210241bc818f20b1024604880d70c12140c27c82190426014c0a4815f0096483c9488597091a0754017c02f0a25024606b860909f20864109809103aa4df442e81f907823f2c0db40918c12058418d82130b021bac374870510ca46f427c850322a2035c282912b0432014c04881b900360ff4027818f032206ec1e081cd1f6e40cc7c8859b059a3a747e5812d06fa230c56581b7018a18d424e8bf8839b18240dc804f09f2084c1fe81bb02c2160437491bd0a06454406b850508121664166812d1b9d06e6304850309f2086420583e50b2e1234304850309f2102c0b0821310ca46f40299101041106de2818bd88293084c2c086e701ae182428184f9043205dc8ae90ad02924cbc96b92d90b2e166477480710a563ffa06bc60902da035c0db905300a606d40dc82190a0604e427c850510ba29ca06bc2190c12140c09b813102da04e427c850500a6391406a80d70a96073c0e69053087e463c04382ae887f006421f82af9b9a29ca06bc0530c1204c409b8e4501ae46f443282ae8c73004400c925c8c6b0844a10414fabd606340a74629a2ce15b2310c7252689183601781bd06ed18260298ceb2b1d1816b1183848bf704dc0ab81ac86fb0df457845f987fa102a1becbc9177e2f045b8837d169117de37490dc8beb00bca3345eb829a084c0d68635202d17a61cd8acb22ce2b5a2efc4130212175e20c81268ba3097c13e41af835e2c322e4c0510899171e22381750b8e50ac22385c71e9609542e4845f08d239922e4cd8f08ba36222e3cfe70b7301f403f844e8b3f21d44c1849b13151676a208778816b510405a418ba882062a2c6d441258d059ea2081668b1751043b34589a882222a2c3d4410ebd0e16a208384819b5104066435fa8820d7a2c2d44117a901c6a2080708b07510464c4573a8823fe22b7d44125dd156ea20892286c351041b0453ba882349a247d441091d14a6a208dbc8a4b51049694521a882540a289d441267d1396a208bca89b7510481b44d5a882593a266d4411a2d0806a208200899751047b34115a882045225cd4412c3512bea208b1e895b51047894119a8820462252d441169d127ea20896e88eb51043654465a8825922227d44127491136a20962e88775104b234433a88251e2028d44100a110a6a2095ae8847510497143fda8823d721fcd44119d90fc6a2087a687db510429043d1a88233421e4d44119990f06a208cb88777510465b4399a88232c21bfd4410c950de6a208cac86ef51046544367a8822c4a1a6d4411f510d0ea208c8a867f5104643433da882320a19cd44118e90c96a2088488607510437642fda882163217cd4410add0826a20820885e71c842a3914685df2364547809512e90b9e5f388d909322f62172d091002210ea15dc04b21a90ae6664917f2ae6314a15bc053276d0a6665782f500060f8a143c2d70269)) (q (ReplayFast.packedGroup 6 0x74613490630006553c15341c5a0c609a417483a3038a074401b8043265202b422380032a9e067c16a9007081a4014153858f0b22187c13983e920ca04041f982a72376128c44d831523bd0fce00096110da50fa61478051085109a68318003200e00dc02180bd04de4a7c05b95d50d7a01f413482a1200a163c1f481271fa2113c10e830b869a4eca134d0071e6a401c02d8037008602dc03e808304de02f494f86bd088e57547e390630006401c2068269200a0a9c13f858f0c3e093c18682bd061627ec03680010a32120ca9d81712a0a4eccaf684c90d923c9c27987fd0f820fca364cf23005a1fea241d3cf28e228542418d371dad120e69b8ed31a6a3b4473e84831d9d1b162d3800910011af630e84e086eb009c1ba411f8242047a16dc2db0de909162578244826f000c09b453b802214ea35dc00908c516162d390cc864307b4190435f83f20d7a0ffc1f90b0901c60ff80708d670bd400046078b46181a34cc3cb15790c4e15e831281c3083407043c782960f1a0b3c03502cd03de07c80f686bf07b41af458583da1612038c1ef00e10c4615e8310877739b418683ba8d2b10bc704468d881e52ea0dbcd57043a0a846709011036d17ee2fd806f256a0dba301c60311322a8c54e8eb91549180e04a8603118223b41938f028c070254475860111dd029e50c89c9148e1a54392868d13a20a84525829f1126029c52786031446450448e91bd223e1aca301ca470c0600bc48e4603814e1a5434689d10542111c14f8893149612744e48099149e18040cf93be814f291c34a947b148e1a549b38a230d1a27441508a4b053e224c24e912b017a2724301891d013628cc11287251482029c515934f1d061a646ec40a7893a184c06380a70db236ea346c68d148e3f648b38a4a8d6f0e7482946b38a8e290234ac6950ad91a662548a3a8d2b291c8b38a188d271aa457a40a5814a131a346c05311251a2e2298d5e8d0f1c64875917d0da119e69a891608ceb023465d425d84ba27620dac3d72455069e0ed81a6816b02b47f18213036a125405a466993de433c3348c2a8cd7150c72f466194aa38b465f465f841e0844437465b8b1e165c12391b28cab00cca08458d8b1a34b2322c0d5003e19147db464f80a63d42325d1631569192610884e88c8f475c322c08b0411069e0d380ee8c4b493c61045f58a0e4852274c70b291654fa1c5cc9b2826124a165c05323c504c6029947c81570e2c10e8131015613a41658019064a06d47f144e987164354098438b8262014c206817c8597004c2fa4139826e014c0be813f06ed04de019803902f904c605581312a8d02ae9119053291e02ac09b85e3071504de10e83e30dd2414ca478136815705fc029948f244604e410e83e30dd2414c84c85670156070601983768157014c7e8903b0bc604fc0cd813b2a5a157c9f38b3d0c22379c0558f6e8273414c84c8139161224e41cb8a5c8273304c1ca897a826f1844078c14d01e213a2098c21d07c61ba409b8625026204e402981c10596063c1bb817e8383523c91185e3043a0f8c37481370c4a04e484c90531f1207040bf813700a601cc9f38049167a18447378efb04aa3dd20b1c05302c5167e2da859e8c6b0ba48044625a00212ac4f7462182964c322fdc06b00de43022fcc097013215aa2edcd9d27a9172e95d82088b7b55c44b442db85b600022cfc413265d166696b909e891b1a24341848c8237046c9c043bb85f20d5c1dd458b80a623ca29fca490a7e28ba191c883117a0c8a2c4c36d281d16061378fc720c915be100824e89ef025413e90470efd0c8e44988d106462312275c4731b9a03ba24fc5fb0281122e1538d3f113d122602990f4890747bc23e959d0f9510ee243856488230ee478b907d017a37121aec5b52b55092e125843b06ba297a11ac42104690d0e2e0805508510bde17c851d20ad09a6021840d05ee418a0eccfd5082216f424541538022006477c918481df054c077898703b212240ec8673122a3b744c5826901de261c32c966d108e1edc1a182692b22120a244c4ef130909a6134834392ca0d0c4c4426984d20762077c971131213c4077448380a621d222ad151021103667db80d909ed0fae979831886b3180495740b18e120d6441f80b10cf2215437192e086b31c2441788530dc10d3e95e8393209245da1a1c72521be25c2077c1d901de25920ecc1d9131903be4c484f919d603bc134c32f122903be134918b00b2014c43a80ef0686260a134c26906873a0c4b8426980a621d44c5831b2b221ecc41489830b3e392c48a41d9a4762622077c211018e07640779039224a1b743a3898d0fb6120ca4041d988f6037c2cf81539312459c4b8413f83da5512088cc211fb630ca06bca8f012a236200ec49108aa02341c2908506b2122200bc01702f6439200bc04902d6007400b8343051e05ac024801d002e0d0c0b481530221005e024816b02d2055c02980170b010076024803100e605ac0b48157043a007409c834f002e035c8d5926900fa0e7c0ec401d82d2055c0248269003a0f1c124401d809200c40b58169043a0074147849e803b00c400e813f02d209a417a821d07c61ba48c090e484d30bb41344111809200c40b4805303c60a3c2c785990b7e09241f5909d06a6163403e81110ade13ac44f456f8272469c2e541118b32) (q (ReplayFast.packedGroup 6 0x3cc35f41f98952444440188090ec61fb40298e9f03f241e45c385671c7907e6454946514b90296276805311ca30145c48981095241e410681871612048c0528095153503ce285833b236e02fc1b89083182a25fc30080f283c7150c28641d7993604220e3d10b292d03de07b850708c503de2838696808b00c43f4401f8b5a16ac72d40178066009402291fd2022164c16a80f700a60aac035821d032e492400f8017038e00040bd813f03ae0d342a581e307fa02341338dcd05a6086a0f1c053055647f42c792f11b3a4eca0e3c21d004a00cc0ab81c6802f40d400b41c7838e359c14c410584e6419207bc025008a034e10e80ab19c204e2022c045082a014c15590fd050647f42c8803302be40449788ddb004a009c0b5806b216e05c47d8800101ee0414227828f01a6078c22381f91dca112c6ee8461096604b4649858083f33d8c7788e671e6e09548cf924b29e5078e479822303433d8caac8ef0820b47f42c985910066014c0af841503f246ac0cc8f850452575413240f7a0223ec40b880450066014c0af802502d642dc0358415055643f48fe85930b221bac14983e3268a113c114932903325a941324045804a00cc013813123fa404403985910032012c022805302d605c47d8844f0556041407b839d07322f447e14105825a0f8c37486eb13de0d7c14e4027804e00cc039804b1e7e01149788f7f026239e4082805302d605d40b880011e0e095480882d503c647f41558ddb0b260a0c9b281a10f99078e3168027026239e49788f7f020a05d4783825502d600040298101005a221c6fc81e3111108a61048cd30451078e04c89ba820b4bc401381311cf200940824027806608bc9788f7f004e000c78381e31cf209540b584a083c7009c09086b31e620bb409a92f11efe014c2068df9009210842c68eb52d463d5466192b68343132425c8f6c820b3dfc8bd86971e0e0954053402780663e840128f07000200cc6ed8027026a0b5c082936521863db4a8087e5082a13f40b88f651e7e08cc2c785910b26488425c8f5521e2078c75a85f11cf1009e6ed8f7f004a3c1c000901105aa0ba49b28f311eda1184250950104aa1d4c73c81a121ca009c0bd928e894345ec34b80a6890701b469581e088c313f425a44458c821a2486644299572014c54b848105610bbe2a2901485b713e467342ad87b20ab2137c2db1c81001e3308006833b40d42818505005e014c82980bf044a46f413780bd033a01648088783006604c497891fd06ee4f9c1d582ab219e164487e92bb1b9a13ac1e78ee11416180c6ef419da0a6014c017826f017a067481a85030a0a13e405f8225290645742f182ef046257442c984b920fa589c6c68a0e85df02f41d5907d1f8637e2137d1bd0a62067481a850309f200bc02984ed20a602fc11293670a8e0bbc01b8c772baa475c2dc915904de103c8039063200a0e742c7879f1aaa15bc621897511b22fe45fe911f17e90bbe8de8547206a140c017805320a60894177901100663f441d2862b06ed0bbe81a84f90852140c82980bf0a0a178c02982ab237a151c9b38531033a00bc27682250e4a42b4a41915d078211cc86382ef2ba217246b4833e85df0a7496a8013045e0e746aa8c4305de3632214d0350a0613e402980bf0556098682982250e4a007600e90fc833b338482940bfa06a414c150822508120e741d48ce1008602fc28184f904c200cc09891fd1fa20e941bb8593212e067497885c71bba0bcc5ec435186a2049a05fd0530542089420482e9073a0eac1d48ce106e202fa1a8d2312d0a3e8205fc4ed0a0613e428280a7017e098609381a3054502fe021862d00660f1c7e883a506ee244c214819d05e602fa079ca9b15222a645478e3d152502fe05f888d0bd228d44fa8351143902fe07984c1088a21fc44a8261017d111650d820d0e0e14344f94429808615ac43e89bf139626dc3ee820d0a861c1c17980f30a1910268088c8d024d0fce1f98409225628bc1f98409225614c42998a3d0322442caca906326f9102620483f30a7e014c298886505611026a62853e87e7111c1f984c1122e151451a43f387e6150451783f30a82283c29890ae87e7470c48c43e9a0ce3a3420441aba2c24d4489440a5814a06aa178c05303da07dc17890ac87630cdc8c641d1876207441dc437ba8de434c5004307826e084c31c819f05aa000c41c85eb04661aec2c9854b060d075e10981971072014c1d481d706f50c1e6ed875300010b6612d90631b8909a6000813505b23cba034c0691df50746862869a804f009c09691fd0b1e00cc2e1810122d6012485281e305420af424f805b00da3712013c10100060744093826d0c5a34246fc8dc51b3e5a8c01385ef297211120e8c003024e170c31682f505d2376c6848259000207446e5905f212a48b20e8cf97094658c20e2c27b104904060218037015a02ec03e931108c2418c00182692a9e401413f858f060e093a05ad54f127502b6803906300060b240e880b5200a164c2c78043081a418c0e2812d0c3e09a405691bb0006553c803803709464ce4080812704da50f415d906105a50aee0a9918c820340142c88037042604041bb82bb0c1a0c560c884a0820300dc206812d015a111c0cf800305aa01ac27e801f231a12d408091df000252ec36940b584d2418c00180370169) (ReplayFast.packedGroup 6 0x9cc085829f1f9e43ac0e283fd18120a0c1298e6704821db439e806087fb251c47989e9208212cc1cb90b9089507160e288f309662d9c22541c59a9234346b081c51a010fe6209810a84a73bc473382531ac50f166db808328550e2e257847286fb084444e434d9de6000218fc613063d07e60fc8bc280c33024030431f8e1a18ea16cc12729d2092216bc665211909de2a98276859f458c0eb801922310b1e2da8043054e176c13f42b5a57649c41e84277858e11d2132c0b30561035e30a9458816748ec0598085172207745b08a2f01660214a2981dd055609dc593834722160214a2981dd043a0c7c15a901122ba15cc75b40b393360aac91d826518be0b3c28381dd2476549413b8fb1291e0dc45178b6105ae035c83180b285af0c7c59342cf9f620d1c808817e84cb48ec1324277821a112a132c25711f22aac106809501ce2fdc1328c3c84af316c12b82768583016456f427784ea2f120a7d10b029d09d6029952e84cb08741a38507291e0774155817f13c6036c086806f2c19095e2408bf88493442c84f4141a216050211ec23d079d08a6317938e8447086ca9482b08437086c1fc86830d0a118a10dc7b90c3e145402d41c7829a071a0f2c05d017d05e65ec8145984205142408bb2828b014c1e58c2122ce0ac2094d445054d0496035806f093d047e88594988237087c27c91d8822f2834444849b142d03e6869908d0e360b048688ca281bf1244153409f851e456419f405d86820174117404d849201341c5405d804a0a8419d800d07ae0d0431681010a4e443c02e809984465a8c6e2405d802a08c42c982cf221e297409a825b05b23cc474b8e511aa500b60208cc6801b00943918341046208bc004905d0022489c252400b8eae00b492c8135005a1d5c092800d0252130c090800b023e508ca72811d1e9a142ca808451085a1f1c08b400b805a1d5c092800b001a04a425f817924b21d1439f8121013e017404c961d01f2037c4188009188503e625f94371ac9037e77a8d6504a6096485e9419084207f47548f211eb209d422f91a4813312fc6b28121200e418c0f294190006096477a405d813e00b43ab81250016003409481790e8a1cfc32984b500e2135c02e811d200e418c00180df0242026206fc1211ade3ce479d905f1e01026608090630a36108c04c405d823a142c02e8d091be653946eb80df1bf1017625a84d7023a142c264802d01f201740a2842729ca046c13d82791e5618d475741458436088c21081451aea39e4030825704a63dfc0048f06828b169413d8d531e2a05148154223ad46530210dc1fd0c6a376c1f787bb0e561f1c10d8d751e7e47dc7bf421b84f210b47504099a2a60ac202ec09900ba35bca72868a81f303e48d2845302373d54a7287e481f3047428582231a1237cca728dd701bf43241e2842c813f00b43ab81250016003409481790e8a1cd404f812101be12d426b8027006600b4978822f05d203e408d827b1e563c34a728f152a6e3c7208dc4b5099216946e58df31bee16ac1ff94e50e564324aad40f98ca615ac08d95ea81bf03e408080170561027e25f8f6925e2009c25f80df1e92086c754809f08ba3d6210dc4bf0f063c8413b821b2c3a088e23491a4843711b439840df8242506401384bf08a2027c75485ed08a212fc01687831e4209dc3038f58813f0484a0c84bf013e0a0c2108e69004a3774965409f805a57ecb0e809f01be009424541e5897e00b409a81e500c235920f2c02d096a132426b80611ae635bc6ac85a329ca16ac6af83ff0e561eeca7984491ac505e6262812881ff1ba4332846481c7038c48d802f1489038e52280e313f206140bc80a71462014c448821b140a1c3c07f8a3f0a6e39244e340ff8436281407189f900a6224451884df149a150c9bd852f10b1038e07f8a3902f2029c32c8a3109de014c448820d01c62774522821b140a0e1c195925e81c729141be8a4d01fe28e40bc80a70cb228c4277821f04362814419838f0636188c71e814b19e60c4451f86f10b7e066c0714179a476291207fca452476291410d8a0509f2087c0a680a701fe0c6c195862320b627740f286810cde52c47e6853b027644e411440ff82f2014c448820d148a086c5028223149a28c42a18265147e0e3c9a987b50ec206c404b8a1701fe28820bcc05311220834522821b140a088c5268a310a86099451f838f0e1613e410f814d0242416c0bc831b00b22adc35089f903360d34061885b138d09961c7870b0d3e4dbc55b81210636416a111c2db148901968858064843740d42818a1683f331741978a2e83cb13e45a040f3975e0e3c4bf40a5a47603cca6280a481e748ec02980f311ca2ec460c89810e1e061c29b8e49153503ce0fc923b00a614d407993e11a520e3c0f2864911b5079633c912081e71a7c079896312fe25dc32c8e991262420a079c05301e644840f28809175e238c3db870b071e50ba0fcc4f90bee4c920f2d12110061fd4aa887ff109a1fb42548e3d2b4a131c1b882a9090a2d1409082bd29ad03ce5d3820f071e13a2052c053206a542c27680a50d3e03cc46d8b81180625dc10690790e0e061c72c8afe81e71a7c25481f903ca061c4bf89550e0e196483c8e9909a224e435f87f101e620ecaab894c83f312a434f911110061ffc3fa884d2aa207e44bf894d0e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x7f4035806f03ae46ac08681c109da106422791d709460ec43818a8515760df444e916f14de494a086c1fd00de084c885802100160694aa7802b008607cc30e83fd229a043420c8417032e3c2a086c4a3054e27bc08641fd8056002c54a41d789fa442c03583dc801702d40d2954f05aa067c88581fd03ae111c25189ef0056477c005800083af07f4013806f008601ac8d58213221602d4aa782d5033e00ac0ff815f082a113c28982a700423ff4145884b1aee075c005cdfd00161f14a7941ff8382009a0fec027083207020ebc043078a4c24a1541c1a2160c1a05ac71b00864bc405a41a5aa9e0124153828f034a057c01981ac834b0124aa782a7034a4392069c02700562a52060c35f264604b2013d2f10202075c06980c1004e1a5a060c0d303ae040497880c1004f05c4021803323fa0ddc2c893231d6637dc13c802681a707040fe80c18182034c01641c183ae040409880c1005607040138783219e04d40ff825505f627aa0ffd2fb1c6d07060b880430382075c991859123f907f697882c883af488c97880c1059200b20ddc28508fd069e59e82aa818304045a1803325e2069c060802b00e6148c085889b09463b9c5a382aa818300ac02180c10311069e021860a82b34bc40ac41a39c3605e20c4c22b00410566015871b011b0084822822a805748ec0c49167011a00840218159247e0e94675816b09f2000484b802b1a7605e20c4d167017e48ec01641598e4202fc94c408da2ce010c675808d0183187432a408d888e010c04685b9005e4d22046c44700421c846e68b8d0312110425694db216a1644341815880f70d340bc402b85e6003c82d868c8043040401080430c5a378c0158f65030211a40dd87bf10463f942458ea680573d946f184690056000c010862d221e0b8c6cc807b1d4d0086150861f00424ce48b29593011a000c060883108420b348a580a11e3903066f181a3011a00947b284690c5a399c1ba8d62811b378ca5281811bc600ac14183ef0f763eb404684211eca4b9c753408d9eca008409381811bc600ac1f787bb1f5a146444d84a305420a0c02192e71de209742398ea7202200cc1459085011a0aec3818323012a50e44a580c0834700847b140c1911e025448c40218b4e4bc401080c100120b940fe81271002068c0eb85b701f2341417695311a8e0b3c3568dcd0486069a0fed2f100120b942d382e90347049c400908d0e365472060c00900424bc41a84021a5e2169c15080090d763f2463d845921c216dc2228021025a030478e82bd1d1601b2010c6bb001207c42ef85a708b216dc870842104660084009818118f63f2497880430c5a378c0fe838d215a068c7459675259e4f2439d85e70d720fbc3df88232b3e3d920f8c0090b4e11642db90e103ba178207ac0970405028e05180f50e0e2ebc05f8c1481eb2ec405f8c1681e300bc38783cb122603c4378869d01ea1aa43558a1317060b744f98b731cbe07c409187ad13ae1e8c7d7963081eb244c1e58a1b14b245848c990ba81e319cc1e580f101ea275c19b80f31df613e48b78a1081eb00bc4898211043e1c3c1958e9b27560f349298a110f5e284c36f84f9102a15fc3618a1a81e300bc4898211043e1c3c33983cb09da0a0433780f106360cdc92889d71e9e1ec41c3812305f21e5416f8717056603d40008add19ee060c06d82fc83e3083caa940ff8622149207ac91313fa29643358a1a81e700b42b640e981b636740ff9158805b0c6c07a80e9005a0a9c28c8baa81d34d2c0a58bf3063603a407981011b325a1c25180f58b4e0dea079c14b008609b44f78311094651bc1398fd1024d03a6a1d89ba805b00b4608802d065e2852016c02f00a600b49a5831b17e610b4079832f1436244c52c91610f6a1d843a780f51416151404b80e1036203a409082c081eb00bc48991610f5e2054007854321764dec34f89f3142633cc9b582bd0a8e03fc0f840f3842200bc60c80f312fe1c2c1e987af102a03d45f182352b4a302a11ac05305e62c1c88640f598321c2c108802f01e60f4c3da876112fe052c2a2809729a2478407a8b8703061ad415e8311046a0daa016d34b06361c5c89580530296515c10f9147238e1524216843317c6127424c8c1517de4114016946f24e2172a219c70f065e282c4898a13299626ea216c889065e238a211d10b0b311036106821112c50ffe5b380e52c4d0ff61fd930887bb20e42f543619b4e11f46d4435d90e6232447281ab11b90cd6029837684cb014c132404da1fa0132169c21308661332155c6110a123bea14fc29f0a32506430f82a10c864ce4ac9817505120a3c20f85c12046183c001817516ce3f2c30f862d09fa0b348a58ff5014211ec21d80011e3a3cc4290961d08ba0394a51429f8a32187c15081750f72190cac984a312660a24147817307a2408c7cb8fb904ce0b3485c42718dd2136426a426783c2063c050425384ce0e12120c4951fed088628380a6819b0f7c1ee836105160cd40664203893246c20f8c57b0afa1ba49de41b3836642ea0e2c8bf012e2df44b140619f924bc4004948f0b0a169c803949f1f4204b4a5a8203271a177400a85b300c20714155822122aa2e7c3738588838b44b414e82d303e2552c2f240618b4e523c2ee85a925e200240bf8fa10042004c1ae94b5293e401c829858504e2) (ReplayFast.packedGroup 6 0x342209fc1e107dd04a60ac809a82230a441dd410793c60b2a07dcdb514da37b2074c49101f501367cb804c81ab0f5c6a94065821a0192060c337019501b60068021062212cc95f403589fa1aea006c03500da00340a684fd025218f4595805d2ce501b630e81b72b260a9c7fe84130d7500368b3803528be18742028021001a01b406a84a32672489c074915d1976100c093881d23b607bc109843b02fa42b4153824f050607d48c0836d0906118479780010a560ae476a8f291e3e3a4406085a1020e12fc41b8e9481d3000c08880d5244e0a9c06d83d11ffa05cc99c861d0c8600340369167006a517c010834904ce376c0748c8506024bb40008101045e08c419980150b26425c14f81452116067c0fe8e951a9503a6074876482230354006806d08490356006806d001200d41b7406d806a009403684172ce64142036c61d004a002c06a806f006a517c01084a32672489c15382831ffa124420a8efb027e08bc088812d028e01b48428dc51e4a041c7474147a4c60b0c8494111854e01641b893c90f060ed467a825f0bf61f2419187030376082c29884f6801b1874202843300de0444270814702de00340d1956b0359068e30e843301aa04448b3908a82df18748b3800b01aa422a088c43322ce517c30e82af02de0444005918682df10cc30e82af00de459c01a8405001a05bc0ae86452ad60d9c0d68cd30ac221740d1443389da1aec21243fb871e02f21b7c5df02f903561fd8fd6806b10cc3908715221600d48ab908a806b10cc39087150e460dbc01a910b0c3a1114b3080d4888b442c2b240d58c3a101421987210e2a2174222872306de00d43748a6501aa3caa222d10b000d03568858929132a04cc86095c702f203547229297097500d688580350276422c003856510ba24a4795436f88661c8c38a86e70c3a101488583b9076a04cc696813b05d6430406a867506dd10ce30e949f0c85014e0298657067910b66e6922110b91046239864717a10f1695d85511c8909061a0819c83c308440f0423da25614e20acc23d078a125c120405380a60562051c05301450d76029835c880f014c24541c580a607121fec0531c6508f6029823c822f014c08b40b380a602ca111c05304450ab602982ac87ef014c32f43ef80a616f21eec0530b010e6602983988173014c05c43d380a610421e7c05307ed05960298164879b014c30640af80a602ba1e4c05310950f1602983ce84ff014c13f437380a60dca1d8c0530c490a560298294874b014c46f438d80a6247a1c3c0531a310df602989b086f7014c6a6437780a639aa191c05306450dd60298a7286d7014c438435f80a641ea1a6c05311450cae02985748623014c380430780a64a7a181c053211d0bfe029904085fb014c45642fb80a627a2173c05308950b960298fd085bf014c5de42dd80a658b216bc05318ed0b3e02995d4859b014cab842c180a6442205dc053017502de02980b681bb014c06e42bd80a622ba15dc05311750ac602988a88503014c458427580a622d2139c053120909b602988c884d7014c472425d80a6222212ac053112d094602988dc8487014c46a424180a6235a11ac05311b508ae02989008437014c481420380a623a20ffc053111d07f602988f883cf014c45541e380a621ba0f0c05310f1075e0298872834f014c467418180a6241a09cc053116504c60f08d5281833cbc12c8d52808b169c2ee403ba1d251c420381c2806700cc117813902ea034c060803300e600ec09c80530c164bc40ba8045026215b40ce8a150b8e069c1658def26be06020d3c0530c1638a20c0cf331c2a398c0c094f30b5e0bfa060c13902e2014c0198377074a4bc40ba804502625144069823321f6164406081e68273404402981d7000602ac158804503ae000c09c821f25e202ac02981e30c16128c01681a683c74bc4001805305920ac20ebc03319c60114029813907b2087c1588027804e2a52022c04502d605a4055805301a60ac2033c2d700cd06de02e92231f6206da0acca2f18ba2f0c0d788f8829301741a440f58296024c0a483c8812f025c4ba40cb8296002c12440438e2a0f2c94c80cb04220f2c0ac802d07aa1ec441f87b50086544406581890e2a4cf460380f50a6215644bd818703ad03d638a933d1fe611bc8ff84788087170c3a780210086078c8e3802f05ce07f4490897f17c603d45f741fd97d212645ed41e398222fdc4908c008197056438a904507960a9c06590fc82b3056491d821b079625ec60381871c764bcc10d897b288e14c40ebce491529056691d86a902b206242a68ff282b31aa438a861d0d264114b1983030b9a05643318251024d02f632c84ef24bd028e5f188d517b62f64277916e8137026c91d8c0e813707fc60a809b014602f458240a383fa25f4607805311c209ac10681d720a60dc41e582571f6241e460b80a303c62e1205ec32d01c5026e6078203182e07f44be81d726ce2a5c5f0809b00a602f46da420383fa25f460a81d704ae1c1c2a18c0f20a60dc402988e1041a09ac2868b85073a2c140918db5048200020ebc1d7068207fe13a8bac83af075c4be81fd805e303a0ebcb0504ae048c29380008383184c7d941a5a85a3bba086c5070219002e0059010821b176455f40b5950a2aec92887b1107e19ec538400b801602d4aa7802b0086)) (q (ReplayFast.packedGroup 6 0xa841a683110e4604049448035065648c4321881b03e6395c5ad83270476101c882402b812200ac0058101010e01cc27581f500960034010810d07920cac38780590406306c063885b03e50246025817f001a00848b3810d0792022e0259167024e0034010808709fa43a41d8841f0baa173ca74949f049252ec91e86410c7e52f41bf9691012617f2039c021010e04046ea404b810e022c7048189017e1c84019804b00e642b410f85870121022e0198126810f022c0068033026e049c09b808b001a00cc04381531f2e01cc54a415382a6042404541538116331c0068152826f022c0068137198e054e0438a94826f022c0068087026e48ec54a4137811600340438a9501160034a37872119d6451c15a851d0371022e043802101162a2c12a84991519022e043808a825304043168e7d1b4a3b64b468192811700848b381f2810f00840b4815324025a3c001813700260064043808b04663e842c784a3025200cc015858d089e4ecc83983b10a2e0a12094c003059200840808127049a0a84094413782a65a3c001920102d24f6422085970b22166c358823323fa31ec22c8011002a04dc126824f09da0a840cc8167033604b4186833c8337170c00182d505d23f5419e865703364b7c26f8e3083370084080831105be0cac1e481af1a8a50ac000928b0e8506662cb8591046600440018459049a0a848fe802102020b24094c519079206246d9841f05d204a20a9c1690202003430e815300060024118822f2b261644009844300ae06d404c4153801a00cc30e816902fe049c02680310332128c99c8cc72b260a9c0a990fd048e0f949978fd5054a066c0e2813118ce0ed42b089951e55071687e9583138642b477f419ba1fa01340188313046208bc2c8801308864a340cd89c3279106660b381a282d33efca6f800d054200cc0b48289024d05a6006861d00060024ac9805707a5059e2db8fa10b4e004c24641639d6609e47bf415b80ae002a0abcc5d145e2f0c0fe81af0cb231320aacf97024d03fe07f841e82a330440a88a14816f021405b4151865e2eaa09dc08701b904ce02b81310662108a039c21f00e504c602b824880a30a54028840b24ad04be1dc8130825307647cb40ff89fa43a2074d1bd0a620d3a068c429151a126c12a40b985aa32ba039c14b007e05da018c0310066520a01ecfd502aa19bc01e83570ca256b42ad86ee807b3f540aa866f05f20a6c2dd835527ed00c65a6803f03ba142410e9001015600c41728073066a12ac8c281510c9a00f201fc04b017252e40258003009648ec068816d024240d404d802f0636087c01f825901d100fe07781f5007e1ec43ca8af917c606140c38b7b17ba15fc5f294af05660ee4a4840e983ea03bc04d8243025e1c4472f40d1809605b4675404b81a2012c8c5802f247603a41f4903519ce51dc9a582a906ea50ac27f8a6681d303440b3804b2476462ca5c819d06e90346025918b043e00bc09d81330c1214140ad816701a215dca4f80e9078a17cc2cb859b095e190c33880ff0252032207fc5970be63c2c21c915101fd03a630481670a0a012c8c580e903ca37340fa810f014503a63048167005e067407480c98192378a074c0e902510346304850501a20bd4a9380f2821f079401640f1a49a119c0bc40d18c12059c099804b231600bc43380ef02f2034420784df17ca150c78040d18c12059c43383e702f1012e10f8031066a05ac86e810f02d2055c018821f0dd60344785804b0c89034638e87250e2e1ba40b180310056087c01781290afa378c0688563033203c40248f8f13de0712078c7250dd200c40cc851b00962d1c078841b25e21072078d23b02f207d4051824317c64d2c19780f084b314c4a3b41f583ea2e82113c4e50b9259148ac420b82ea00aa0fac629176907bea2394490d2107862b68af322ce2bb20edd35d024d01ee433807a82cb17e41bb8164837706ec0eac507160506ee0ea81bf07560a9c30f81ba83ab06fc1d5856c837f4d340df81bb04c506fea4795cf0d4e1a94336856c83770facac941ad842600bc752415988120e6a092c1590249068e01986c4808300340204055a216570201dc0550075067e37c82708173442c05c4167a216059a0c8c05d268d063602e922283170eb438c901282e70e0c286416f8d5a089a0acc1690315023605f839a810b442c18e4057811a015c1d18337005e051c0c4805d0589015e0178147010a015c04681bf042605240ac9158828f015c2a78559011a0dc4298805d063600bc0a341598312036c1714085811a0174042834504460eca046c05702b21c6c0178213221605bc1e692f105ca57ac04681911ae105be0ac834500ae088c298805d063600bc0b7818916062eac609854f0712361c603416f8e36442cab6861d208a124c347906f05a5056600180ac828f2eac6038d87182502b60a380ad028e442c10995eb22be015c2ac910b00ba099c2a7802f02b242e45fb4159896e164c118414780ba44cc0a3910b12b257ac017818900ae2d4488595eb005e062430e805728de564c9364147805e062402b805d2ad6148202bd10b028e0024017816f02b21c54046910b042600240b78159020207540c68715208a015c23b416f875e000c0acd10b00ba084c0ac83b3031e01e40ea4159a216051e08081da827f0b3409f414584b2) (q (ReplayFast.packedGroup 6 0x147c21b801f267200340ba83d102da107c02780dd051e0a2cb2f8c431336055c0fe8aab0fc24aa2013c00b004a040400c84792c2a006c25192bf003e0034212841b276601ac6ca858f00be0084095801b0202002c6f58efb1336317411580fb012a2aaa010c01b09460c6c4f78b4a803f009c0128101003211e4239801b0946002cb0a855f145e00ac21b801f084a508c037806b21ee34b41a98068803f002c0128101003211e4b0a801b09464afc239855f0a3e003451784470c5a0084016816b02e21054192844f2832589c000813b00520a3c00f92fc805b006c00c800d03b500860128021145e002c08084792c2a05d40b683ff03fd00ae0128019020211cc00584790abe10dc21a801b094601b486b40278032006c25185f48037002400d4023a52e41b433393ca803700648b385d90b860094080847308f2008c35d84ed0832527c27e801b0056145c013402b80461aec276801908320094a4f84fd003618fc320810108f2459c2ec85c30016157c29492c12976014a00dc63f0c820094080801908e6459c2ec85cf0baa00840fc801b005600b429483fe805b00642ec916703fe09cc19781a680571ab421a8e12804f52ec0ab4023804a040400c847908e6459c2e785d500161c8c0db82a1031a0874a6f855f0c7e10dc0b7851f0672598c03a83b70bae049c0cb9092803700648b385d923bd002e00d80090015006e012801900160404239800d08f2153c952801b0046109420f805d0426047c0b0864729f6013c13f402382020064005806f00d6338c0a0401b804a0064005810108e6003400d8049042604940ae8647051e037200dc019001a03fc212400b8032002c00d841f0196055200dc00b05b100660f8803300460064015817f0a1205340988a950046006c09382a3054205fc210813d003200ac08080f31b66564c1b88026803700d400d802b007a03040118c2d005a01044108c9b293a3dcc21d4041804600ac00c801b01820aac3378025020246b40fd8062807b00b40118019005600941558fd51cae19bc10390730d2a0472016c019005600b40db8150805b008c065802300360064015803d008200b4150818d078e0bac284817a805b00640164041807a008c00c802b154d00f601a80231cae00ac012803d10425274243403d80560404b0a9174806b00940808478804f13b46098bab182255043d887af12f620fc40a81b317ed008e001801b804a006c0a3805d0032052402083090046009c30f9240804f006c17180228037010401180190056009c00d8723036e0874150824b007a142200dc2a7004600cc01a80270032009430f83b903a209dc00d4035803200d40e781ac804f00ac013817e808300cc09380090046015c02e8e3b0771008e00c81a3031a008c6ed805b008200cc00c802b0c5a0a9c0568283025e2acc797876b1ca9008e6ed805b00824ce40108033106210846468369054202846a98f31004a111c080902b0f8a371404c802280834ce401980190202049c210815900b60a8421f802d1b6604a200dc019029200ccae881268033006410c80d3024e00640698041054205fc341806722c6006c102804100320a848b1948f211a174c2e69453220e03e435683d90401010600c82a101a61c6c26d8126803300649534035804a056c09940198c7e1aec978868f024e17342e983190d5a1a0c751868f07d604049788035004a0104afc9119003253a436340418d061c6c0128101071500d6089861d0e360094822810108e610c4a39837f006a3574842868f09c60b1a01ac1010e36009482292f10ba6173430e803507d60c640e586ad08e6049c2188109009a57e42cf94ac806b1c6c01290450ba63f1422b8431008100ae01287210056187482280350b9a036421894730fa60dfc84284e708aa36741538219017d00d639080250056411491f8b07004246ec8e3810103ca003c67584f90416527c02084b1084e2d9cb1380e506b900ae3908025228e14c4179923b005648fc67584f90962526c10591c70042003c0f291bb0202043c01a80431aca03946f2404380862ea42548ba6808700d4206804318162ffc4bc83fb1819010e05284a906961a8c6028485253500d613681d704d60944280823480571c840f29298804b01cc015804309da00d4043802501221c8c1538021084a12440234043810e04046e6802b00861c6c02540438086459c101802b063601740fa804322ce30cc04584fd042249443d788150f6220fc0808093186a023c0e39343029d023e04780ee8117010c8b3808b1851024e38a80918056012e02e804a811700ac02e81f5063645ba021c08b024200ac02e81f5063600cc02b80ef03d6010c61b83d50f621ebc41f88150122046c0514091986630d4047c38f036605e2021c0350e2a4114015805d03ea0624021870f17c5010e8b3802b00ba07d4021824281170004293802a80974a6401ac0090057040401080871baa012c0068021005602fc18882a10e46021c01a808b06560c9c5ad821d031a03d41a8814b020201bc0358f410c96190c2ea808e811704340254035806a022c0bf403580960034010802b017e021c080800b006a4c64101816506c2306a01ac101010e002c01a8021005602fc025800d05421c8c321861b103607cc9d9841506ee36a46c08da7080e17c46c94035804200ac05f804b001a) (ReplayFast.packedGroup 6 0x5c0bf405781ee2c0a029c0171a89003e01180570196003c23580670046015c0348053085e01ac40481d500ca003c23580530046015c03588050f0a07545819445284a2b044ed80d715c101961a38b2f01661d8c59a8b03291e033c032837115c225141df8143041a061c29b80e106f101ae011805700d210bc59a842700ce2c0c007846b00d606ec27d8b3f165e02cc901852c80d7003c235802300ce015c034842f166a109c1e58b03013a480c011805700d210bc59a8427001e11ac58180670796027459f869f0a1e01ac593409d837e07bc4ea853121f1019e04e87b5015a1eac03340ad813a1eb480e802300a6015c007846b09222b0430a884104725144570823b13b5019e0118067128a003c23580ad03c2015c5818069084e10bc59a81ab0a6e2cfc28881bb00d502760118067128a0784007846b22c244fc59f8371037d019e011805700ce037a035c4a709523e9459740678046014c02b8069085e2cd40f082111606298c0718b3f24061a7c1ac405384ea008e007923b08d5003e00782b10046140c033800f00a60a04011803f0ce650cc81a81e306d60784107806b09de02f44b9831b013a22041f4406b801e0af2033c00f00a60a04011803f0576079c2ff82b10a060af42778f7680a7008c007806703ce014c74182b080cf008c27c800f004600fc15d82bd286640d40f1836b03c2150c1fb94770a8e13a409c402384ea003e007802300d2015c8a2801e8047003c0338b2700ae2c0ca228ac1080213f4a91942513b631140118ae10476440a033c00f166a015c581849b0ce62cbc03583cb042211c459384a900ce298c15390fd09220fd421384cf10c21fe44a287b701c6518459f4067895219643398803100a20243fa87850f6e1344aa884cf00ce07a41fa832921fa08fc2b88ac080d7003c593867308e22cbc32c8b35160601a4386806b01922cfc74c86bf0c02298a064c55901c611ba035c00f164e19cc2388b2f0cb22cd438689450a6e01ac59f80c9109e15a440186312509032600781e121d62b9a035c5370cb21c3435c8e990abe1afc6728228801f1274386803f01de03d40078af9011a2bfc5838659160203940f090352b9a13b449c8afd22423a6440186bf107e0322007c00f00d603e2007c0f9005e03d458380ef007e003c281914f01f62ce459689430cb213bc8b08f770f6220fc07940fb807e19cc07d8b3309de45bc01f832913c103ee29882110c920e3c4a084ef12e6242a07ac0ef007e126c24e8afb16462c2c58c80f50aaa151c49e8b1b162e38f41c780f98902078207ad14f15f503be01f849b093a03bc57d8b23161613c427a81e1286624f407a8b1b0a8e51da07ad1610f5e20541c7869f21762c5a077c49d1d062be45838b0101ca542c0f040e5807e02341e5802f055224e429e864880d748ec235802f0e220f2c24d849d007e2c540358b0b01de24a47419161161e1ec43d7883f102a03940bc40f38c664892072c659214213bc064c6330ced03062829034812f43144f7403fa38e182438b90df2256030404b82db228e00fc2a485390191025e05a80c10e2e025c24e90df0205025e11e80c10e2e44ac6f190df012e040a064c85d1b9a15e4064842d0782166c93840c98786589a060c717019244ac86f803f01820002026c0b5009a0c0c0078178802f005c00d40e380360eb438c818b042a1b349a681190996101400980830281037600195d081a70234300809a81a32de413a408d8036006604d8a1b011a0d1c60c85c5032200645848c13005e26041eb80d11e5d023660980191612286c046923b1831023604d8673065a17140d18f048033286c609802f130209aca939079068202341b88a9b171202540c280d900322fc406980c71832509c3a640d9aa160982069c26b182600bc4c0820d013600645f880c70ea2392a068c3911535033e33292948197124400f40c99f62006a036c06d01910306077817902462be2005c00b01a102fe0058106808b002c022409b8016026a030c00b00c102ce00580b2816b002c12b40ad80160992052c00b022d028e00580e28143002c15640178016005a049c00b085102460058398811f002c6f7408b80161612043c00b281901d6005873880e7002c067406f801610f2036c00b074901ae005838680d3002c1be406780161a62031c00b1dc1017e00582fe80bb002c7c1405b8016162a02bc00b0c9d014e00582fc809f002c17d404d80160b9a025c00b052d012600585b0808f002c9c64043801612f2020c00b059500f600582c0806b002c6324033801626a2016c00b18d100ae005821a8053002c59d402780162e5a012c00b18dd00860058c70803f002c1cd401b801615b200cc00b07190036283817c8017006c0058715036e4a62005c00b00ba006400582a106a2009400c801b00161c8c3218619001a040400f81ed03ee104200fc00b004a0064080847300361c8c321861b0542003410e806b0276113c185400b8036185c0128101003211e4239800b0abe147c21b9615003e006c251800d257e009c283802906360084016844f051e0dca014c019004e141c276800b004a040423c96150036128c95f84730abe147c21b813f001a00a4016816b02be424c227819506e60a3c14589ef0f4202d2014c019004e141c276800b004a040423c96150036128c95f84730abe)))) (q (q (ReplayFast.packedGroup 6 0x10402186730036068c00383d700ba029450a8d9d00d640d202ec01b07ae000c03c8527045e00146cc8d0b002a0a3418280cc8083010c339801b0346026c2e2807307ae3cbc0208f6104f601e46f14041803601cc02e803f000e01046ce849121d6421202ec0d300ba0232039c09b0086171433981a3000e01ec6ce81a1008200fc06980731e0501ee02186730036068c03d806b015501ee00b80430ce6068c01d963b01a501ce00b8d1a8097010c33981a3009501b6003803b04f6363401b8081016d01ae00d828b00d60f441a08089000a006c34380d3011a0e4c798406b803642640254059851a401404080590856001c2c8822d020900e6137803880d336743bd85d080cf01647e740638d6e0012021c0170086006c0608063007e034c0d1803b014d018e021803f011a034c00d80c1014e017600b800880a3064400d404398220144111801b28a602340028393003e0a0c0698007002e418c7e4804b00863cbc6a98e5314fa370a028cc11000e006c00f8051037e0eac1eb801702fe58ec2ca8ce1045e367400a8041033e4de40594051802e285404680d30036001c004804b1f923e848038049010e018411b80130b6a0e74048911900d9002600380430012000c00283932d29012e00b80d3007600be50a825d0136023438480d3005e00a448981df1426008c5838a0a8077001c68d8d4280530dec01440078842017404c804b003603040458421002e0174003804300ca01446e684731c12018c01d841e809701740038473009501460b18df68097012c6428067000e0142033c05d000e019c642804b8842012c02e800700cf019c6cc404b800e012c028c05100cf382402d405180ba001c6f1804319c2069400d801f1b9a0f6c1ec80692cf200141d4837680970a24085835b06420a9c050804b07b601441b1405d80360874802858f003e006c8318037039a001c02e809f037a0b3a02ec46f017614e403f9518800f001c00d801f05220a3c033808308da073401b900507fa01742c8821706860c52034c28f05d20454088406780d2007c00d8017103a01cc03586e907b612246cc808b00ce01ec152918080f7005c0424073803620741eb809880d7006c00b806b0aba5742035c01b291a006c1d583d92896005c003847900d2157c28f851d044d01a600d8069048208c2034c01b00d2090411740698b1e006c39282250532005c0089483049d019e7cb841f017d00e60968004800f007c14880070d76059c045400780d2007c14782910036005c0338007045e08cc001858f0b2200e41ec8ce107b60eac1ce807300d64aec104833f061e0bda039ccd316220fb4104830f067d01ae7e580af00e603c40bc807b00d637c201cc069103a0262003c01f051e006c00b881d0022004c01c800700fa0f8404295d1049e04b42cb8f810b390216a41801a80fb001c01c801b002e520c10e80dd07c5001e01c8015002600440348067003e0a4400d801707ae0f6c0bf848f29060674ae8844d075653840038fcb015e01cc6f8406b828a0fca034c083006e02ea033c0170036019c67083a929065742033c01700aa006c10b801f052201e41eb83df01ba0c24293824503a501761fe801b2a32418a02cd005006e418c2c7839d220e016418382b705ae0b3c127836d00fa1bcc14e801e80b3418c03c9107200a163c01b8017042e063ca25833f0dd6007c18b808480af0d0400240299226028c5068a1b06ca0972011c49d0e1215141cb82ef106a215c89d400d872a3cba002c029000a00340f080230e4a437c04d4029800a00340f090350182140c0d1805d1ec5003e32c84ef271100361e5801a800b006c02c800d1582523c002400d80b2015c59f8a63001a0c6c014800f04ea1854062885f22862c844158ae7128a40748d0818f209a1b9c3ec400588d60164531802900ae2cfc300800d0636003c13a89db000a18dc415821d02961e8c1f186e913de46041478289056608240c1806715ce336c9468945223e2cd2033c381237d0166531802900ae2cfc3008709001a0c6c007837107b6016423580672ac22b9c35089db0c6e20b440a86c080cf016453183d90052015c59f86010e1200340078275128a0344106911f2346039c59a8ac1163a4cc406d89db0412052c0024059802e298c014800f00ae2cfc02c86011ac10166006831b00b207540bf40578796298c006831b0052003c13a880b0e322514068820d00ae0dc44ea818500ce06ec0bf95310d9e0164298911280cf015c1e589d514c60f641b889db04ea003418d880b128a08340688029001e11ac002806701da03ac061805922b20bc46f140678b8a1c340c2874b0e921d3c41f875b106a06a42ab81210dc605ec276867680af003418d9098801b003401489db20c6298c00d8009045e010c009806708d6171479780690c02015cb4c406980123dfa033c00d068e006a02bc687167d0036033801700ae05f427680010052276c5819483001a13f4570846b165e2c9c38685c5124221143fb84bf0cb9019e00b805702fa13b4014800f04ea0784ac889db28862c0c006846a80af09d4014806703c256443d9882900ae11ac3868b03001e276c2e29443201e392c5608b1d288a11c2033c02900ae11ac386910b1606005c007821d280e2cbc32c89db0b8a0194276867f108620a418f900f163a2b0406d858280cb) (q (ReplayFast.packedGroup 5 0x141c6394021801e00cc281801f002e008404a8027000a00a40114027803e005c1c880070052018467d4023800e000c0308d8c804309cc0df8180802b0884007c0330a06005400780a305ba008a007c0150e0e00cc281801f09fa001c00b800f000a008405a802b0682150c04a820d02e600a40138d8d073a0182010c673003e001c3008003007601847d08047008a0f6c1ce82e90026196c3028626801f0e5c196800f0c021714058400f872e02d401a802b0a86048c007809524b606c200ac0330a0613f400a80b5004200ac0518fb1012a08340028391065a048c17087990f2e1d843be81a920aa06c413e8185005a14c412f8851004d005601b85c50066140c00f84fd000213b402080051f62060404a820d0096017c62480150085012e1a08007002e367401783f9073a01b4797404380be0c7c62440418b8a001c1c8832d00860f3c62686592cda0104034883c8087048c1d3867c80830cb41c885c50cb259b441e88430f2620a41708123009a0c7c61e40378ce600cc28184fd000e005c27681ff146e292416e80950cb23ec4517800502460e4401b8f9f108a1d840d881a90a62061426989f6806f3ec418d82bf2906557433440238c02007c0ff80950046447c0738a1f147a451451340338a06007c27e8001000e005c48c89a30a0e26ac4cd803306360cb41938005129e520c88386af219d00ce00080330b8a1c342768921108a20ec42187f70f3620a401b8041135a42641d0802f009e0c7c4c940418c023c1a01bc3d706820cec002894f27a22cc4aa8895b056652444d24015818e1d42008c0d500a5000601b80010022005c1a080548023000401b8217046232bc2c8806703920262000c39f075258e41d48005073e0f5c1ed8037042e007c00e802f002e3f2414c8231045e163c2c885930022004c00a82d100025a6c20f95a30386016a000c287000100de014801e8063007400f402f800e5132014c037000e00bc1ee86f30dd60c1c00e80290922401c00b84a4805f01e400b80070036418c02c944b0dd6189a014c079006e005c04180b6803b006c02e801d0052414c84c80430ce6068c069808f1ec100a602e80410036001c1ed802f1b3a00c41d5944b005100c600d805d003a00bc025809b0082001c6ce8a0d0c26010c33981a3000a01ac7558293006201cc069808d1ec203a40474073800e010c339809704ee40a2025ceef034a034c6f183ab20c500be00d801d00ba010402186730346001c145802f009601ac0478eec80970eac025406b81fa3aaa017c041007e00ba00ec05d0082006c00380a5142a367424890fd206a1c941129053210a007426e825280bb) (ReplayFast.packedGroup 4 0x3c00b80611f42022c023804507b6004c00285b30709003e00d80150d061a24a4780171f42012403a8013070a0012006c065138a024c4978abb0b8a003453883271e09003600d821d002e0034a4186e90531003600b9483001a003a004c009003d009606c801e803b0b543104005803e189c002401185aa26ca007d6310009003617680048007006c1eb8011000601e4006800f037e00c416a910b06763f3c8f5806f04d1003e00680110062006c00182d50039003600d83d7001a06fc008803107be000c16a833b195e01bc007400d80360d1c00d801100320f5c00180310ad601bc006401d86760d1c00e80a88023005c0084023955a024a008c31b00061094003801b0a0627141eb82d5195e008c008846118862aaa008c2690022096c09a401196520042011c01b00060b5419d95d08007000c0024021806226ea00ed10b00cd005610c80f6801f0014134934d21d60fc2004c01d000f006c000c503001e00042838024800300cc281800f0046007c0008017002a00843008009005200ec209949f21fa001c139835f08b5001e00b80090d72000400380b30a863c1c4da96151ef9008e106850704e5008600780330a06007c000802106e2008c1d583a1000a00bc013850704e62e6401e8c47030a031c62e94cd01d9009e283835e8047))) (q (ReplayFast.packedGroup 2 0x141ec83d7000e005c64886fb017205fc2c9948302ee01c40088f052976008a003c01b07ae005c03b8a94800b006c02b801b000a001c0049034800f006c00280630902006c01f8021003229dc1de86a1206a006c0608a99012613e40128a91001607045464005800a00c40038064800b003435d801b001a) (q (ReplayFast.packedGroup 1 0x1e00d800700161204004400b800e067400d400980a2000a003c005000e324400140078036005c00280b9000e08740bb86fb0072164c00e40078036) (ReplayFast.packedGroup 0 0x40018c910009000600d80070012000403240098062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33810 : (runProg 6 (evenMask 217) (s33810,get4 s33810 0) p33810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h48 h58 h76 h82 h84 h86 h88 h104 h106 h118 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R (R Z5261 u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,(R (R Z5775 u36 36) u48 48),Z1796,Z1796⟩,⟨Z2768,(R (R Z7081 u58 58) u122 122),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),(R Z4770 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5364 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2001,(R (R Z6028 u58 58) u122 122),Z2001,Z2001⟩,⟨(R Z3097 u58 58),Z7426,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z406,(R Z4890 u48 48),Z406,Z406⟩,⟨Z1369,(R Z5546 u36 36),Z1369,Z1369⟩,⟨Z2285,(R Z6724 u104 104),Z2285,Z2285⟩,⟨(R u127 Z3261 127),(R (R Z7684 u58 58) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z617 76),(R Z5156 u36 36),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1509,(R Z5666 u36 36),Z1509,Z1509⟩,⟨(R Z2504 u104 104),Z6920,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3534⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨(R u79 Z792 79),(R Z5282 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1868 u98 98),(R (R Z5798 u48 48) u106 106),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u127 Z2846 127),(R (R Z7166 u58 58) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z270,(R Z4806 u106 106),Z270,Z270⟩,⟨(R u88 Z1217 88),(R (R Z5386 u48 48) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z6348 u58 58) u122 122),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u63 Z3128 63),(R (R Z7467 u58 58) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R Z5074 u86 86),Z459,Z459⟩,⟨Z1398,Z5564,Z1398,Z1398⟩,⟨Z2338,Z6782,Z2338,Z2338⟩,⟨(R u127 Z3298 127),(R (R Z7722 u58 58) u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z688,(R Z5177 u106 106),Z688,Z688⟩,⟨Z1530,(R Z5708 u36 36),Z1530,Z1530⟩,⟨(R u49 Z2542 49),Z6960,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z940,(R Z5305 u84 84),Z940,Z940⟩,⟨Z1920,(R Z5822 u106 106),Z1920,Z1920⟩,⟨(R u88 Z2903 88),Z7338,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z299 u86 86),Z4829,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1265,(R Z5427 u48 48),Z1265,Z1265⟩,⟨(R u34 Z2147 34),Z6608,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R Z3199 u58 58),(R (R Z7611 u58 58) u122 122),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z530 15),Z5109,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1432 76),Z5584,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2366,Z6826,Z2366,Z2366⟩,⟨Z3372,(R Z7798 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z708,(R (R Z5202 u84 84) u86 86),Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6989,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3883,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1025,(R Z5334 u86 86),Z1025,Z1025⟩,⟨Z1938,(R Z5851 u106 106),Z1938,Z1938⟩,⟨(R u127 Z3049 127),(R (R Z7376 u58 58) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z357,(R Z4865 u36 36),Z357,Z357⟩,⟨(R (R Z1314 u18 18) u58 58),(R Z5517 u48 48),(R (R Z1314 u18 18) u58 58),(R (R Z1314 u18 18) u58 58)⟩,⟨Z2235,(R (R Z6688 u58 58) u122 122),Z2235,Z2235⟩,⟨(R u63 Z3238 63),(R (R Z7659 u58 58) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z601 76),Z5137,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1491,(R (R Z5634 u48 48) u106 106),Z1491,Z1491⟩,⟨Z2398,(R (R Z6867 u104 104) u118 118),Z2398,Z2398⟩,⟨Z3456,(R (R Z7830 u104 104) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z727 15),(R Z5234 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1652 88),(R Z5758 u36 36),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2697 u84 84),(R (R Z7020 u104 104) u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R Z5267 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,(R Z5780 u36 36),Z1812,Z1812⟩,⟨Z2776,(R Z7121 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4774 u36 36) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R Z5372 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2016,Z6124,Z2016,Z2016⟩,⟨Z3114,(R (R Z7433 u58 58) u122 122),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5057 u84 84) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1376,(R Z5550 u36 36),Z1376,Z1376⟩,⟨(R Z2289 u106 106),(R (R Z6730 u58 58) u122 122),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3266 63),Z7702,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5161 u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,(R Z5671 u36 36),Z1513,Z1513⟩,⟨(R u49 Z2515 49),(R Z6925 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5289 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R Z5803 u48 48),Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z7295,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,(R Z4816 u36 36),Z275,Z275⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5393 u48 48) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2084,(R (R Z6448 u58 58) u122 122),Z2084,Z2084⟩,⟨(R u127 Z3153 127),(R (R Z7478 u58 58) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5081 u86 86) u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1405,(R Z5570 u106 106),Z1405,Z1405⟩,⟨Z2343,Z6789,Z2343,Z2343⟩,⟨Z3317,(R Z7728 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z692,(R Z5187 u48 48),Z692,Z692⟩,⟨Z1538,(R Z5712 u36 36),Z1538,Z1538⟩,⟨Z2594,Z6974,Z2594,Z2594⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5309 u48 48) u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u34 Z1925 34),(R Z5834 u48 48),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u49 Z2932 49),Z7344,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4849 u36 36),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R Z5464 u36 36),Z1274,Z1274⟩,⟨Z2189,(R (R Z6628 u58 58) u122 122),Z2189,Z2189⟩,⟨(R Z3203 u58 58),(R (R Z7629 u58 58) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5114,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1442 u84 84),(R Z5601 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2377,(R Z6832 u104 104),Z2377,Z2377⟩,⟨Z3393,(R (R Z7807 u58 58) u122 122),Z3393,Z3393⟩⟩,⟨⟨Z713,(R (R Z5206 u84 84) u86 86),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2669,(R Z7007 u118 118),Z2669,Z2669⟩,Z3644⟩⟩,⟨⟨⟨Z174,(R Z4621 u106 106),Z174,Z174⟩,⟨Z1064,(R Z5341 u86 86),Z1064,Z1064⟩,⟨(R u34 Z1943 34),(R Z5863 u48 48),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u127 Z3057 127),(R (R Z7387 u58 58) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4872 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u82 Z1319 82),Z5530,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2240,(R (R Z6700 u58 58) u122 122),Z2240,Z2240⟩,⟨(R u127 Z3249 127),(R Z7665 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5144 u48 48),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1495,(R Z5648 u48 48),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6876 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R (R Z7839 u58 58) u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5240 u84 84) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5762 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),Z7028,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R (R Z5271 u36 36) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R (R Z5784 u36 36) u48 48),Z1817,Z1817⟩,⟨Z2806,(R (R Z7151 u58 58) u122 122),Z2806,Z2806⟩⟩,⟨⟨Z247,(R Z4781 u84 84),Z247,Z247⟩,⟨(R u88 Z1162 88),(R (R Z5376 u36 36) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2027 u104 104),(R Z6144 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3118 u122 122),Z7440,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5062 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5555 u48 48),Z1388,Z1388⟩,⟨Z2317,Z6764,Z2317,Z2317⟩,⟨(R u63 Z3273 63),Z7709,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5165 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1517,(R (R Z5689 u48 48) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2526 113),(R (R Z6931 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R Z5295 u84 84) u106 106),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1900,(R Z5811 u48 48),Z1900,Z1900⟩,⟨Z2865,(R Z7300 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z286,Z4820,Z286,Z286⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5404 u48 48) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),(R (R Z6492 u58 58) u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3164 127),(R Z7486 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z5087 u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1415 u12 12),Z5575,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2348,Z6806,Z2348,Z2348⟩,⟨Z3324,(R (R (R Z7732 u58 58) u118 118) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z696,Z5192,Z696,Z696⟩,⟨(R Z1547 u86 86),(R Z5716 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2621 113),Z6979,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z969 u81 81),(R (R Z5317 u36 36) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u34 Z1930 34),(R Z5842 u106 106),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2956 113),Z7350,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4857,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1286 u81 81),(R Z5484 u48 48),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2212,(R (R (R Z6652 u58 58) u104 104) u122 122),Z2212,Z2212⟩,⟨(R (R Z3225 u118 118) u122 122),Z7635,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z5125,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z5609 u36 36),Z1471,Z1471⟩,⟨Z2384,(R Z6837 u118 118),Z2384,Z2384⟩,⟨Z3399,(R Z7815 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z717,(R Z5220 u84 84),Z717,Z717⟩,⟨Z1629,(R Z5749 u48 48),Z1629,Z1629⟩,⟨Z2681,Z7012,Z2681,Z2681⟩,Z3661⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4757,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5348 u48 48) u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5870 u48 48),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z3068,Z7392,Z3068,Z3068⟩⟩,⟨⟨(R Z379 u24 24),(R Z4876 u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1326,(R Z5535 u106 106),Z1326,Z1326⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z6712 u58 58) u118 118) u122 122),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3253 127),(R (R (R Z7672 u58 58) u104 104) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z5148 u36 36),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1500,(R Z5656 u106 106),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6881 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3510,(R (R Z7845 u58 58) u122 122),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z744 79),(R Z5247 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z5767 u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u49 Z2719 49),(R Z7032 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z788 79),(R (R Z5275 u36 36) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1864,(R Z5788 u36 36),Z1864,Z1864⟩,⟨(R u127 Z2834 127),(R (R (R Z7157 u58 58) u104 104) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z263,(R Z4790 u86 86),Z263,Z263⟩,⟨Z1171,(R (R Z5380 u36 36) u86 86),Z1171,Z1171⟩,⟨Z2034,(R (R Z6168 u58 58) u122 122),Z2034,Z2034⟩,⟨Z3122,(R Z7454 u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5069 u48 48) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5560,Z1393,Z1393⟩,⟨Z2327,Z6775,Z2327,Z2327⟩,⟨(R u127 Z3294 127),(R Z7715 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5173 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1525,(R Z5703 u48 48),Z1525,Z1525⟩,⟨(R u113 Z2531 113),(R Z6939 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3854,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z917,(R Z5300 u84 84),Z917,Z917⟩,⟨Z1911,(R Z5817 u106 106),Z1911,Z1911⟩,⟨(R Z2883 u24 24),(R (R Z7331 u58 58) u122 122),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z295,Z4824,Z295,Z295⟩,⟨Z1259,(R (R Z5412 u48 48) u86 86),Z1259,Z1259⟩,⟨Z2135,(R Z6596 u118 118),Z2135,Z2135⟩,⟨Z3177,(R Z7576 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z497 76),(R Z5105 u36 36),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1424,Z5580,Z1424,Z1424⟩,⟨Z2356,Z6821,Z2356,Z2356⟩,⟨Z3352,(R (R Z7793 u58 58) u122 122),Z3352,Z3352⟩⟩,⟨⟨Z704,(R (R Z5197 u84 84) u86 86),Z704,Z704⟩,⟨(R Z1552 u86 86),Z5724,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2632 113),(R Z6985 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z990,(R Z5328 u86 86),Z990,Z990⟩,⟨Z1934,(R Z5846 u106 106),Z1934,Z1934⟩,⟨(R u63 Z3024 63),(R Z7368 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4861 u36 36) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1294,(R Z5492 u106 106),Z1294,Z1294⟩,⟨Z2218,(R (R Z6671 u58 58) u122 122),Z2218,Z2218⟩,⟨(R u63 Z3232 63),(R Z7641 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5131 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1481,(R Z5618 u106 106),Z1481,Z1481⟩,⟨Z2394,(R (R Z6855 u58 58) u122 122),Z2394,Z2394⟩,⟨Z3425,(R (R (R Z7822 u58 58) u104 104) u122 122),Z3425,Z3425⟩⟩,⟨⟨Z721,(R Z5226 u84 84),Z721,Z721⟩,⟨(R u88 Z1646 88),(R (R Z5754 u36 36) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2690,(R Z7016 u104 104),Z2690,Z2690⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4764 u48 48),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,(R Z5354 u86 86),Z1086,Z1086⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5960,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R Z3093 u58 58),(R (R (R Z7397 u58 58) u118 118) u122 122),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4885 u48 48) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,(R Z5542 u36 36),Z1341,Z1341⟩,⟨(R u76 Z2275 76),Z6719,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3257 127),(R Z7680 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z5152 u36 36),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1504,Z5662,Z1504,Z1504⟩,⟨Z2493,Z6890,Z2493,Z2493⟩,⟨Z3524,(R Z7849 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),(R Z5255 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5771 u36 36) u106 106),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2744 113),(R (R (R Z7036 u58 58) u118 118) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R Z5264 u48 48) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1797,(R Z5777 u36 36),Z1797,Z1797⟩,⟨Z2769,(R (R Z7106 u58 58) u122 122),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),(R Z4771 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R (R Z5366 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2002,(R Z6096 u118 118),Z2002,Z2002⟩,⟨Z3105,(R Z7427 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z408 1),(R Z4898 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5547 u36 36) u48 48),Z1370,Z1370⟩,⟨(R u76 Z2286 76),Z6726,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3263 127),(R Z7685 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,Z5157,Z618,Z618⟩,⟨Z1510,(R Z5667 u36 36),Z1510,Z1510⟩,⟨(R Z2505 u104 104),Z6921,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),(R Z5283 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1869 u104 104),(R Z5799 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z7169 u58 58) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z271,(R Z4809 u48 48),Z271,Z271⟩,⟨(R u88 Z1218 88),(R Z5387 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2053 u36 36),Z6428,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3140 63),(R Z7471 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,(R Z5077 u86 86),Z478,Z478⟩,⟨Z1399,Z5565,Z1399,Z1399⟩,⟨Z2339,Z6784,Z2339,Z2339⟩,⟨(R u127 Z3299 127),Z7724,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z689,(R Z5179 u48 48),Z689,Z689⟩,⟨Z1532,(R Z5709 u36 36),Z1532,Z1532⟩,⟨(R u49 (R u34 Z2544 34) 49),(R (R Z6970 u58 58) u122 122),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,(R Z5306 u84 84),Z941,Z941⟩,⟨Z1922,(R Z5824 u48 48),Z1922,Z1922⟩,⟨(R (R Z2906 u104 104) u118 118),Z7340,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z300,(R Z4831 u106 106),Z300,Z300⟩,⟨Z1267,Z5429,Z1267,Z1267⟩,⟨(R u34 Z2151 34),Z6616,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z3200 u58 58),(R (R (R Z7617 u58 58) u104 104) u122 122),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z5110,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1433,Z5586,Z1433,Z1433⟩,⟨Z2367,(R Z6827 u118 118),Z2367,Z2367⟩,⟨Z3375,(R Z7800 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z710,(R (R Z5203 u84 84) u86 86),Z710,Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5734 u48 48) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R Z6990 u118 118),Z2647,Z2647⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3885,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1046,(R (R Z5336 u48 48) u86 86),Z1046,Z1046⟩,⟨Z1940,(R Z5852 u106 106),Z1940,Z1940⟩,⟨(R u127 Z3050 127),(R Z7380 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z360,(R Z4866 u36 36),Z360,Z360⟩,⟨Z1315,Z5519,Z1315,Z1315⟩,⟨Z2236,(R Z6696 u118 118),Z2236,Z2236⟩,⟨(R u63 Z3241 63),(R Z7660 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z5138 u36 36),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1492,(R Z5636 u106 106),Z1492,Z1492⟩,⟨(R Z2399 u106 106),(R (R (R Z6868 u58 58) u104 104) u122 122),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3458,(R (R (R Z7831 u58 58) u104 104) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),(R Z5236 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1655,(R Z5759 u36 36),Z1655,Z1655⟩,⟨(R Z2698 u84 84),(R (R (R Z7021 u58 58) u104 104) u122 122),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,(R (R Z5268 u36 36) u84 84),Z758,Z758⟩,⟨Z1813,(R Z5781 u36 36),Z1813,Z1813⟩,⟨Z2777,(R Z7126 u118 118),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z238 65),(R Z4775 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R (R Z5373 u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2019,Z6128,Z2019,Z2019⟩,⟨Z3115,Z7435,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),(R Z5059 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,Z5551,Z1381,Z1381⟩,⟨Z2295,Z6736,Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R Z7703 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5162,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R Z5673 u106 106),Z1514,Z1514⟩,⟨(R u49 Z2518 49),Z6927,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3826,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5290 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u33 33),Z5804,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2855,Z7296,Z2855,Z2855⟩⟩,⟨⟨Z277,Z4817,Z277,Z277⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5399 u48 48) u86 86) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2105 u33 33),Z6452,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3154 127),(R Z7481 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5084 u48 48) u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,(R Z5571 u106 106),Z1407,Z1407⟩,⟨Z2344,Z6790,Z2344,Z2344⟩,⟨Z3318,(R (R Z7729 u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z693,(R Z5188 u48 48),Z693,Z693⟩,⟨Z1539,(R (R Z5713 u36 36) u48 48),Z1539,Z1539⟩,⟨(R u49 Z2597 49),(R Z6975 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5310 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1926,(R Z5838 u106 106),Z1926,Z1926⟩,⟨(R u113 Z2952 113),Z7345,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4850,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1282 u81 81),(R (R Z5466 u36 36) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2193,(R Z6640 u104 104),Z2193,Z2193⟩,⟨Z3213,(R (R Z7631 u58 58) u122 122),Z3213,Z3213⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5116,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1447,(R Z5604 u48 48),Z1447,Z1447⟩,⟨Z2378,Z6833,Z2378,Z2378⟩,⟨Z3394,(R Z7810 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z714,(R (R Z5207 u84 84) u86 86),Z714,Z714⟩,⟨Z1606,Z5746,Z1606,Z1606⟩,⟨(R Z2670 u36 36),(R (R Z7008 u58 58) u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4665 u106 106),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1065,(R (R Z5342 u36 36) u86 86),Z1065,Z1065⟩,⟨Z1948,(R Z5865 u48 48),Z1948,Z1948⟩,⟨(R u127 Z3061 127),Z7389,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4873,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1320,Z5531,Z1320,Z1320⟩,⟨Z2241,(R (R Z6707 u58 58) u122 122),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R Z7669 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z606 76),Z5145,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1496,(R Z5649 u48 48),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6877 u58 58) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3498,(R (R Z7841 u58 58) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5243 u48 48) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R Z5764 u36 36) u48 48),(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R u49 Z2705 49),(R Z7029 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z5272 u36 36) u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1852,(R (R Z5785 u36 36) u48 48),Z1852,Z1852⟩,⟨(R u63 Z2814 63),(R Z7154 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z258,(R Z4782 u84 84),Z258,Z258⟩,⟨(R u88 Z1165 88),(R (R Z5377 u36 36) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2028 u104 104),(R Z6164 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3119 u122 122),Z7441,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5063 u36 36) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5557,Z1389,Z1389⟩,⟨Z2318,Z6767,Z2318,Z2318⟩,⟨(R u127 Z3291 127),(R Z7710 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5168 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1518,(R Z5692 u106 106),Z1518,Z1518⟩,⟨(R u113 Z2527 113),Z6934,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3830,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R Z5296 u84 84) u106 106),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1901,(R Z5812 u48 48),Z1901,Z1901⟩,⟨Z2871,Z7304,Z2871,Z2871⟩⟩,⟨⟨Z288,Z4821,Z288,Z288⟩,⟨Z1235,(R Z5406 u86 86),Z1235,Z1235⟩,⟨(R Z2131 u106 106),Z6518,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z7487 u58 58) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z488 76),(R Z5092 u36 36),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1417 u12 12),Z5576,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2353,(R (R Z6817 u58 58) u122 122),Z2353,Z2353⟩,⟨Z3326,(R Z7779 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z697,(R (R Z5194 u84 84) u86 86),Z697,Z697⟩,⟨(R Z1548 u86 86),(R Z5718 u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2622 113),(R Z6980 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z978,(R (R Z5323 u48 48) u86 86),Z978,Z978⟩,⟨(R u34 Z1931 34),(R (R Z5843 u48 48) u106 106),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2958 113),(R Z7351 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4858,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1287 u81 81),(R Z5488 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2214,Z6660,Z2214,Z2214⟩,⟨(R Z3227 u118 118),(R Z7636 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z5127,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R (R Z5610 u36 36) u106 106),Z1478,Z1478⟩,⟨Z2388,(R (R Z6838 u58 58) u122 122),Z2388,Z2388⟩,⟨Z3417,(R (R Z7816 u58 58) u122 122),Z3417,Z3417⟩⟩,⟨⟨Z718,(R Z5222 u84 84),Z718,Z718⟩,⟨(R Z1630 u24 24),Z5751,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2684,Z7013,Z2684,Z2684⟩,Z3663⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4758 u36 36),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5350 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5871 u48 48),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z3071,(R (R Z7394 u58 58) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z382 88),(R Z4879 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u82 Z1328 82),(R Z5538 u48 48),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6713,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3254 127),Z7674,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z5149 u36 36),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1501,(R Z5659 u48 48),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6882 u58 58) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3517,(R Z7846 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5248 u36 36) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5768 u36 36) u106 106),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2738 113),(R (R Z7033 u58 58) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5276 u36 36) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5792 u48 48),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u127 Z2837 127),Z7159,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z267,(R (R Z4792 u86 86) u106 106),Z267,Z267⟩,⟨Z1174,(R (R Z5381 u36 36) u86 86),Z1174,Z1174⟩,⟨Z2040,(R Z6288 u118 118),Z2040,Z2040⟩,⟨(R Z3123 u122 122),Z7458,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5070 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5561,Z1394,Z1394⟩,⟨Z2328,(R Z6777 u118 118),Z2328,Z2328⟩,⟨(R u127 Z3295 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5174 u48 48) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1526,(R Z5704 u48 48),Z1526,Z1526⟩,⟨(R u113 Z2534 113),Z6941,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z922,(R Z5301 u84 84),Z922,Z922⟩,⟨Z1912,(R Z5818 u106 106),Z1912,Z1912⟩,⟨(R Z2884 u24 24),Z7332,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z296 u86 86),Z4825,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1260,(R (R Z5413 u48 48) u86 86),Z1260,Z1260⟩,⟨(R u34 Z2138 34),(R (R Z6599 u58 58) u122 122),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3192,(R (R Z7577 u58 58) u122 122),Z3192,Z3192⟩⟩,⟨⟨(R u76 Z499 76),Z5106,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1426 76),(R Z5581 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2357,(R Z6822 u104 104),Z2357,Z2357⟩,⟨Z3355,(R Z7794 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R (R Z5198 u36 36) u84 84) u86 86),Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5725 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),Z6986,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩⟩,⟨⟨⟨Z147,Z3880,Z147,Z147⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5329 u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u34 Z1935 34),(R (R Z5847 u48 48) u106 106),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u63 Z3025 63),(R (R Z7369 u58 58) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4862 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1300,(R Z5493 u106 106),Z1300,Z1300⟩,⟨Z2219,(R (R Z6672 u58 58) u122 122),Z2219,Z2219⟩,⟨(R u63 Z3233 63),(R (R Z7642 u58 58) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5134 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1482,(R Z5621 u48 48),Z1482,Z1482⟩,⟨(R Z2395 u106 106),(R Z6856 u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3452,(R (R (R Z7826 u58 58) u104 104) u122 122),Z3452,Z3452⟩⟩,⟨⟨Z722,(R (R Z5231 u48 48) u84 84),Z722,Z722⟩,⟨(R u88 Z1647 88),(R Z5755 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2694,(R Z7017 u104 104),Z2694,Z2694⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4767,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1096,(R (R Z5359 u48 48) u86 86),Z1096,Z1096⟩,⟨Z1977,(R Z6024 u118 118),Z1977,Z1977⟩,⟨(R Z3094 u58 58),(R (R Z7422 u58 58) u122 122),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4886 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1343,(R Z5543 u36 36),Z1343,Z1343⟩,⟨Z2276,Z6720,Z2276,Z2276⟩,⟨(R u127 Z3258 127),(R (R Z7681 u58 58) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z5153 u36 36) u48 48),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1505,(R Z5663 u36 36),Z1505,Z1505⟩,⟨(R Z2501 u104 104),(R Z6894 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3528,(R (R Z7850 u58 58) u122 122),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z749 79),(R Z5257 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5772 u36 36) u106 106),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z7067 u58 58) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z5265 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1798,(R Z5778 u36 36),Z1798,Z1798⟩,⟨Z2773,(R Z7116 u118 118),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),(R Z4772 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R (R Z5369 u48 48) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2003,(R (R Z6099 u58 58) u122 122),Z2003,Z2003⟩,⟨Z3106,Z7431,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z414 1),(R Z4899 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,(R Z5548 u36 36),Z1371,Z1371⟩,⟨(R u76 Z2287 76),Z6728,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3264,(R (R Z7686 u58 58) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R Z5158 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,(R Z5669 u36 36),Z1511,Z1511⟩,⟨(R u49 Z2510 49),Z6923,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z794 79),(R Z5284 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5800 u106 106),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7171 u58 58) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z272,Z4813,Z272,Z272⟩,⟨(R u88 Z1228 88),(R Z5388 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6444 u118 118),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u127 Z3151 127),(R (R Z7472 u104 104) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5078 u36 36) u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1401,(R Z5567 u106 106),Z1401,Z1401⟩,⟨Z2341,Z6785,Z2341,Z2341⟩,⟨(R u127 Z3300 127),(R Z7725 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z690,(R Z5183 u48 48),Z690,Z690⟩,⟨Z1533,(R (R Z5710 u36 36) u106 106),Z1533,Z1533⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6971,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R (R Z5307 u48 48) u84 84),Z960,Z960⟩,⟨Z1923,(R Z5832 u48 48),Z1923,Z1923⟩,⟨Z2912,(R Z7341 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z4836,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1268,(R Z5454 u36 36),Z1268,Z1268⟩,⟨(R u34 Z2154 34),(R Z6624 u118 118),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3201,(R (R Z7622 u58 58) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R Z536 u12 12),(R Z5111 u48 48),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1436 76),(R Z5598 u36 36),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2368,(R (R Z6828 u58 58) u122 122),Z2368,Z2368⟩,⟨Z3380,(R (R Z7801 u104 104) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z711,(R (R (R Z5204 u48 48) u84 84) u86 86),Z711,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5735 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,(R (R Z6991 u58 58) u122 122),Z2665,Z2665⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4416,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1048,(R Z5338 u86 86),Z1048,Z1048⟩,⟨(R u34 Z1941 34),(R Z5857 u48 48),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u127 Z3051 127),(R (R Z7381 u104 104) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z366,(R Z4867 u36 36),Z366,Z366⟩,⟨(R u82 Z1316 82),Z5521,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2237,(R (R Z6697 u58 58) u122 122),Z2237,Z2237⟩,⟨(R u63 Z3247 63),Z7663,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z603 76),Z5139,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1493,(R Z5637 u106 106),Z1493,Z1493⟩,⟨(R Z2400 u106 106),(R (R Z6873 u58 58) u122 122),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3460,(R (R (R (R Z7832 u58 58) u104 104) u118 118) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5237 u36 36) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5760 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2699 u84 84),(R (R Z7026 u58 58) u122 122),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z5269 u36 36) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,(R Z5782 u36 36),Z1814,Z1814⟩,⟨Z2778,(R (R Z7127 u58 58) u122 122),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4777 u84 84) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R (R Z5374 u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2024 u104 104),Z6136,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3116,(R Z7437 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z434 65),(R Z5060 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5552 u106 106),Z1382,Z1382⟩,⟨Z2300,(R Z6741 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3269 63),(R (R Z7704 u58 58) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5163,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,Z5679,Z1515,Z1515⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6929,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3827,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u82 Z910 82),(R (R Z5293 u84 84) u106 106),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1896 u33 33),(R Z5807 u48 48),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2859,Z7298,Z2859,Z2859⟩⟩,⟨⟨Z282,Z4818,Z282,Z282⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5401 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2107 u33 33),Z6460,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3162 127),(R (R Z7482 u58 58) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z484,(R Z5085 u86 86),Z484,Z484⟩,⟨Z1409,Z5572,Z1409,Z1409⟩,⟨Z2345,(R Z6791 u118 118),Z2345,Z2345⟩,⟨Z3320,(R Z7730 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z694,(R Z5189 u48 48),Z694,Z694⟩,⟨Z1542,(R Z5714 u36 36),Z1542,Z1542⟩,⟨(R u49 Z2598 49),Z6977,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5311 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1927,(R (R Z5839 u48 48) u106 106),Z1927,Z1927⟩,⟨(R u113 Z2953 113),(R Z7346 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4852 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1283 u81 81),(R Z5477 u48 48),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2209,(R (R Z6648 u104 104) u118 118),Z2209,Z2209⟩,⟨Z3219,(R (R (R Z7632 u58 58) u118 118) u122 122),Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5117 u36 36),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1452,Z5606,Z1452,Z1452⟩,⟨Z2382,Z6834,Z2382,Z2382⟩,⟨Z3395,(R (R Z7811 u58 58) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z715,(R (R Z5215 u84 84) u106 106),Z715,Z715⟩,⟨(R Z1627 u24 24),(R Z5747 u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2678,(R Z7009 u104 104),Z2678,Z2678⟩,Z3649⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4751 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5343 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1959,Z5868,Z1959,Z1959⟩,⟨(R u127 Z3062 127),(R Z7390 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4874,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u82 Z1322 82),(R Z5532 u36 36),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2242,(R (R Z6708 u58 58) u122 122),Z2242,Z2242⟩,⟨(R u127 Z3251 127),(R Z7670 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z607 76),Z5146,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1497,(R Z5653 u36 36),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6878,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3505,(R (R (R Z7842 u58 58) u118 118) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),(R Z5244 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R Z5765 u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z7030 u58 58) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1853,(R Z5786 u36 36),Z1853,Z1853⟩,⟨(R u63 Z2815 63),(R Z7155 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,(R Z4783 u84 84),Z261,Z261⟩,⟨Z1167,(R (R (R Z5378 u36 36) u48 48) u86 86),Z1167,Z1167⟩,⟨Z2029,(R (R Z6166 u58 58) u122 122),Z2029,Z2029⟩,⟨(R Z3120 u122 122),(R Z7442 u118 118),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5064 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5558,Z1390,Z1390⟩,⟨Z2319,Z6768,Z2319,Z2319⟩,⟨(R u127 Z3292 127),(R (R Z7711 u58 58) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5170,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z5700,Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z6935,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5297 u84 84) u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1905,(R Z5813 u48 48),Z1905,Z1905⟩,⟨(R Z2881 u24 24),(R Z7305 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z291,(R Z4822 u48 48),Z291,Z291⟩,⟨Z1236,(R (R Z5408 u48 48) u86 86),Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R (R Z6530 u58 58) u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3166 127),(R (R (R Z7488 u58 58) u118 118) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z491,(R Z5095 u106 106),Z491,Z491⟩,⟨Z1421,(R Z5577 u48 48),Z1421,Z1421⟩,⟨Z2354,Z6818,Z2354,Z2354⟩,⟨Z3328,(R (R Z7780 u104 104) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z702,(R (R Z5195 u84 84) u86 86),Z702,Z702⟩,⟨(R Z1550 u86 86),(R Z5721 u48 48),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2623 113),(R (R Z6981 u58 58) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R Z5325 u86 86),Z979,Z979⟩,⟨Z1932,(R Z5844 u106 106),Z1932,Z1932⟩,⟨(R Z2961 u122 122),(R (R Z7352 u58 58) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4859 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,(R Z5489 u106 106),Z1288,Z1288⟩,⟨Z2215,(R Z6668 u118 118),Z2215,Z2215⟩,⟨(R (R Z3228 u118 118) u122 122),Z7639,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5128 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R Z5614 u36 36),Z1479,Z1479⟩,⟨Z2389,Z6853,Z2389,Z2389⟩,⟨Z3418,(R (R (R Z7817 u58 58) u118 118) u122 122),Z3418,Z3418⟩⟩,⟨⟨Z719,(R Z5224 u84 84),Z719,Z719⟩,⟨(R Z1631 u24 24),Z5752,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2685,(R Z7014 u118 118),Z2685,Z2685⟩,Z3665⟩⟩,⟨⟨⟨Z194,Z4759,Z194,Z194⟩,⟨Z1084,(R Z5352 u86 86),Z1084,Z1084⟩,⟨(R (R Z1974 u104 104) u118 118),Z5882,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3091,(R Z7395 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z385 88),(R Z4883 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u82 Z1331 82),Z5540,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2273,Z6715,Z2273,Z2273⟩,⟨(R u127 Z3255 127),(R (R Z7677 u58 58) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z5150 u36 36) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1502,Z5660,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6883 u58 58) u118 118) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3521,(R (R Z7847 u58 58) u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5251 u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5769 u36 36) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z7034 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z5278 u84 84) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5796 u106 106),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z7162 u58 58) u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z268,(R (R Z4795 u48 48) u86 86),Z268,Z268⟩,⟨Z1181,(R Z5382 u86 86),Z1181,Z1181⟩,⟨Z2046,(R (R Z6290 u58 58) u122 122),Z2046,Z2046⟩,⟨Z3124,(R Z7459 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z5071 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R Z5562 u48 48),Z1395,Z1395⟩,⟨Z2329,(R (R Z6778 u58 58) u122 122),Z2329,Z2329⟩,⟨(R u127 Z3296 127),(R (R (R Z7717 u58 58) u104 104) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z669,(R Z5175 u106 106),Z669,Z669⟩,⟨Z1527,Z5706,Z1527,Z1527⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6943,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,(R (R Z5303 u48 48) u84 84),Z926,Z926⟩,⟨Z1918,(R (R Z5819 u48 48) u106 106),Z1918,Z1918⟩,⟨(R Z2885 u24 24),Z7334,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z297 u86 86),Z4827,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1262,(R (R Z5414 u48 48) u86 86),Z1262,Z1262⟩,⟨(R u34 Z2141 34),(R (R Z6600 u58 58) u122 122),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3197,(R (R Z7587 u58 58) u122 122),Z3197,Z3197⟩⟩,⟨⟨Z502,Z5107,Z502,Z502⟩,⟨Z1427,(R Z5582 u48 48),Z1427,Z1427⟩,⟨Z2358,Z6823,Z2358,Z2358⟩,⟨Z3357,(R (R Z7795 u58 58) u122 122),Z3357,Z3357⟩⟩,⟨⟨Z706,(R (R Z5199 u84 84) u86 86),Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5728 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),Z6987,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3881,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5330 u36 36) u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u34 Z1936 34),(R (R Z5848 u48 48) u106 106),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u63 Z3037 63),Z7374,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R Z4863 u36 36),Z349,Z349⟩,⟨(R (R Z1310 u18 18) u58 58),Z5510,(R (R Z1310 u18 18) u58 58),(R (R Z1310 u18 18) u58 58)⟩,⟨Z2223,(R Z6684 u118 118),Z2223,Z2223⟩,⟨(R u63 Z3234 63),Z7657,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z599 76),Z5135,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1483,Z5623,Z1483,Z1483⟩,⟨(R Z2396 u106 106),(R Z6861 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3454,(R (R Z7828 u104 104) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z723,(R Z5232 u84 84),Z723,Z723⟩,⟨(R u88 Z1649 88),(R Z5756 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2695 u84 84),(R Z7018 u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4768 u84 84) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5362 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1978,(R (R Z6026 u58 58) u122 122),Z1978,Z1978⟩,⟨(R Z3095 u58 58),Z7423,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4887 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1364,(R (R Z5544 u36 36) u106 106),Z1364,Z1364⟩,⟨(R u76 Z2277 76),Z6722,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3259 127),Z7682,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z5154 u36 36),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1507,(R Z5664 u36 36),Z1507,Z1507⟩,⟨(R Z2502 u104 104),(R (R Z6900 u58 58) u122 122),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3531,(R (R (R Z7851 u58 58) u118 118) u122 122),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5258 u36 36) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5773 u36 36) u106 106),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2750 u118 118),Z7070,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R Z5266 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1799,(R (R Z5779 u36 36) u48 48),Z1799,Z1799⟩,⟨Z2774,(R (R Z7117 u58 58) u122 122),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),(R Z4773 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z5371 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2015,(R (R Z6100 u58 58) u122 122),Z2015,Z2015⟩,⟨Z3107,(R Z7432 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z415 1),(R Z4900 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1375,(R Z5549 u36 36),Z1375,Z1375⟩,⟨(R u76 Z2288 76),(R Z6729 u118 118),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3265 63),(R (R (R Z7687 u58 58) u118 118) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5159,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,(R Z5670 u36 36),Z1512,Z1512⟩,⟨(R u49 Z2514 49),Z6924,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3817,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5288 u48 48) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5801 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R (R (R Z7172 u58 58) u118 118) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z273,Z4815,Z273,Z273⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5389 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2083,(R (R Z6446 u58 58) u122 122),Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R (R (R Z7473 u58 58) u104 104) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z5079 u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1403,(R (R Z5568 u48 48) u106 106),Z1403,Z1403⟩,⟨Z2342,(R Z6786 u104 104),Z2342,Z2342⟩,⟨Z3316,(R (R Z7726 u58 58) u122 122),Z3316,Z3316⟩⟩,⟨⟨Z691,Z5185,Z691,Z691⟩,⟨Z1536,(R Z5711 u36 36),Z1536,Z1536⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6973,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,(R (R Z5308 u48 48) u84 84),Z961,Z961⟩,⟨Z1924,(R Z5833 u48 48),Z1924,Z1924⟩,⟨(R u49 Z2930 49),(R (R Z7342 u58 58) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4842 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R Z5457 u106 106),Z1273,Z1273⟩,⟨(R Z2159 u58 58),(R (R Z6627 u58 58) u122 122),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3202 u58 58),(R (R Z7626 u58 58) u122 122),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5113,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z5599,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2376,Z6830,Z2376,Z2376⟩,⟨Z3392,(R (R (R Z7802 u58 58) u104 104) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z712,(R (R Z5205 u84 84) u86 86),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5736 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2668 u36 36),Z7006,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3642⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4557 u36 36),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1063,(R Z5339 u86 86),Z1063,Z1063⟩,⟨(R u34 Z1942 34),(R Z5859 u48 48),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u127 Z3056 127),(R (R (R Z7382 u58 58) u104 104) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z371,(R Z4869 u106 106),Z371,Z371⟩,⟨Z1317,(R Z5528 u48 48),Z1317,Z1317⟩,⟨Z2238,(R (R Z6699 u58 58) u122 122),Z2238,Z2238⟩,⟨(R u127 Z3248 127),Z7664,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z5141 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1494,Z5640,Z1494,Z1494⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨Z3465,(R (R Z7836 u58 58) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z732 15),(R Z5238 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5761 u36 36) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z7027,Z2700,Z2700⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3765,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z761 15),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,(R (R Z5783 u36 36) u48 48),Z1815,Z1815⟩,⟨Z2779,(R (R Z7144 u58 58) u122 122),Z2779,Z2779⟩⟩,⟨⟨Z244,(R (R Z4780 u48 48) u84 84),Z244,Z244⟩,⟨(R u88 Z1161 88),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2025 u104 104),Z6140,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3117,Z7439,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z437 65),(R Z5061 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,Z5553,Z1387,Z1387⟩,⟨Z2316,(R (R Z6747 u58 58) u122 122),Z2316,Z2316⟩,⟨(R u63 Z3271 63),Z7708,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5164,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z5688 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2525 113),(R Z6930 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R Z5294 u48 48) u84 84) u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1899,Z5808,Z1899,Z1899⟩,⟨Z2862,Z7299,Z2862,Z2862⟩⟩,⟨⟨Z284,(R Z4819 u106 106),Z284,Z284⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5402 u86 86) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2108 u33 33),(R Z6488 u118 118),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3163 127),(R (R Z7485 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z5086 u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1412,(R Z5573 u48 48),Z1412,Z1412⟩,⟨Z2347,(R (R Z6792 u58 58) u122 122),Z2347,Z2347⟩,⟨Z3321,(R (R Z7731 u58 58) u122 122),Z3321,Z3321⟩⟩,⟨⟨Z695,Z5191,Z695,Z695⟩,⟨Z1545,(R Z5715 u36 36),Z1545,Z1545⟩,⟨(R u49 Z2610 49),Z6978,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5312 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u34 Z1929 34),(R Z5841 u106 106),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2955 113),Z7348,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4855 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1285 u81 81),(R Z5481 u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2210,(R (R (R Z6651 u58 58) u104 104) u122 122),Z2210,Z2210⟩,⟨(R (R Z3224 u118 118) u122 122),Z7634,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5123 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R Z5608 u36 36),Z1470,Z1470⟩,⟨Z2383,Z6836,Z2383,Z2383⟩,⟨Z3397,(R Z7813 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z716,(R (R Z5218 u48 48) u84 84),Z716,Z716⟩,⟨(R Z1628 u24 24),(R Z5748 u48 48),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2679,Z7011,Z2679,Z2679⟩,Z3651⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4754,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5346 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5869 u48 48),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z3063 127),(R (R Z7391 u58 58) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4875,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u82 Z1325 82),Z5533,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2245,(R (R (R Z6711 u58 58) u118 118) u122 122),Z2245,Z2245⟩,⟨(R u127 Z3252 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z608 76),Z5147,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1499,Z5654,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6880 u58 58) u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3506,Z7843,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z743 79),(R Z5245 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R Z5766 u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u49 Z2707 49),Z7031,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R (R Z5274 u36 36) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1854,(R Z5787 u36 36),Z1854,Z1854⟩,⟨(R u63 Z2826 63),(R (R Z7156 u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,(R (R Z4789 u36 36) u86 86),Z262,Z262⟩,⟨Z1168,(R (R Z5379 u36 36) u86 86),Z1168,Z1168⟩,⟨Z2033,(R (R Z6167 u58 58) u122 122),Z2033,Z2033⟩,⟨(R Z3121 u122 122),(R (R Z7443 u58 58) u122 122),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5066 u84 84) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R Z5559 u106 106),Z1392,Z1392⟩,⟨Z2326,Z6774,Z2326,Z2326⟩,⟨(R u127 Z3293 127),(R Z7714 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5172 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R Z5702 u48 48),Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6937,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3832,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5299 u48 48) u84 84),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1906,Z5816,Z1906,Z1906⟩,⟨(R Z2882 u24 24),(R (R Z7306 u58 58) u122 122),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),Z4823,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1256,(R Z5410 u86 86),Z1256,Z1256⟩,⟨(R Z2134 u106 106),(R (R Z6532 u58 58) u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3175,(R Z7571 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z496 76),Z5104,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1423 76),Z5579,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2355,Z6820,Z2355,Z2355⟩,⟨Z3351,(R (R (R Z7781 u58 58) u104 104) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z703,(R (R Z5196 u84 84) u86 86),Z703,Z703⟩,⟨(R Z1551 u86 86),Z5723,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2624 113),Z6983,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩⟩,⟨⟨⟨Z139,Z3878,Z139,Z139⟩,⟨Z980,(R Z5327 u86 86),Z980,Z980⟩,⟨Z1933,(R Z5845 u106 106),Z1933,Z1933⟩,⟨Z3018,(R Z7363 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),(R Z4860 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1291,(R (R Z5490 u48 48) u106 106),Z1291,Z1291⟩,⟨Z2217,(R (R Z6670 u58 58) u122 122),Z2217,Z2217⟩,⟨(R (R Z3229 u118 118) u122 122),Z7640,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z5129,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1480,(R Z5615 u36 36),Z1480,Z1480⟩,⟨Z2390,(R Z6854 u118 118),Z2390,Z2390⟩,⟨Z3420,(R (R Z7821 u104 104) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z720,(R (R Z5225 u36 36) u84 84),Z720,Z720⟩,⟨(R u88 Z1643 88),(R Z5753 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2687,(R (R Z7015 u58 58) u122 122),Z2687,Z2687⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4761 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1085,(R (R Z5353 u36 36) u86 86),Z1085,Z1085⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z5951 u58 58) u122 122),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R Z3092 u58 58),(R (R Z7396 u58 58) u122 122),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z390,(R Z4884 u106 106),Z390,Z390⟩,⟨(R Z1337 u122 122),Z5541,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2274,Z6716,Z2274,Z2274⟩,⟨(R u127 Z3256 127),Z7679,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z5151 u36 36),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨Z2492,Z6889,Z2492,Z2492⟩,⟨Z3522,(R (R (R Z7848 u58 58) u118 118) u122 122),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5254 u48 48) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R (R (R Z5770 u36 36) u48 48) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R (R Z7035 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3810,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z5281 u48 48) u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5797 u106 106),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z2841 127),Z7163,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z269,(R Z4798 u86 86),Z269,Z269⟩,⟨(R u88 Z1216 88),(R (R Z5383 u86 86) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z6292 u58 58) u122 122),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u63 Z3127 63),Z7465,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R Z5072 u84 84),Z455,Z455⟩,⟨Z1396,Z5563,Z1396,Z1396⟩,⟨Z2330,Z6781,Z2330,Z2330⟩,⟨(R u127 Z3297 127),Z7719,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z671,(R Z5176 u106 106),Z671,Z671⟩,⟨Z1529,Z5707,Z1529,Z1529⟩,⟨Z2541,(R (R Z6945 u58 58) u122 122),Z2541,Z2541⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z939,(R Z5304 u84 84),Z939,Z939⟩,⟨Z1919,(R Z5821 u106 106),Z1919,Z1919⟩,⟨(R u88 Z2892 88),(R Z7336 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4828 u36 36),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1264,(R Z5416 u86 86),Z1264,Z1264⟩,⟨(R u34 Z2145 34),(R Z6604 u104 104),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3198 u58 58),(R (R Z7604 u58 58) u122 122),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5108 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u76 Z1430 76),(R Z5583 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2365,Z6824,Z2365,Z2365⟩,⟨Z3359,(R (R (R Z7796 u58 58) u118 118) u122 122),Z3359,Z3359⟩⟩,⟨⟨Z707,(R (R (R Z5201 u84 84) u86 86) u106 106),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5732 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6988,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,(R (R Z5333 u86 86) u106 106),Z1023,Z1023⟩,⟨(R u34 Z1937 34),(R (R Z5849 u48 48) u106 106),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u127 Z3045 127),(R Z7375 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,(R (R Z4864 u36 36) u48 48),Z353,Z353⟩,⟨(R Z1311 u58 58),(R Z5511 u36 36),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2224,(R (R Z6687 u58 58) u122 122),Z2224,Z2224⟩,⟨(R u63 Z3237 63),(R Z7658 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z600 76),Z5136,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1490,(R Z5633 u106 106),Z1490,Z1490⟩,⟨(R Z2397 u106 106),(R (R Z6862 u58 58) u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3455,(R (R (R Z7829 u58 58) u104 104) u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z726 15),(R Z5233 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1650 88),(R (R Z5757 u36 36) u48 48),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2696 u84 84),(R Z7019 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4769 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1100 u24 24),(R (R Z5363 u36 36) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1983,(R (R Z6027 u58 58) u122 122),Z1983,Z1983⟩,⟨Z3096,Z7425,Z3096,Z3096⟩⟩,⟨⟨(R Z401 u104 104),(R Z4888 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R Z5545 u36 36),Z1366,Z1366⟩,⟨(R u76 Z2278 76),Z6723,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3260 127),(R Z7683 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z5155 u36 36),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1508,(R (R Z5665 u36 36) u106 106),Z1508,Z1508⟩,⟨Z2503,Z6917,Z2503,Z2503⟩,⟨Z3533,(R (R (R Z7852 u58 58) u118 118) u122 122),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z751 79),(R Z5259 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5774 u36 36),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2767,Z7071,Z2767,Z2767⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33810 ok33810)
