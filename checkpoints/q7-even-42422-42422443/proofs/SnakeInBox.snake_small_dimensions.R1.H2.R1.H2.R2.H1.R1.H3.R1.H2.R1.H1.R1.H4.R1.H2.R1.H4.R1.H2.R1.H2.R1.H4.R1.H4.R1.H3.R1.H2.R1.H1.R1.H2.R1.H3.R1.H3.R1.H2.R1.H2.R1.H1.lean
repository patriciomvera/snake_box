import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s36206 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8657969217) (lf 115461069619256) (lf 155653)) (node (lf 56628540203047) (lf 95662612439086) (lf 7674755369545411149892) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 7895963154052764991516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564843680) (lf 778276) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 10537246859) (lf 3506473) (lf 76973062094860) (lf 10537246859)) (node (lf 61026184060967) (lf 1080977171206242382) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532717199) (lf 8043600163634562908200) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080992019110461608) (lf 1044940126843371540) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182981046450943836164) (lf 3277149) (lf 97859890708516) (lf 10182981046450943836164)) (node (lf 93694038668630720082395158) (lf 7600842263873569800208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 954858784151928878) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 936856481008582724) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386137229) (lf 981874338628845584) (lf 111057922768944) (lf 103914386137229)) (node (lf 139100906021021) (lf 963862685005709336) (lf 139100906021021) (lf 139100906021021)) (node (lf 138003407855819) (lf 8855392024062220468288) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 127553281785876) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 3293443) (lf 115461874925636) (lf 1335443)) (node (lf 8486322021408760414342) (lf 927848737836482614) (lf 7748542346939895201862) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 8855256896282189807644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892515) (lf 13556768842) (lf 1892515) (lf 1892515))) (node (node (lf 11745239183) (lf 3424567) (lf 7674755338759085572108) (lf 11745239183)) (node (lf 62125695688745) (lf 1135024766928781398) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 8265006128515753967656) (lf 62127843434513) (lf 62127843434513)) (node (lf 13429788193594314408012) (lf 891806191083634730) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14429642899) (lf 3178861) (lf 990893079265738788) (lf 14429642899)) (node (lf 35737953558569) (lf 864770298393133072) (lf 35737953558569) (lf 35737953558569)) (node (lf 117112149942421) (lf 9298167915131978907694) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549875) (lf 1004417079669555274) (lf 16980549875) (lf 16980549875))) (node (node (lf 86441664369572614215221262) (lf 5100560408) (lf 7453367409167124955186) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 954863182198259736) (lf 1581247) (lf 1581247)) (node (lf 68725718605901) (lf 981901273039798348) (lf 68725718605901) (lf 68725718605901)) (node (lf 68726792364093) (lf 16375513124) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9666409167489918418951) (lf 3490065) (lf 134153975529546) (lf 9666409167489918418951)) (node (lf 128105521160359) (lf 1080966176089964602) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710789) (lf 981870486714155036) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852564549) (lf 16376389748) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090458612408332) (lf 3178821) (lf 1044916484390027284) (lf 10035389090458612408332)) (node (lf 11289920813158002606098) (lf 927820693310210064) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123159329751184) (lf 8855392010868080934952) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911023) (lf 120952655151152) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550643867) (lf 3187075) (lf 828753594659766310) (lf 12550643867)) (node (lf 33539064487979) (lf 8043708236831480463376) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116066455) (lf 8265096208204882935862) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 120959097733212) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830105) (lf 878301993364799516) (lf 8560280139982768406578) (lf 2214830105)) (node (lf 1153027620231119008) (lf 1080969471201902616) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103322218715) (lf 8043744299713359953998) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 114360618450986) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13624254603) (lf 3522845) (lf 666609713080860684) (lf 13624254603)) (node (lf 12550758539) (lf 116553870311459) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 8855446047466539712540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 105013292957716) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3490127) (lf 8117396136133673811988) (lf 12013707411)) (node (lf 12685090965) (lf 6420223621556246741008) (lf 12685090965) (lf 12685090965)) (node (lf 120410819158163) (lf 8855256906177794457646) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731804368) (lf 882810542673657912) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85835946946058649289785356) (lf 878287698908119056) (lf 936846584397054000) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 756690501989793816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1549291054145634328) (lf 8855392020763685584954) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443580601) (lf 114358605185036) (lf 16443580601) (lf 16443580601))) (node (node (lf 1008911880453062800) (lf 864783498371137576) (lf 8117504242315940200504) (lf 1008911880453062800)) (node (lf 116561454579844) (lf 1135023662652096536) (lf 116561454579844) (lf 116561454579844)) (node (lf 794719) (lf 8855446079352376918102) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 101167015591986) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 134152767569976) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 963877534318641198) (lf 9002920942854914785348) (lf 88859811120685952419553314)) (node (lf 663623) (lf 9297915703657241051164) (lf 663623) (lf 663623)) (node (lf 876647) (lf 12819251250) (lf 876647) (lf 876647))) (node (node (lf 10537246853) (lf 3309867) (lf 7231952416195958210572) (lf 10537246853)) (node (lf 91277957943850287122169870) (lf 963886881576763476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 7084387486198430908456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7181262891) (lf 12818186276) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312389) (lf 3408225) (lf 114354578391076) (lf 10537312389)) (node (lf 135802102669491) (lf 8264925050528321617936) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820693) (lf 1080959575597350958) (lf 6241820693) (lf 6241820693)) (node (lf 16846315731) (lf 990899676537126980) (lf 16846315731) (lf 16846315731))) (node (node (lf 6936696433977169445004) (lf 1080953530431176720) (lf 114356457701424) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 1134999473395925016) (lf 12953559197) (lf 12953559197)) (node (lf 8191345281055680184474) (lf 9298122889031309770816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 11408850980) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 134153572876356) (lf 1409392645)) (node (lf 31338833174565) (lf 1008913531129298998) (lf 8117504252211544850506) (lf 31338833174565)) (node (lf 129206509461643) (lf 8264979100320919928860) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990851) (lf 14093639762) (lf 1990851) (lf 1990851))) (node (node (lf 11745222791) (lf 3391803) (lf 9002920912068589207564) (lf 11745222791)) (node (lf 35737416572945) (lf 1080987066810892384) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192781) (lf 954855485617045544) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 105014769844266) (lf 7584211047) (lf 7584211047))) (node (node (lf 963870385950048390) (lf 3285391) (lf 1044942872669356068) (lf 963870385950048390)) (node (lf 1405154423445192728) (lf 8265006115321614434320) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 134705007206549) (lf 7822257256844736544822) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662549) (lf 111063493083210) (lf 16443662549) (lf 16443662549))) (node (node (lf 1564833) (lf 113262784528408) (lf 7748524321546269409330) (lf 1564833)) (node (lf 1581121) (lf 1135007169977434136) (lf 1581121) (lf 1581121)) (node (lf 68725987057749) (lf 981902372551442508) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 107763280150566) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355901063) (lf 3293461) (lf 13959528528) (lf 13355901063)) (node (lf 127555698237606) (lf 107215269232704) (lf 127555698237606) (lf 127555698237606)) (node (lf 59928551710733) (lf 7896134290838605381660) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241477) (lf 860285394758287372) (lf 15638241477) (lf 15638241477))) (node (node (lf 936836693155233932) (lf 3342661) (lf 882786895388868628) (lf 936836693155233932)) (node (lf 16308953267) (lf 1008885487810838544) (lf 16308953267) (lf 16308953267)) (node (lf 131956429430928) (lf 8855401018067335692328) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856946225) (lf 882810542271004722) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12550627467) (lf 3416479) (lf 828753598149492774) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 8043735258429244735504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553853078) (lf 8855446061760190873654) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023639) (lf 1099005865245966440) (lf 2023639) (lf 2023639))) (node (node (lf 2214797329) (lf 927831143905607708) (lf 7305793459875714990136) (lf 2214797329)) (node (lf 614467) (lf 117653516156952) (lf 614467) (lf 614467)) (node (lf 139103053766813) (lf 8855446074954330406990) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 11945787440) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13624500363) (lf 3473695) (lf 8559955859918876213260) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 117660831105100) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 7084333443002902364200) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781927) (lf 860290892853379092) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013756563) (lf 3277139) (lf 882786898073387028) (lf 12013756563)) (node (lf 103366442500244) (lf 756683907336044560) (lf 103366442500244) (lf 103366442500244)) (node (lf 8043744303020015894674) (lf 7822257252446690033710) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731804368) (lf 1044940129259290680) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127663780156267462668) (lf 819744752043212816) (lf 990893079265738800) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 85767007469592) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398212635) (lf 9298239979323086733370) (lf 51133398212635) (lf 51133398212635)) (node (lf 140753999134904) (lf 134149814779916) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 352291) (lf 927848736896958504) (lf 9002956965054864048184) (lf 352291)) (node (lf 5839118407) (lf 1008926169741606936) (lf 5839118407) (lf 5839118407)) (node (lf 1843423) (lf 9298167939321234718810) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 111062620389426) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1597573) (lf 2105537) (lf 114361826410556) (lf 1597573)) (node (lf 127005338443943) (lf 1080959579020197934) (lf 9002947964452679057476) (lf 127005338443943)) (node (lf 860229) (lf 783712102170083356) (lf 860229) (lf 860229)) (node (lf 1892581) (lf 12617244732) (lf 1892581) (lf 1892581))) (node (node (lf 1140973575) (lf 3506479) (lf 828739304498331660) (lf 1140973575)) (node (lf 131403384971431) (lf 1080980469741125716) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 8264979106917989695528) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250155) (lf 120952655151140) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 3514795) (lf 882803388063301668) (lf 1237015)) (node (lf 135801968418983) (lf 819734302119346192) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045637) (lf 7896161322331974303790) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 107759388057668) (lf 2007157) (lf 2007157))) (node (node (lf 8117414155484147122316) (lf 107212852920344) (lf 120953527566384) (lf 8117414155484147122316)) (node (lf 2072765) (lf 95662612267032) (lf 2072765) (lf 2072765)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 12616957988) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 127556637229126) (lf 4630683653)) (node (lf 57728185999399) (lf 107214866579514) (lf 990902975944425546) (lf 57728185999399)) (node (lf 1053955576127045770) (lf 7896071240443822080028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1876069) (lf 15570821224) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3350935) (lf 990868891083964428) (lf 1187857)) (node (lf 11215908654132681310224) (lf 1135039060579942512) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510223377) (lf 1080956277062467624) (lf 6510223377) (lf 6510223377)) (node (lf 7449731119) (lf 107764957872176) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 3506545) (lf 111057922768932) (lf 1269787)) (node (lf 106115288719529) (lf 954842291477512208) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098999269653364884) (lf 8265006136212335362102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 945870277333106768) (lf 16443547861) (lf 16443547861))) (node (node (lf 1564827) (lf 119859854393368) (lf 7748542335944778924082) (lf 1564827)) (node (lf 96718788228421268288241712) (lf 1080966172666970136) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68725987057693) (lf 1008926169741606988) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 120957419880486) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2885787659) (lf 3424537) (lf 14093746258) (lf 2885787659)) (node (lf 32438747488267) (lf 963877535526600768) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625501773) (lf 8855392004271011168284) (lf 59929625501773) (lf 59929625501773)) (node (lf 7047274567) (lf 909832137485139980) (lf 7047274567) (lf 7047274567))) (node (node (lf 114359947894924) (lf 3342667) (lf 7231925398996240449556) (lf 114359947894924)) (node (lf 133602945163411) (lf 6420169578360718196752) (lf 133602945163411) (lf 133602945163411)) (node (lf 102157552558725185994768402) (lf 9298140890235679752232) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 909832140035276850) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1286173) (lf 3359103) (lf 1098971775351783466) (lf 1286173)) (node (lf 138001394393243) (lf 8043744265628499492880) (lf 138001394393243) (lf 138001394393243)) (node (lf 5839167513) (lf 7896071256936496496698) (lf 5839167513) (lf 5839167513)) (node (lf 16577781975) (lf 91268860657676) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830161) (lf 981891931620196380) (lf 8117450199120411656248) (lf 6509830161)) (node (lf 1663171) (lf 138546787221528) (lf 1663171) (lf 1663171)) (node (lf 139103053717661) (lf 8855419056655101018196) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 13288128560) (lf 974959) (lf 974959)))) (node (node (node (lf 42333143932939) (lf 3195173) (lf 909804095509135372) (lf 42333143932939)) (node (lf 1392780) (lf 131952334995532) (lf 1392780) (lf 1392780)) (node (lf 100949364644900102929432590) (lf 8855220874082240544808) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584161895) (lf 891794096455729172) (lf 7584161895) (lf 7584161895))) (node (node (lf 1220629) (lf 3359067) (lf 8560226080294565445652) (lf 1220629)) (node (lf 134153036513428) (lf 8043537100045640073232) (lf 134153036513428) (lf 134153036513428)) (node (lf 1744981) (lf 864786791067549742) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 891816086688284732) (lf 7852679219) (lf 7852679219))) (node (node (lf 103914386186381) (lf 864780748316999696) (lf 936856480001851440) (lf 103914386186381)) (node (lf 1423205656064114716) (lf 1080949679992307736) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 104576584825608357357961242) (lf 981890277923455040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 101165002326036) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 819750800632234030) (lf 8117450201319434911804) (lf 1466531)) (node (lf 127008023109831) (lf 1135039055815114776) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843297) (lf 105014769737770) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 127555295051826) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 134153036005436) (lf 1597575)) (node (lf 127005875364007) (lf 878304194132918326) (lf 990899677409542212) (lf 127005875364007)) (node (lf 50033081294923) (lf 9297942725255005323292) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876131) (lf 13289119814) (lf 1876131) (lf 1876131))) (node (node (lf 3154239495) (lf 3227955) (lf 8117450174931155845132) (lf 3154239495)) (node (lf 1071961176664227982) (lf 1008923975214694486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965263) (lf 7600923341861002149928) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930661) (lf 860285396771553322) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5838675991) (lf 3260771) (lf 1044932977064558628) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 837748700628860944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330785989) (lf 9298113871936450363438) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407238955417684) (lf 945864779774967878) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 778273) (lf 107214597963800) (lf 7231952437086679138354) (lf 778273)) (node (lf 532543) (lf 1080959575597105176) (lf 532543) (lf 532543)) (node (lf 53332555816989) (lf 981897974504865868) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492541) (lf 13959299108) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221666949) (lf 3375377) (lf 115462277578826) (lf 13221666949)) (node (lf 57728186064937) (lf 963877535123947578) (lf 1098992666073202768) (lf 57728186064937)) (node (lf 51132727140427) (lf 9298023790048298139676) (lf 51132727140427) (lf 51132727140427)) (node (lf 7047258149) (lf 884831) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389081661512728588) (lf 3473729) (lf 882786895388770324) (lf 10035389081661512728588)) (node (lf 1466419) (lf 819734300642705424) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 8855364989270316662824) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194287) (lf 114355585286192) (lf 16175194287) (lf 16175194287))) (node (node (lf 6107389979) (lf 3309941) (lf 1098992666072973348) (lf 6107389979)) (node (lf 1581241) (lf 1080943082922934288) (lf 1581241) (lf 1581241)) (node (lf 5839151175) (lf 981884780365316150) (lf 5839151175) (lf 5839151175)) (node (lf 16980549845) (lf 990907373118521426) (lf 16980549845) (lf 16980549845))) (node (node (lf 1564815) (lf 138551552344088) (lf 8117504239017405317170) (lf 1564815)) (node (lf 869299194305118368) (lf 954868679756480536) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68725718491165) (lf 1135030259721961548) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 11408900138) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 80396297311661228071944203) (lf 3375389) (lf 134155183489116) (lf 80396297311661228071944203)) (node (lf 10994736881380117200906) (lf 1080969474624847936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132458639373) (lf 8855401011470265925660) (lf 51132458639373) (lf 51132458639373)) (node (lf 6912794663) (lf 122604942622732) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422773267) (lf 3490125) (lf 7748434233061047418900) (lf 3422773267)) (node (lf 16443187379) (lf 702640711807500304) (lf 16443187379) (lf 16443187379)) (node (lf 120410953392339) (lf 6863008546213539004462) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 1044940128856637490) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 33537319477269) (lf 95668450910254) (lf 7674674290458467172394) (lf 33537319477269)) (node (lf 7010609527555859234970) (lf 8265123208911926280208) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794709) (lf 1008908577555447866) (lf 794709) (lf 794709)) (node (lf 16577896633) (lf 103363488743436) (lf 16577896633) (lf 16577896633))) (node (node (lf 15100813469) (lf 1135014318951071772) (lf 8560181064089500958776) (lf 15100813469)) (node (lf 5167947781) (lf 1080977167783411736) (lf 5167947781) (lf 5167947781)) (node (lf 1135030266232520860) (lf 9298239993616737894484) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 14764703792) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9887797105876965343236) (lf 3326245) (lf 909804095509233676) (lf 9887797105876965343236)) (node (lf 1433647) (lf 963883583041880142) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 819747496258879528) (lf 131405666967751) (lf 131405666967751)) (node (lf 15638257833) (lf 945860935041040404) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190542357) (lf 3490139) (lf 1044916484659019796) (lf 46731190542357)) (node (lf 31339772796951) (lf 6715398548333900709904) (lf 31339772796951) (lf 31339772796951)) (node (lf 5704933397) (lf 8265006131814288850990) (lf 5704933397) (lf 5704933397)) (node (lf 8255332403) (lf 1098983325056270396) (lf 8255332403) (lf 8255332403))) (node (node (lf 121506840682645) (lf 927848735286345744) (lf 1098986069003108400) (lf 121506840682645)) (node (lf 12685107357) (lf 864783491727163416) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 8265069192104676802624) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 111060607123476) (lf 8389615675) (lf 8389615675))) (node (node (lf 1315106069256880132) (lf 864786790463569966) (lf 8117504244514963456060) (lf 1315106069256880132)) (node (lf 1035945575865442498) (lf 7084306414808068325404) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1153045214564942032) (lf 9396019212) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658067569) (lf 107764488110136) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 90119) (lf 8657838145) (lf 120958627840056) (lf 90119)) (node (lf 56628003266567) (lf 927837191689322542) (lf 7748542345840383574084) (lf 56628003266567)) (node (lf 5436399685) (lf 8043537106642709839900) (lf 5436399685) (lf 5436399685)) (node (lf 843877) (lf 12819152934) (lf 843877) (lf 843877))) (node (node (lf 86321394720901) (lf 3162411) (lf 7231925394598193938444) (lf 86321394720901)) (node (lf 25841409253391) (lf 1080977173353726030) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 8264961092519480180776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 105013293449236) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046451145187332) (lf 3342685) (lf 101158828245028) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 7822203192758487072784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 963865983540887598) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 945863686705791044) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 981891930814890000) (lf 1098989367538040880) (lf 121506572181645)) (node (lf 1581245) (lf 981877083783626776) (lf 1581245) (lf 1581245)) (node (lf 120410684874907) (lf 9298113881832055013440) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 9932996628) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3318163) (lf 120959433146436) (lf 1597587)) (node (lf 8486322024707295297670) (lf 954870335600754742) (lf 909835983628353606) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 9297978754052024352796) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990891) (lf 13959422032) (lf 1990891) (lf 1990891))) (node (node (lf 13892722831) (lf 3277113) (lf 7748542315054057996300) (lf 13892722831)) (node (lf 35737416622097) (lf 1008926174237950042) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223437) (lf 8855301938875533361192) (lf 6510223437) (lf 6510223437)) (node (lf 13429788191944845590604) (lf 909832139498405930) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12282159239) (lf 3244397) (lf 936852081955274788) (lf 12282159239)) (node (lf 35737953558553) (lf 7600923328666862616592) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319253) (lf 9298239972726016966702) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662549) (lf 945866978798223434) (lf 16443662549) (lf 16443662549))) (node (node (lf 1319067) (lf 10939367448) (lf 7748515314347014651954) (lf 1319067)) (node (lf 1564859) (lf 963870381587218456) (lf 1564859) (lf 1564859)) (node (lf 51133398229021) (lf 1008922871206674508) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 11140464678) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 115462680232016) (lf 11208351879)) (node (lf 12349415590) (lf 1080971125435793466) (lf 12349415590) (lf 12349415590)) (node (lf 42336231399437) (lf 1008892084881031196) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852564517) (lf 860268902083624972) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059469) (lf 3227973) (lf 81371108507668) (lf 114908697059469)) (node (lf 11289920815357025861650) (lf 954842291477086224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131955422773392) (lf 9298113868637915480104) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040714415) (lf 127556167467056) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698127515) (lf 3219847) (lf 936839987327270950) (lf 14698127515)) (node (lf 32439015923739) (lf 8265069165716397735952) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553951430) (lf 8855392018564662329398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986667575) (lf 120953527591004) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214830097) (lf 878307490923020316) (lf 9003056040948131495986) (lf 2214830097)) (node (lf 1597507) (lf 1135012667535654936) (lf 1597507) (lf 1597507)) (node (lf 123709890977949) (lf 8265105228598277226574) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204125884) (lf 115460130095146) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13624270987) (lf 3359007) (lf 666609713886167052) (lf 13624270987)) (node (lf 15772115115) (lf 116559171977292) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939109294114897932) (lf 9298167905236374257692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911047) (lf 81370236190740) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3539279) (lf 7453367392674450538516) (lf 14161191059)) (node (lf 16443220153) (lf 6715371526736136437776) (lf 16443220153) (lf 16443220153)) (node (lf 133605361377491) (lf 9297978763947629002798) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541480) (lf 882806688410271800) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 85837127537679366701088780) (lf 756694357259911184) (lf 846777889042399280) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 783712100156669976) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 9298113878533520130106) (lf 1794139) (lf 1794139)) (node (lf 17248886969) (lf 120955675049996) (lf 17248886969) (lf 17248886969))) (node (node (lf 1335331) (lf 878307491728326696) (lf 936849884811231288) (lf 1335331)) (node (lf 125357547602052) (lf 1008923970718318616) (lf 125357547602052) (lf 125357547602052)) (node (lf 778331) (lf 9298167937122211463254) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 103366038880306) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138821) (lf 17249050817) (lf 107764756545596) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 981880387217866798) (lf 8117504248913009967172) (lf 88859811084653856798556166)) (node (lf 860231) (lf 6715398554930970476572) (lf 860231) (lf 860231)) (node (lf 942183) (lf 12819300408) (lf 942183) (lf 942183))) (node (node (lf 702640716170477700) (lf 3326251) (lf 7453313345080875483148) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 981901280086278228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092016033906830) (lf 837761894768394280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 107758515421220) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295474325) (lf 3440993) (lf 120952453464100) (lf 14295474325)) (node (lf 101717107859607) (lf 8855220860888101011472) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852433477) (lf 1135002771931103278) (lf 7852433477) (lf 7852433477)) (node (lf 16846315699) (lf 1044942878508122180) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117288054694580748428) (lf 1080971122617221136) (lf 1098992666072973360) (lf 8117288054694580748428)) (node (lf 16980123837) (lf 819750793317302296) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956933029675162) (lf 8855419045659984740416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 393252) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483134469) (lf 3408135) (lf 111063962566726) (lf 2483134469)) (node (lf 57727112241189) (lf 1080963977066709046) (lf 936859780415881290) (lf 57727112241189)) (node (lf 129207314768011) (lf 8855274910680699322396) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990819) (lf 14765514844) (lf 1990819) (lf 1990819))) (node (node (lf 13892706439) (lf 3506491) (lf 8117504218126684389388) (lf 13892706439)) (node (lf 62126769446953) (lf 1080987068958376032) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395921) (lf 963862685006004264) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211023) (lf 1098983323848310826) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 3408241) (lf 107759387836452) (lf 1677910037)) (node (lf 12953526455) (lf 8855301925681393827856) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 8855274924974350483510) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 111057922941002) (lf 16980549861) (lf 16980549861))) (node (node (lf 1826977) (lf 116561319460888) (lf 8117459203021131530290) (lf 1826977)) (node (lf 35738222010417) (lf 864793387331960856) (lf 35738222010417) (lf 35738222010417)) (node (lf 53332555767837) (lf 1008923970718318668) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 108862791794726) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13356032135) (lf 3326229) (lf 134154378182736) (lf 13356032135)) (node (lf 127555698237606) (lf 927848738507571264) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132727140421) (lf 8265069172313467502620) (lf 51132727140421) (lf 51132727140421)) (node (lf 16443547845) (lf 860288693293219852) (lf 16443547845) (lf 16443547845))) (node (node (lf 114358941237388) (lf 3424585) (lf 936830091722620948) (lf 114358941237388)) (node (lf 12550824083) (lf 1080943082922508304) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 9298122875837170237480) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 882803389875388466) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14698111115) (lf 3473789) (lf 7674692302657953431590) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 8265096187314162008080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798001593970114710) (lf 9298239977124063477814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023607) (lf 134153237332076) (lf 2023607) (lf 2023607))) (node (node (lf 4362346521) (lf 927848736091652124) (lf 7453367412465659838520) (lf 4362346521)) (node (lf 680003) (lf 119852807847960) (lf 680003) (lf 680003)) (node (lf 139103322218709) (lf 8265105231896812109908) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 12348489776) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7453250302387237781643) (lf 3490079) (lf 666609717912698892) (lf 7453250302387237781643)) (node (lf 12684976269) (lf 119857706909772) (lf 12684976269) (lf 12684976269)) (node (lf 100949364644900102929465414) (lf 783718699239850024) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15503777959) (lf 882810540257738772) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161240211) (lf 3293523) (lf 9002893894868871446548) (lf 14161240211)) (node (lf 134153036562610) (lf 7600815242275805528080) (lf 134153036562610) (lf 134153036562610)) (node (lf 8929188018558074372242) (lf 8264979110216524578862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663492304) (lf 105015709368376) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 85837127663781805736230924) (lf 878301992559493136) (lf 882808885621522480) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 954848888546885656) (lf 68723839311901) (lf 68723839311901)) (node (lf 67626072694859) (lf 927847081589702720) (lf 67626072694859) (lf 67626072694859)) (node (lf 135256306679992) (lf 9932406804) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 417827) (lf 1008898686447255592) (lf 990893080339775544) (lf 417827)) (node (lf 6912925767) (lf 1135026961187029016) (lf 6912925767) (lf 6912925767)) (node (lf 1827035) (lf 9298240000213807661152) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 114361155321906) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138823) (lf 17248952545) (lf 120958896275516) (lf 1138823)) (node (lf 100616656707719) (lf 1080959575597277230) (lf 8117513256112264724548) (lf 100616656707719)) (node (lf 860241) (lf 7822203199355556839452) (lf 860241) (lf 860241)) (node (lf 1925349) (lf 13154902084) (lf 1925349) (lf 1925349))) (node (node (lf 3154255887) (lf 3244337) (lf 7453367388276404027404) (lf 3154255887)) (node (lf 855780147877691534) (lf 1080980471888609364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434573) (lf 8855274917277769089064) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 127556167467044) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677910035) (lf 3539297) (lf 891810587452260388) (lf 1677910035)) (node (lf 135801968320663) (lf 7822239221555506102288) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 8043735274921919152174) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329415253) (lf 122608700719172) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8117414157133615890572) (lf 92369915805720) (lf 1098999263142838320) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 954858784151683096) (lf 16980091037) (lf 16980091037)) (node (lf 53332555817045) (lf 9298239982621621616704) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019293) (lf 13153894436) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4630814725) (lf 3260685) (lf 13288439878) (lf 4630814725)) (node (lf 31339370061861) (lf 927843788759089210) (lf 1098989367538319434) (lf 31339370061861)) (node (lf 1053962173196812426) (lf 8043645193033766928412) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315726437) (lf 15570108511) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854093) (lf 3375425) (lf 1098955282677858316) (lf 26939175854093)) (node (lf 11216124835161333678120) (lf 702640708586242064) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7583965201) (lf 1134999473396219944) (lf 7583965201) (lf 7583965201)) (node (lf 16175194347) (lf 107758515421232) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946378259) (lf 3539313) (lf 945870276460675108) (lf 1946378259)) (node (lf 12953526455) (lf 963849490866470928) (lf 12953526455) (lf 12953526455)) (node (lf 1098995421161226388) (lf 8855301946572114755638) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007269) (lf 990906273606893648) (lf 2007269) (lf 2007269))) (node (node (lf 1826971) (lf 123156241842200) (lf 8117477217419641045042) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 1135009369000722456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556749) (lf 1080983764853276748) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719069) (lf 127554489745446) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 5033271307) (lf 3473689) (lf 134154512400466) (lf 5033271307)) (node (lf 10994520702000933650442) (lf 981891934036115520) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132727140365) (lf 9298113862040845713436) (lf 51132727140365) (lf 51132727140365)) (node (lf 7047274535) (lf 1004413776973873164) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3375437) (lf 7305712375291212873748) (lf 1204243)) (node (lf 8929061901273685835922) (lf 6715317483540607893520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438002440724053245970) (lf 8855446054063609479208) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184944) (lf 936853737799548978) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 15944730714125) (lf 3383707) (lf 6936804527508742930474) (lf 15944730714125)) (node (lf 102816351084699) (lf 8265105194513416765456) (lf 102816351084699) (lf 102816351084699)) (node (lf 794711) (lf 8265006138411358617658) (lf 794711) (lf 794711)) (node (lf 16577781943) (lf 9395634188) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092321) (lf 1008895937198424092) (lf 8560172056890246201400) (lf 6510092321)) (node (lf 1728707) (lf 954876376337989656) (lf 1728707) (lf 1728707)) (node (lf 1135030266232520916) (lf 9298140914424935563348) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974943) (lf 13556596784) (lf 974943) (lf 974943)))) (node (node (node (lf 15944059559941) (lf 3227941) (lf 936825693676011532) (lf 15944059559941)) (node (lf 12617859212) (lf 131954482479180) (lf 12617859212) (lf 12617859212)) (node (lf 114912858300615) (lf 9297942731852075089960) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161833) (lf 909832138022010900) (lf 7584161833) (lf 7584161833))) (node (node (lf 15944596496403) (lf 3391835) (lf 936830093601931284) (lf 15944596496403)) (node (lf 134153036562580) (lf 8264898028930557345808) (lf 134153036562580) (lf 134153036562580)) (node (lf 6241820755) (lf 7822284274044454305838) (lf 6241820755) (lf 6241820755)) (node (lf 7986896979) (lf 990896933999181884) (lf 7986896979) (lf 7986896979))) (node (node (lf 121506572230797) (lf 878307490117713936) (lf 945863679390810160) (lf 121506572230797)) (node (lf 12953559227) (lf 1134992876326060056) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357895706) (lf 1008911876090331200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 103364025614356) (lf 8389615731) (lf 8389615731))) (node (node (lf 1315073083908046852) (lf 837765199141748782) (lf 882808888305942588) (lf 1315073083908046852)) (node (lf 118211393151111) (lf 6420223628153316507676) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194929471084095471648) (lf 107764958093380) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 11946262578) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 108864805060676) (lf 1204363)) (node (lf 6715398561535624495238) (lf 878307492667850806) (lf 9003002007648207601732) (lf 6715398561535624495238)) (node (lf 58829040082955) (lf 7084369465202851627036) (lf 58829040082955) (lf 58829040082955)) (node (lf 1925351) (lf 13288333382) (lf 1925351) (lf 1925351))) (node (node (lf 5301985295) (lf 3277107) (lf 882782500026875916) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 1008923977362178134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465169) (lf 7822284270745919422504) (lf 5436465169) (lf 5436465169)) (node (lf 68727060930637) (lf 860288695306485802) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5838659591) (lf 3309923) (lf 846777889042399268) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 7896044212248988041232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 8265105211006091182126) (lf 134705007206611) (lf 134705007206611)) (node (lf 1675403390463279188) (lf 990900776048754758) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 221199) (lf 107214866432024) (lf 7305739413381651562546) (lf 221199)) (node (lf 516155) (lf 1135002771930857496) (lf 516155) (lf 516155)) (node (lf 51133398294605) (lf 1008919572671742028) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366109) (lf 14764703780) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 107762072780933) (lf 3408145) (lf 120959835799626) (lf 107762072780933)) (node (lf 10920940892388331929636) (lf 981891933633462330) (lf 990907373990936658) (lf 10920940892388331929636)) (node (lf 59928820162635) (lf 927827290380402716) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852630117) (lf 16375513151) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750796) (lf 3506497) (lf 909808493555646484) (lf 10035389090457605750796)) (node (lf 32439284424723) (lf 837748699420622864) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178595473) (lf 7896161319033439420456) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943823) (lf 115461539381296) (lf 16040943823) (lf 16040943823))) (node (node (lf 85232590957988797898440714) (lf 3342709) (lf 1098993765584617508) (lf 85232590957988797898440714)) (node (lf 1515689) (lf 1134986279256686608) (lf 1515689) (lf 1515689)) (node (lf 5839151127) (lf 1008906378532192310) (lf 5839151127) (lf 5839151127)) (node (lf 16443547861) (lf 1044950569250971730) (lf 16443547861) (lf 16443547861))) (node (node (lf 1826959) (lf 756694358065217564) (lf 9002947954557074407474) (lf 1826959)) (node (lf 1153027620231151800) (lf 963875879145439256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 105181121531399715726983244) (lf 1135039055815114828) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609606975676) (lf 101166478721066) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9597722763) (lf 3391773) (lf 15570141288) (lf 9597722763)) (node (lf 12550791339) (lf 1080971125838446656) (lf 12550791339) (lf 12550791339)) (node (lf 59928551661581) (lf 9298122869240100470812) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 1098983321835044876) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570453523) (lf 3359055) (lf 7231952420594004721684) (lf 5570453523)) (node (lf 12685041813) (lf 7895909104260166680592) (lf 12685041813) (lf 12685041813)) (node (lf 133605092925651) (lf 7084369475098456277038) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279994892218925104) (lf 105015306715186) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 33537050976269) (lf 13086851107) (lf 7674692304856976687146) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 8855419019271705673744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510256153) (lf 1080966172667117626) (lf 6510256153) (lf 6510256153)) (node (lf 16577798329) (lf 107761535320076) (lf 16577798329) (lf 16577798329))) (node (node (lf 12953329809) (lf 783718705078321192) (lf 8117477220718175928376) (lf 12953329809)) (node (lf 97926681115943859833552900) (lf 1135020364117164056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135028616763703452) (lf 8265123247394833252438) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 15570108464) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9887797112474035109892) (lf 3162407) (lf 936825693676109836) (lf 9887797112474035109892)) (node (lf 26941189349415) (lf 981897979403911246) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858267791) (lf 7600878305864728363048) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175145189) (lf 945837291984273428) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182728842672787832836) (lf 3539291) (lf 9003056024455457079316) (lf 10182728842672787832836)) (node (lf 65424767508531) (lf 6862972500923845558288) (lf 65424767508531) (lf 65424767508531)) (node (lf 51132995625029) (lf 8855301942174068244526) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 891820484734795844) (lf 7718199347) (lf 7718199347))) (node (node (lf 103914654638221) (lf 954852740864573456) (lf 990900775847247920) (lf 103914654638221)) (node (lf 16980091067) (lf 92364077334552) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 8855365002464456196160) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 114359142055956) (lf 8255135803) (lf 8255135803))) (node (node (lf 1368103) (lf 878307492130979886) (lf 990895279363031100) (lf 1368103)) (node (lf 963883583311200390) (lf 756690504405811228) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1013431976714698912) (lf 12819005460) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067553) (lf 108863999754296) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 155659) (lf 2105597) (lf 127555697705016) (lf 155659)) (node (lf 56628540137479) (lf 954858789453594670) (lf 8117477227315245695044) (lf 56628540137479)) (node (lf 581701) (lf 8264898035527627112476) (lf 581701) (lf 581701)) (node (lf 876645) (lf 1564720) (lf 876645) (lf 876645))) (node (node (lf 9731940485) (lf 3244331) (lf 7305712370893166362636) (lf 9731940485)) (node (lf 61026049810471) (lf 1135020366734786638) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 8855256902879259574312) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315742795) (lf 1098983322371915796) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537312403) (lf 3318163) (lf 103358119936036) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 7895990169053459496976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820741) (lf 981880382318805038) (lf 6241820741) (lf 6241820741)) (node (lf 16577880275) (lf 945863680263340100) (lf 16577880275) (lf 16577880275))) (node (node (lf 121508719730837) (lf 1008895936393117712) (lf 945870276460675120) (lf 121508719730837)) (node (lf 12953559197) (lf 1008898681950502936) (lf 12953559197) (lf 12953559197)) (node (lf 138003407855771) (lf 8265105220901695832128) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 134150351650836) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 127556503011396) (lf 7158066364012550996100)) (node (lf 1384489) (lf 963877534855512118) (lf 8117504250012521594950) (lf 1384489)) (node (lf 129207314800843) (lf 837755297698627612) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925315) (lf 14966980688) (lf 1925315) (lf 1925315))) (node (node (lf 11745222795) (lf 3309881) (lf 8117477196528920117260) (lf 11745222795)) (node (lf 62126769446959) (lf 1008926176385433690) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583965261) (lf 9298023796645367906344) (lf 7583965261) (lf 7583965261)) (node (lf 13429788193594314358860) (lf 990896932791222314) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14429642887) (lf 3260781) (lf 909834881834975268) (lf 14429642887)) (node (lf 31339772715033) (lf 7822284257551779889168) (lf 31339772715033) (lf 31339772715033)) (node (lf 134705007206597) (lf 7084387493895012302902) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007283) (lf 990902981514461258) (lf 2007283) (lf 2007283))) (node (node (lf 1319063) (lf 5100822552) (lf 9002893911361545863218) (lf 1319063)) (node (lf 1564855) (lf 1008906378532012056) (lf 1564855) (lf 1564855)) (node (lf 68725718605853) (lf 1080980466318344268) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 101166210285606) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 120960238452816) (lf 13355835527)) (node (lf 127555698237606) (lf 1135014320964337722) (lf 127555698237606) (lf 127555698237606)) (node (lf 59929625469003) (lf 1080949679992700956) (lf 59929625469003) (lf 59929625469003)) (node (lf 6778560549) (lf 860280996711710732) (lf 6778560549) (lf 6778560549))) (node (node (lf 114909770817677) (lf 3260741) (lf 1098959680723779604) (lf 114909770817677)) (node (lf 12550856883) (lf 963849490866044944) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069898670224) (lf 8043744278822639026216) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 12818677808) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12550627475) (lf 3375485) (lf 7231952430489609371686) (lf 12550627475)) (node (lf 67623924949035) (lf 8855364976076177129488) (lf 67623924949035) (lf 67623924949035)) (node (lf 999917328870719638) (lf 9298113876334496874550) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023667) (lf 1098999268176199772) (lf 2023667) (lf 2023667))) (node (node (lf 4362346525) (lf 89620667269148) (lf 8560136028093227171896) (lf 4362346525)) (node (lf 565315) (lf 113254932774936) (lf 565315) (lf 565315)) (node (lf 139103053766869) (lf 8265123242996786741326) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 127554758180906) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11476885643) (lf 3408159) (lf 7231790286609372577804) (lf 11476885643)) (node (lf 15771984011) (lf 116561319460940) (lf 15771984011) (lf 15771984011)) (node (lf 1695823) (lf 9298239962830412316700) (lf 1695823) (lf 1695823)) (node (lf 16040911015) (lf 860285395295158292) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3162451) (lf 7748515297854340235284) (lf 12013723795)) (node (lf 16443187349) (lf 6862945479326081286160) (lf 16443187349) (lf 16443187349)) (node (lf 120410953375891) (lf 7084387489496965791790) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507124957392) (lf 945860937456959544) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 85837127663781805736280084) (lf 783715955024183312) (lf 882806686598234160) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 837755296490422296) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398278219) (lf 8855446063959214129210) (lf 51133398278219) (lf 51133398278219)) (node (lf 140753999134952) (lf 127552744914956) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 303139) (lf 92364077334563) (lf 9002947957855609290808) (lf 303139)) (node (lf 1026937276495052932) (lf 1080981565829988376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 778327) (lf 9298239994716249522262) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 107764085456946) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204357) (lf 2105585) (lf 108864268189756) (lf 1204357)) (node (lf 100617059377319) (lf 1008901984982138926) (lf 8560226106682844512324) (lf 100617059377319)) (node (lf 663621) (lf 6862972507520915324956) (lf 663621) (lf 663621)) (node (lf 942187) (lf 12348809272) (lf 942187) (lf 942187))) (node (node (lf 1171471) (lf 3359023) (lf 7674674273965792755724) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 1008922875703066708) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 7822257249148155150376) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 111057050353700) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408773) (lf 3473761) (lf 7248150564) (lf 14295408773)) (node (lf 135802102669479) (lf 9297942718657935556624) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704818709) (lf 7822347324439237607470) (lf 5704818709) (lf 5704818709)) (node (lf 16309182643) (lf 1044942872669577284) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615939732) (lf 1134996725959720976) (lf 1098993765584617520) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 837765192095219736) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224371956933029609626) (lf 9298140903429819285568) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 11945787428) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630618117) (lf 3457291) (lf 114362497499206) (lf 4630618117)) (node (lf 31339370061863) (lf 1135014320695902262) (lf 945866979670638666) (lf 31339370061863)) (node (lf 1053962173398212802) (lf 864776895462899740) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1597603) (lf 14764728412) (lf 1597603) (lf 1597603))) (node (node (lf 13892968591) (lf 3522875) (lf 936825695555420172) (lf 13892968591)) (node (lf 62125695639569) (lf 1135030262339436640) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 981877083783921704) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 105015306240048) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410069) (lf 3457393) (lf 1098986069003108388) (lf 3825410069)) (node (lf 12416639145) (lf 9298023783451228373008) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364932) (lf 864791189114060854) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549845) (lf 122609103372362) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269911) (lf 117658683621400) (lf 9002902918560800620594) (lf 1269911)) (node (lf 70922862534705) (lf 102259682131992) (lf 70922862534705) (lf 70922862534705)) (node (lf 68725987057741) (lf 1080981565829988428) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792886373586534460) (lf 114360350015526) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 891803995751956615) (lf 3375385) (lf 120960372670546) (lf 891803995751956615)) (node (lf 15570763945) (lf 954868685058244672) (lf 15570763945) (lf 15570763945)) (node (lf 59928820162629) (lf 8043735265026314502172) (lf 59928820162629) (lf 59928820162629)) (node (lf 134155989721284) (lf 882810539720867852) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 936836693155233932) (lf 3162443) (lf 990873288056373268) (lf 936836693155233932)) (node (lf 16308986035) (lf 1134986279256260624) (lf 16308986035) (lf 16308986035)) (node (lf 50033618231379) (lf 8265123222106065813544) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722499121) (lf 891817741525762098) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14698373275) (lf 3506557) (lf 909820588183650346) (lf 14698373275)) (node (lf 103916399648939) (lf 8855391997673941401616) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510272597) (lf 864793388137316410) (lf 6510272597) (lf 6510272597)) (node (lf 16577880279) (lf 81373255860236) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509830169) (lf 954870333855924252) (lf 7674728341350577111096) (lf 6509830169)) (node (lf 1614019) (lf 123151745384472) (lf 1614019) (lf 1614019)) (node (lf 123709890928797) (lf 8855401042256591503444) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007727) (lf 12616958000) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1155085) (lf 3522847) (lf 828739301008506892) (lf 1155085)) (node (lf 12617859212) (lf 123156241842252) (lf 12617859212) (lf 12617859212)) (node (lf 100948774286038799349235726) (lf 7822203205952626606120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9076870068535266164902) (lf 882786897200971796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161436819) (lf 3342675) (lf 909808495837659156) (lf 14161436819)) (node (lf 1098981675520901268) (lf 7822176171160722800656) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8929206032956583854226) (lf 8855274920576303972398) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1990771) (lf 882810542942093372) (lf 1990771) (lf 1990771))) (node (node (lf 86322065875085) (lf 837759150552727568) (lf 990895278289027120) (lf 86322065875085)) (node (lf 1423172670715281436) (lf 963856087935844376) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 50033349713947) (lf 954868679756578880) (lf 50033349713947) (lf 50033349713947)) (node (lf 140753999036600) (lf 9932505108) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1368227) (lf 1008913530189774888) (lf 9003002001051137835064) (lf 1368227)) (node (lf 5839052807) (lf 1080987063388209176) (lf 5839052807) (lf 5839052807)) (node (lf 1827031) (lf 105012756471820) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 115460666966066) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204359) (lf 17248952513) (lf 127555966140476) (lf 1204359)) (node (lf 127005875314855) (lf 1080971124630487086) (lf 945863681135755332) (lf 127005875314855)) (node (lf 1477237857751449668) (lf 8264925057125391384604) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1990885) (lf 13154115652) (lf 1990885) (lf 1990885))) (node (node (lf 5301739535) (lf 3162419) (lf 7674728317161321299980) (lf 5301739535)) (node (lf 1071961176664260774) (lf 1135023667417153620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523155985) (lf 9297996775047603634216) (lf 44535523155985) (lf 44535523155985)) (node (lf 1126030764498567338) (lf 882796792805621798) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1677910023) (lf 3162467) (lf 909824986230177828) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 9297978747454954586128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 8265096203806836424750) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 1098986074036666436) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 270363) (lf 95668450738200) (lf 127550597431344) (lf 270363)) (node (lf 16980091037) (lf 963865983540641816) (lf 16980091037) (lf 16980091037)) (node (lf 53332555817037) (lf 954876376337989708) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019261) (lf 13288128548) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 134153707094086) (lf 10000375941)) (node (lf 57727649128485) (lf 927848738104918074) (lf 990906274479308880) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 8265006121918684200988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852597349) (lf 15571083368) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398541) (lf 3408193) (lf 81367081975828) (lf 44533509398541)) (node (lf 11216124826914795094032) (lf 756683904919994384) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 7822347321140702724136) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 111063492804656) (lf 16175194343) (lf 16175194343))) (node (node (lf 3959660571) (lf 3178869) (lf 990906273405468708) (lf 3959660571)) (node (lf 12416639145) (lf 981863889644388368) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653250196) (lf 9298023804341949300790) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007253) (lf 114356457824336) (lf 2007253) (lf 2007253))) (node (node (lf 1237135) (lf 123158389325848) (lf 9002920932959310135346) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 105558217064472) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 51132995575837) (lf 1135026961187029068) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224522429) (lf 11140956198) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2885902347) (lf 3490073) (lf 127558113624156) (lf 2885902347)) (node (lf 10994736881380318601250) (lf 1008911880586788928) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928820162573) (lf 8043744272225569259548) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 1044940126306500620) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 3391821) (lf 7453286327881157722132) (lf 3422724115)) (node (lf 12685090995) (lf 6862891436130552741904) (lf 12685090995) (lf 12685090995)) (node (lf 102158438020455122562727954) (lf 9298167911833444024360) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225344864161882050265136) (lf 945860937054306354) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 33537051025429) (lf 3506559) (lf 7231952432688632627242) (lf 33537051025429)) (node (lf 138001260109995) (lf 8855401004873196158992) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510272537) (lf 8855301948771138011194) (lf 6510272537) (lf 6510272537)) (node (lf 16577650871) (lf 97865930522636) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805813393) (lf 1008913529384468508) (lf 882806689282687032) (lf 10805813393)) (node (lf 1613893) (lf 963883575726948376) (lf 1613893) (lf 1613893)) (node (lf 1008927827197329564) (lf 8855446078252865290324) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 909407) (lf 13959299120) (lf 909407) (lf 909407)))) (node (node (node (lf 42333143965709) (lf 3260709) (lf 76973061996556) (lf 42333143965709)) (node (lf 12617859212) (lf 138551552344140) (lf 12617859212) (lf 12617859212)) (node (lf 131405666967755) (lf 6863008542915004121128) (lf 131405666967755) (lf 131405666967755)) (node (lf 13282160193960349040680) (lf 909808494965243924) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 46731190509587) (lf 3440987) (lf 8117513229723985657876) (lf 46731190509587)) (node (lf 1499191) (lf 8855193839290336739344) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 7896071250339426730030) (lf 5704933445) (lf 5704933445)) (node (lf 7986896947) (lf 1044940129527726140) (lf 7986896947) (lf 7986896947))) (node (node (lf 121508719730843) (lf 107212048007184) (lf 990899676335603760) (lf 121508719730843)) (node (lf 12953559227) (lf 783718697226534936) (lf 12953559227) (lf 12953559227)) (node (lf 121510733439179) (lf 1080969471202000960) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 107762072190996) (lf 8389615723) (lf 8389615723))) (node (node (lf 1315106069458231330) (lf 864786790262095907) (lf 8117477222917199183932) (lf 1315106069458231330)) (node (lf 127007486173319) (lf 6715371533333206204444) (lf 127007486173319) (lf 127007486173319)) (node (lf 141302345474257) (lf 127556167467103) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445859000902036996286) (lf 134152364916786) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335435) (lf 3260675) (lf 111063828348996) (lf 1335435)) (node (lf 8486322024707362447522) (lf 107214598144054) (lf 1044942872938086468) (lf 8486322024707362447522)) (node (lf 99740291233317385855918146) (lf 819740899189112860) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1990887) (lf 14966898758) (lf 1990887) (lf 1990887))) (node (node (lf 9731956875) (lf 3326259) (lf 9002893890470824935436) (lf 9731956875)) (node (lf 35737416622121) (lf 1080981569252753494) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192783) (lf 7896071247040891846696) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314408036) (lf 882810541734133802) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5838921751) (lf 3342691) (lf 909828284765110308) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 8855274904083629555728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785941) (lf 8855401021365870575662) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936101522781798484) (lf 108858899685446) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 188431) (lf 105564055535640) (lf 7674692309255023198258) (lf 188431)) (node (lf 516151) (lf 837769590141796376) (lf 516151) (lf 516151)) (node (lf 68725718605909) (lf 1080977167783411788) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 15570108452) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1105927) (lf 3440913) (lf 127556905664586) (lf 1105927)) (node (lf 10920940896786848227366) (lf 1008908582051905594) (lf 9003002015344788996178) (lf 10920940896786848227366)) (node (lf 44535388921869) (lf 954848888547278876) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693637) (lf 16376127604) (lf 7315693637) (lf 7315693637))) (node (node (lf 82209907429036952849072140) (lf 3522881) (lf 936830091722522644) (lf 82209907429036952849072140)) (node (lf 63225878470707) (lf 864770297587499024) (lf 63225878470707) (lf 63225878470707)) (node (lf 132506252353681) (lf 8043735271623384268840) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943791) (lf 115455096930352) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537361555) (lf 3252619) (lf 127550597431332) (lf 10537361555)) (node (lf 12953526441) (lf 7822347307946563190800) (lf 12953526441) (lf 12953526441)) (node (lf 135804116164807) (lf 1080963973643862070) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 1098993770618060882) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627507527822) (lf 878294296783290396) (lf 8560235103986494619698) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 981890277923356696) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 105180088500219139439820828) (lf 8265096221399022469198) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445872513900345000124) (lf 107763548586026) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10403029131) (lf 3473693) (lf 134155988795496) (lf 10403029131)) (node (lf 11745452171) (lf 1135014321366990912) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468941) (lf 8265123215508996046876) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577798375) (lf 81370236092436) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3408207) (lf 7674674278363839266836) (lf 10134659219)) (node (lf 16443220147) (lf 8855139796094808195088) (lf 16443220147) (lf 16443220147)) (node (lf 118211795902611) (lf 819750794793762862) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192074449) (lf 1098983324385181746) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 51129237020685) (lf 107212047581200) (lf 8117504234619358806058) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 8855446040869469945872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 696345) (lf 1135009369000869946) (lf 696345) (lf 696345)) (node (lf 17248985321) (lf 108861046964236) (lf 17248985321) (lf 17248985321))) (node (node (lf 15100813457) (lf 819747502097350696) (lf 909828287046959160) (lf 15100813457)) (node (lf 125908377182341) (lf 1008922871206674456) (lf 125908377182341) (lf 125908377182341)) (node (lf 1135030266232471708) (lf 8855419057754612645974) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105583) (lf 884784) (lf 2105583) (lf 2105583)))) (node (node (node (lf 86321394720907) (lf 3211559) (lf 945832893065068556) (lf 86321394720907)) (node (lf 26941189349391) (lf 1008919577168183374) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532717255) (lf 7822239234749645635624) (lf 131405532717255) (lf 131405532717255)) (node (lf 15638241449) (lf 990896931314827284) (lf 15638241449) (lf 15638241449))) (node (node (lf 10182981046451145187346) (lf 3178845) (lf 936839987327189028) (lf 10182981046451145187346)) (node (lf 30239992635415) (lf 7084333429808762830864) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995624981) (lf 9298023799943902789678) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 909834883244310596) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506840682637) (lf 954870333050617872) (lf 936859778536783920) (lf 121506840682637)) (node (lf 12685107357) (lf 927833887449874456) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 7896161332227578953792) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 115458653700116) (lf 16980599027) (lf 16980599027))) (node (node (lf 30239724216359) (lf 95662612267043) (lf 7453376426261984362564) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 7600815248872875294748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153045214564941984) (lf 9932890132) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 111063023042616) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17249050865) (lf 12348915768) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 954870335063883822) (lf 909834884116725828) (lf 88858040197222780681601030)) (node (lf 7047012421) (lf 8855193845887406506012) (lf 7047012421) (lf 7047012421)) (node (lf 942181) (lf 778288) (lf 942181) (lf 942181))) (node (node (lf 10537279629) (lf 3260715) (lf 7748434228663000907788) (lf 10537279629)) (node (lf 91277957943850287122169894) (lf 1135020368882270286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 9297978760649094119464) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742763) (lf 93464864047140) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295408787) (lf 3375457) (lf 107756703318052) (lf 14295408787)) (node (lf 101717107957927) (lf 8043564121643404345360) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852499029) (lf 1008901980485681198) (lf 7852499029) (lf 7852499029)) (node (lf 16577880243) (lf 990899682979577924) (lf 16577880243) (lf 16577880243))) (node (node (lf 121508719730829) (lf 1008913528579162128) (lf 990906273405468720) (lf 121508719730829)) (node (lf 16980123837) (lf 1080956277062172696) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956933029675210) (lf 8855401031261475225664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 11140382756) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3482023) (lf 13154222148) (lf 1089541)) (node (lf 26940786663461) (lf 1008906383028650038) (lf 990900776921169990) (lf 26940786663461)) (node (lf 120410416439435) (lf 7822257242551085383708) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925283) (lf 14094426194) (lf 1925283) (lf 1925283))) (node (node (lf 13892706443) (lf 3359035) (lf 909804097791148044) (lf 13892706443)) (node (lf 62125695688721) (lf 1080983768276009050) (lf 62125695688721) (lf 62125695688721)) (node (lf 5436448785) (lf 927833887450169384) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 990885382885965866) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 3342701) (lf 936856480001851428) (lf 14429905047)) (node (lf 35737953443865) (lf 7896071233846752313360) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510330671253) (lf 837769591349788726) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549875) (lf 990902975072010314) (lf 16980549875) (lf 16980549875))) (node (node (lf 1319055) (lf 13086851096) (lf 7453376416366379712562) (lf 1319055)) (node (lf 1564847) (lf 1080963973643681816) (lf 1564847) (lf 1564847)) (node (lf 53332555767885) (lf 1135023662652096588) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672658288700) (lf 103365233573926) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 127557308317776) (lf 11208417415)) (node (lf 15570641062) (lf 105564055633984) (lf 15570641062) (lf 15570641062)) (node (lf 51132458688525) (lf 1134992876326453276) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443580645) (lf 105012756086796) (lf 16443580645) (lf 16443580645))) (node (node (lf 87970662170764) (lf 3293509) (lf 828743699055116308) (lf 87970662170764)) (node (lf 12282388627) (lf 981863889643962384) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898670224) (lf 8265105207707556298792) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 134153237332016) (lf 1974385) (lf 1974385))) (node (node (lf 14698111123) (lf 3391869) (lf 7674674288259443916838) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 7896161305839299887120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108007568553951382) (lf 8265105215404137693238) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 127556167499880) (lf 2023655) (lf 2023655))) (node (node (lf 6509830173) (lf 107212853313564) (lf 846777892263657528) (lf 6509830173)) (node (lf 581699) (lf 116553870311448) (lf 581699) (lf 581699)) (node (lf 121510733455517) (lf 8855419053356566134862) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 134151828045866) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13624369291) (lf 3440927) (lf 7453151215494289850380) (lf 13624369291)) (node (lf 129204361715851) (lf 117653516156963) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523139655) (lf 6862972514117985091624) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781959) (lf 860288693830090772) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3227987) (lf 8117450179329202356244) (lf 14161207443)) (node (lf 16443220117) (lf 7084306408210998558736) (lf 16443220117) (lf 16443220117)) (node (lf 8929206034056162730178) (lf 837765193303277614) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541456) (lf 990896933730746424) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 85837127663781805736280076) (lf 878297594512916496) (lf 945857082320945200) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 864776894657298456) (lf 68723839311931) (lf 68723839311931)) (node (lf 67626206978123) (lf 9298167921729048674362) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153056760913526968) (lf 9396125708) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 319523) (lf 92364077555752) (lf 8117513249515194957880) (lf 319523)) (node (lf 1630279) (lf 1135024762163740696) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 8855446081551400173658) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 108863597101106) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1335429) (lf 2105569) (lf 111063291478076) (lf 1335429)) (node (lf 96218610196615) (lf 1080959575597105187) (lf 936856481880997956) (lf 96218610196615)) (node (lf 7047094341) (lf 7084333436405832597532) (lf 7047094341) (lf 7047094341)) (node (lf 106994141370981130044981282) (lf 12819333180) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140973579) (lf 3457327) (lf 8117396131735627300876) (lf 1140973579)) (node (lf 96218744414351) (lf 1008922877850550356) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465229) (lf 8043618178033072422952) (lf 5436465229) (lf 5436465229)) (node (lf 16846250187) (lf 114355585286180) (lf 16846250187) (lf 16846250187))) (node (node (lf 954848892909928580) (lf 3490145) (lf 134148203610148) (lf 954848892909928580)) (node (lf 100617327796375) (lf 6863008529720864587792) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852433429) (lf 8855364992568851546158) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056519836713138) (lf 107764958199876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414157133615939724) (lf 1135014318145765392) (lf 1044956066809086000) (lf 8117414157133615939724)) (node (lf 1548445) (lf 864786790262095896) (lf 1548445) (lf 1548445)) (node (lf 9224371956382669815962) (lf 8855446067257749012544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 12348489764) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 115462009143366) (lf 2483200005)) (node (lf 57727649128487) (lf 878307492936286266) (lf 9002956974950468698186) (lf 57727649128487)) (node (lf 981897982089117834) (lf 7822284264148849655836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8929278100447367282850) (lf 14967079004) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600842263877932630150) (lf 3277117) (lf 9002956940865608237068) (lf 7600842263877932630150)) (node (lf 62126769446929) (lf 1135030264486920288) (lf 62126769446929) (lf 62126769446929)) (node (lf 7584096337) (lf 1008898681950797864) (lf 7584096337) (lf 7584096337)) (node (lf 7449927727) (lf 105015708942384) (lf 7449927727) (lf 7449927727))) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 936859778536783908) (lf 10330428900450345598996)) (node (lf 1515703) (lf 927820693310636048) (lf 1515703) (lf 1515703)) (node (lf 990909030104334484) (lf 7822284278442500816950) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072821) (lf 1098989372571549770) (lf 2072821) (lf 2072821))) (node (node (lf 1269903) (lf 117660831105048) (lf 7674755359649806499890) (lf 1269903)) (node (lf 96716463925156082222497824) (lf 954865381221548056) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 53332555702301) (lf 1135024762163740748) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245789) (lf 115459861659686) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1138699) (lf 3408153) (lf 127557442535506) (lf 1138699)) (node (lf 1400875) (lf 954870336271843392) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8265096193911231774748) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 1004410478438940684) (lf 1892455) (lf 1892455))) (node (node (lf 114359947894926) (lf 3293515) (lf 1098959680723877908) (lf 114359947894926)) (node (lf 16308920467) (lf 6198808649475800924176) (lf 16308920467) (lf 16308920467)) (node (lf 102158438020456222141603906) (lf 8855419032465845207080) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129454063665) (lf 891810589130145842) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8043618171440365453450) (lf 3539325) (lf 936842186350526506) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 9298113855443775946768) (lf 138001394393259) (lf 138001394393259)) (node (lf 712789) (lf 7822284280641524072506) (lf 712789) (lf 712789)) (node (lf 16577880247) (lf 9395535884) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362346513) (lf 963877533110681628) (lf 7748515317645549535288) (lf 4362346513)) (node (lf 1630403) (lf 131948912148504) (lf 1630403) (lf 1630403)) (node (lf 139103322218653) (lf 8265123246295321624660) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 13153894448) (lf 1007711) (lf 1007711)))) (node (node (node (lf 15944059559947) (lf 3178789) (lf 882782497342259212) (lf 15944059559947)) (node (lf 1540266) (lf 123158389325900) (lf 1540266) (lf 1540266)) (node (lf 100949364644900102929465358) (lf 8264925063722461151272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1908841) (lf 891817739512496148) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3293529) (lf 8117504222524730900500) (lf 7748434236364146507923)) (node (lf 134152768077972) (lf 7895963147455695224848) (lf 134152768077972) (lf 134152768077972)) (node (lf 8929206034056095482002) (lf 9297996778346138517550) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 882808887433527356) (lf 7852679251) (lf 7852679251))) (node (node (lf 121506572230805) (lf 878304191582781456) (lf 909834881834975280) (lf 121506572230805)) (node (lf 1423205656265465914) (lf 1008892084880637976) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 104575551798932480008470554) (lf 963875879145537600) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140753864818872) (lf 97866467393556) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1400995) (lf 1080956280485314600) (lf 7453367414664683094076) (lf 1400995)) (node (lf 56630687883271) (lf 1135030259721961496) (lf 56630687883271) (lf 56630687883271)) (node (lf 1827023) (lf 105013293342740) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 120958225186866) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335431) (lf 17248821441) (lf 12617351228) (lf 1335431)) (node (lf 100617059360903) (lf 1135002774548742190) (lf 9002956971651933814852) (lf 100617059360903)) (node (lf 1663051) (lf 8855220867485170778140) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 14966882372) (lf 1876163) (lf 1876163))) (node (node (lf 3154239499) (lf 3195187) (lf 7748515293456293724172) (lf 3154239499)) (node (lf 1071961176664260750) (lf 981902379597906006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223439) (lf 864783492532666408) (lf 6510223439) (lf 6510223439)) (node (lf 68727060930667) (lf 990883183862710310) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3691192343) (lf 3228003) (lf 936846584397053988) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 7084387473004291375120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 8855392014166615818286) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407238955417700) (lf 909835982755938374) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 270351) (lf 107214061027352) (lf 134148204101680) (lf 270351)) (node (lf 1564735) (lf 1008901980485435416) (lf 1564735) (lf 1564735)) (node (lf 68725987057755) (lf 963883575726948428) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 13556596772) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221601413) (lf 3326221) (lf 114362765934666) (lf 13221601413)) (node (lf 57728185999397) (lf 954870335869190202) (lf 9003002014245277368400) (lf 57728185999397)) (node (lf 44535388921925) (lf 8855301932278463594524) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047258181) (lf 1564780) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035244966473436872716) (lf 3440961) (lf 801722100888141844) (lf 10035244966473436872716)) (node (lf 11216124835161333628944) (lf 783705503086870544) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132506252353743) (lf 8265069178910537269288) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 111057050353712) (lf 16175194319) (lf 16175194319))) (node (node (lf 6107144219) (lf 3277173) (lf 114356457701412) (lf 6107144219)) (node (lf 12953526441) (lf 1008885487811264528) (lf 12953526441) (lf 12953526441)) (node (lf 1761367) (lf 954863182198439990) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 122609506025552) (lf 16980549861) (lf 16980549861))) (node (node (lf 1564823) (lf 131954482479128) (lf 7748569357542543196210) (lf 1564823)) (node (lf 96718788228421268019740704) (lf 927847081589604376) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 68725718556701) (lf 1080987063388209228) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664395965) (lf 134151559610406) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 5033517067) (lf 3277083) (lf 14764834908) (lf 5033517067)) (node (lf 10994736874783047434250) (lf 1008913531800387648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625468997) (lf 8265105201110486532124) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986798631) (lf 105012756578316) (lf 7986798631) (lf 7986798631))) (node (node (lf 5570207763) (lf 3457357) (lf 7674647256766074994708) (lf 5570207763)) (node (lf 12416606357) (lf 7084252365015470014480) (lf 12416606357) (lf 12416606357)) (node (lf 102158438020456222074355730) (lf 9298239969427482083368) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991998988336) (lf 990896933328093234) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 18143888187405) (lf 3539327) (lf 7453313361573549899818) (lf 18143888187405)) (node (lf 138001260044443) (lf 9298122862643030704144) (lf 138001260044443) (lf 138001260044443)) (node (lf 712729) (lf 954865381221695546) (lf 712729) (lf 712729)) (node (lf 16577896681) (lf 101164465455116) (lf 16577896681) (lf 16577896681))) (node (node (lf 12953329821) (lf 1080971123422527516) (lf 9002893914660080746552) (lf 12953329821)) (node (lf 5704884293) (lf 1008919572671741976) (lf 5704884293) (lf 5704884293)) (node (lf 9298167940976811344028) (lf 9298167936022699835476) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138689183988937637950) (lf 14093533232) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9887580933094851559428) (lf 3309861) (lf 882782497342357516) (lf 9887580933094851559428)) (node (lf 1540236) (lf 954876383787122766) (lf 1540236) (lf 1540236)) (node (lf 114912858300559) (lf 7084369471799921393704) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145191) (lf 936853735786283028) (lf 16175145191) (lf 16175145191))) (node (node (lf 15944596496389) (lf 3473755) (lf 9003001981259928535060) (lf 15944596496389)) (node (lf 31339772796967) (lf 9297915697060171284496) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433491) (lf 8043645202929371578414) (lf 7852433491) (lf 7852433491)) (node (lf 8255332435) (lf 105015977803836) (lf 8255332435) (lf 8255332435))) (node (node (lf 88521223348365) (lf 927831143100301328) (lf 107759387836464) (lf 88521223348365)) (node (lf 1548475) (lf 837761893560287256) (lf 1548475) (lf 1548475)) (node (lf 138003542139091) (lf 1135012667535753280) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 108861583835156) (lf 8389615707) (lf 8389615707))) (node (node (lf 10773348921001831055364) (lf 864786796906020910) (lf 909830486070214716) (lf 10773348921001831055364)) (node (lf 127008023044231) (lf 6862945485923151052828) (lf 127008023044231) (lf 127008023044231)) (node (lf 123709890896033) (lf 12818939916) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105473) (lf 103366441533496) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 114362363281476) (lf 1597579)) (node (lf 8486285992611741450374) (lf 927841589735833654) (lf 1098986069003436100) (lf 8486285992611741450374)) (node (lf 99739700883462732043010058) (lf 7822239228152575868956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892547) (lf 13557555274) (lf 1892547) (lf 1892547))) (node (node (lf 9731956871) (lf 3359031) (lf 7453376395475658784780) (lf 9731956871)) (node (lf 26941189333009) (lf 1080981571400237142) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412305) (lf 8043645199630836695080) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429734148749317144652) (lf 882798991828877354) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12282159251) (lf 3211625) (lf 936849882931986468) (lf 12282159251)) (node (lf 1515577) (lf 9297996761853464100880) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 8855446057362144362542) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407238955302996) (lf 936859779543466058) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 778255) (lf 107215269134360) (lf 7305793456577180106802) (lf 778255)) (node (lf 516143) (lf 100060658843672) (lf 516143) (lf 516143)) (node (lf 51133398294557) (lf 963886874261880908) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 884772) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 13556875338) (lf 2617434119)) (node (lf 10920940896786848227364) (lf 1008913531397734458) (lf 1098993765584830546) (lf 10920940896786848227364)) (node (lf 51132458688581) (lf 963856087936237596) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693605) (lf 16375513183) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035389090458612408334) (lf 3547567) (lf 945837291111481364) (lf 10035389090458612408334)) (node (lf 11289668611578869858322) (lf 79169937670160) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131956429430990) (lf 8265096200508301541416) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040911055) (lf 120959097602096) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537361547) (lf 3449251) (lf 134148204101668) (lf 10537361547)) (node (lf 1531963) (lf 7896134284241535614992) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1135007169977614390) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 1044956066809110620) (lf 7986896951) (lf 7986896951))) (node (node (lf 1318945) (lf 783715955829489692) (lf 9002956961756329164850) (lf 1318945)) (node (lf 1153027620231151776) (lf 1008911876090232856) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890978005) (lf 8855392031758801862734) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606779068) (lf 108863060230186) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11476770955) (lf 3490077) (lf 16375513196) (lf 11476770955)) (node (lf 15772016811) (lf 113262784528460) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 9298140883638609985564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 860280997248581652) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403094675) (lf 3457359) (lf 7748461254658811691028) (lf 10403094675)) (node (lf 16443138197) (lf 9297861653864642740240) (lf 16443138197) (lf 16443138197)) (node (lf 133605361361107) (lf 7822239238048180518958) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419314385) (lf 846777891391242296) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 51131384569877) (lf 734172510832263184) (lf 882803388063301680) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 9298239956233342550032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794649) (lf 8265096210403906191418) (lf 794649) (lf 794649)) (node (lf 17248985273) (lf 111060070252556) (lf 17248985273) (lf 17248985273))) (node (node (lf 15101075617) (lf 878304193193394216) (lf 7748569360841078079544) (lf 15101075617)) (node (lf 125358554259650) (lf 1080980466318344216) (lf 125358554259650) (lf 125358554259650)) (node (lf 1826911) (lf 9298140915524447191126) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 16375513136) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9731940491) (lf 3424553) (lf 990868890009862156) (lf 9731940491)) (node (lf 26941189316623) (lf 1008919579315667022) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 7896026211044618059816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175145129) (lf 990873288258060308) (lf 16175145129) (lf 16175145129))) (node (node (lf 10182981044251920580612) (lf 3244381) (lf 936842186350477348) (lf 10182981044251920580612)) (node (lf 65424633258023) (lf 783705505100316688) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 927837185985052718) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 1004413780731969604) (lf 16846332147) (lf 16846332147))) (node (node (lf 121508719763613) (lf 963877532305375248) (lf 990902974870536240) (lf 121508719763613)) (node (lf 16980091067) (lf 954855485616750616) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139035) (lf 8265096213702441074752) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 120956211920916) (lf 16980599019) (lf 16980599019))) (node (node (lf 30239724199943) (lf 95668450983982) (lf 891820485607211076) (lf 30239724199943)) (node (lf 1035945575395639430) (lf 7822176177757792567324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9445746397716005126304) (lf 1564708) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8657969249) (lf 114361557975096) (lf 8657969249) (lf 8657969249)))))))
set_option maxRecDepth 524288 in
private def p36206 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fa9a1c3cf26c118b63169342871b075c1c652858bda4a12949c3a525254dc601b926a8d4307b435048e9807223a29b7c0cf0086087a428c93f10a1219643281a090ff24fc43f48a1927e2282936d26d05814d9e9b3871aa6db1ae4371536b84b60d629b4c14103114d9e4638938a6cb075c1df5363909224e29b0c04b0cd610029afc1f10f061df4169535d81520294012535b8b9617f250ac14914294d6627b850f0a164392275c3d309d54d5e1d380a124e94d560e2836526a704d40b25351838e244c0b28861917e21829a7c1390ef613342b8435b8f060d6a9a6c6b50d6618ba854c44108b642a29a5c7db0fc61ee2275c70d09d54d261e983cd0a654d1e40387baa31b45e48678501231913ae07684eaa68b0f44349862ea687187c00c822086bb0e8c1ae53418d0e01443078257123a222e458888aa67f038c276533d8cd219943fa533b84b60d6a160c1eb05814ce61e980e309d54cde3c1835ca66b0f4c275533383da198410e533181260a2a1afc3a306bd4cbe1d1878306bd4cb60ea808701990a661d38298a6570e840eb83b8a6530a54993c6c10d7a18ba992c1e900a209621e0c81707814c8e9919325213211048585325a6464c9421f909aa64b1114991d0a7214a115c84940b59f9602d47ab53218fc61f643b6531f8ff21e9a938c3c90d1249c498c531d888e110c90c531b805a4c5a98cc1e900ae096298bc63d07b5231e48288c6a62b035c0178503250e4c4e94080fe909324144245311926a1c6a987c8c9109722c4425530d88ae11647b3530b8c3618743c7490f8c2618543c7485b90060d940e281390736241c484890f12a6252448888a710b622ec959816524820ae4078831f05d948063359200a6130e8440b81df07794c1e25a81d1012620fe486892f107e02fa982c81703be0efa981c6ad073e0a9c0498288a6031fe43bb869b0b421ea436b892b928e2524495438d871a4bfe40583bea5fb1ff41d952fb8bc21ffc25a85f2a5f3076c1df47c3810e02043e1804300494bde31f868703d201440fc825725eb220c43752f3a5be20143fa52f183ba496a300c8170c014bbe3ad87630fe9225602b825681a3250444a40cb81a2069c06552ed85420aac57e46018bd2077c300512da25a190c31f921ea25b44ac31d912ca423484490786412471484631d863d24210c0e1ce8302a5d715342aa8bc6a56f0e6495b52e9879e01140568400a5cf0184217488d92a62232972c5e10be6058c971c90925c3252442d52df8efe1df4317525b8142033a10fc1ed043d48ae0308430a40307b492d50ada31211048be5095a15a483c84a9200a15b48ac2218441215948ae915845b21414b763478431085a00743c2862ea5b7407c8248441206d4b661d083c0a5af066c05e52d58f0217243df52d3826e15ca84ac44908824252968c6ad05421b62243c5ef015a121a967c06108654b363c284df0b154b2e2e492c9872a1f02963d01f2092116c7b052c58d1e18ba961d2c3241e116485652c388ae117484a52c1a15648d422d920aa57f17840e992b70be64af645d92bb9222243a95cc38b0f754ade0e983b6a56b00d49398024a5671dec09c8348a5630e8c3c586b30fe94abe2f485cd0bf90f8e01c83e2a55b1cb43de419383b6031a0c8c1910346064a955c327064a34b2954c6b90dcd1dbe0a885da8ed71dbc3ed876aa54f248c43952a58f36117435152a3846a07da950c6170c220ff294fc79b0a2a1c720fcc1e5005607e294ec6850d3d4a6e0a88100a53307940fc52978d0e1a7a461c8c3124724f449152958f3a1c7240fc81f126e1c72949c755024e0c62466c8cd12822302948c6c709854a3e466894110dd4a3600f800b07c54a2e32080310a2e0f6a944c50301ae0402943c64303f14a163aa81270a8d4a0e080928190ea211e4948846a4ff1d5c3ae87f4a4fb00dc1f1527b8d6e1b9a93cc1a7034a0a643f5831aa4eb1ae414c46eb8bd21802352c3d124e91a8633082410616011c11046058d4a181435046e58dca1f7437552778d0a111435152758d2601a4218527381be03740de526d912a250449a44878d86121a14bc3a7052d491e2f786c309151f0e0b68177010206f406e92468f831f043ec87c2a48f07b4045802502da05dc92349438bde121a48fc9411199235e49788d691d30f3493648839282220a44dc81f11d1206e40d891e912f207c44d487d90fa250c44b5271884249be4118888a4db192c29583e4a4d70f3432483e285270e9c14948cf879a0f8a411c823119d21ee4a0887a91332264442c93d110949a60609267921a4996497883ea4c704840928024a4c3048c08f8024877f0e841df525f8f02050c2c5525d81260a8c05f525b80960882414c8a712a625121dac3990769209e35684a90ffe178c04981d10be6241c4868829104e23c441f892d0ae602f422486d6a4b31f843ee825d052d495e22b9044a4ab06940d6818ea4a704fc0a18432a4a349448ee845b23954946224844323a907de0f281f6942b1f843ec826106bd259e4b38a5b12e60a9c4fd496792ce2854151898aa49f0a941578afaa497492c926c4a5095e12646cd524b968636dc2588b389687128c253848f1685259e15282af12cd49260219247808e06f2922c03707c943d627a850521e9490e9218f6b00563d32921c029005e3d3a920c1d30765) (ReplayFast.packedGroup 6 0xdc1f053db90024f6aa01c19b27c5500643c88c8a7ff223441c53fd8b8217f29fdc77b083215ca9fcc08501954fde930831aa7eb026c23853f3891a17e29f8c78d0b1d4fbe042807f00494fb62c7858d09b21772357c779026a0e6c2d887fb038e17844838909114e4b8448c834b069205940b387a90f4e4b0c02886870de2035403a869f1242220c068886904ae0b043a086af10d94fae25a82af27354fa6068886905821d04354886ca7cf0a8c04993e2a7cb00d404553e3876a4e9c05e53e18d5a0a949ed53df81424f7612d8296a7b74eb49ecc9330dad4f5e34d87f90b7204dc3bb84190f524edc2b953d58f524f4e430894ea7a304e43bd834aa79f04e42b953cd849e09c29e5c0a126594f269a785f2a5af4b5c0b353c78cc2087a9e2c1d90b9e17fa9e1c1d90dd54f060a1858ca77f1aac23753bd8cd60ffa064c1af01914eee09b85a527731ddc2b953b7916225329dad2a70d454e7e0e3939ea76705343c6858ca76303e40b253af8fd6152236dc34b049e0a5a36ac6db0f8e1b529d6c1c5275720041da53a98f9a1b5a9d3c84111754e960508296a747173c9c453a190060ed29cfd2fb25c6059a9cec0a126fd4e6e40183b5257b4af42f9539992361b629c3c803270d4e5e2269076a72b059c97185f2a7271e042c653918d560fa42384933917a24ca9c7c1dd0bf94e36970884ea7170774375538983b217f29c3c327117d4e162f99383a57624c29c0c8db10714dfe35c8296a6fb1b0c14b537b8d620a2a9bcc8db08e14dde127935980da09c28c6d35923194dd67e7850b1fbd4dce32483dea6d702fc42186d8a6c3226c462535b8eee15c29a7c7a926832464484533b907e4bea1e0c3a107814cc60eb92d8a65320844315269896a49a497d531d8342245298dc0bd0dae210e4218932a62f1adc24453158eee24ba97ec095017d4bb68838641221d4b9635c8294a5bb22b448952d3849e0d2a961c7a70c761ea23e1c0350f854b060f4934090b7166442d48278b2a209a95fc3a726514a960e392e4a53f18ec94f52a38c864a52943c63b254949e61cc92bea4e34b0c960525d87464daa920c5e926b5255e2f1934e92ab112498e495388b64c6a4a8c05724e125261cf9330928f0e9c99d4941855a4bb249fc39925f924f60f29314926f0f1498b48958d122252497c5e325a524b60d49278925300bc943491d87a24b72488c8052559241631c92a2857f07ac15f41f383ca07ca1dbc399076d0a261cf828884ab07a412a425983d2096212bc1e904ad23e60e7925c8be717842f94305873a0c12104c1e70411082e0f3820a840f079c103428b873e0a2a210c3c908410c061ce8300868f0e6c1a3428d873e0a32143c39f050d07d60f281f484a707a412942c383d60b0a45fc39924810ece1cc83b287630e641d843af87320eba1edc3c507b5134e1e584d2899f0f2c26744d78796135a268c3cb09a115be2f1856e8ae7178c2b9446f8bce11ba416c8bf105922f645f88bc915b22fc4564843917e210a0d0c9110341217e488885e91b3244446c48e192222382458c91111f12106488884090ab244442a40079162001a43cc8b110f120de4588836913b22c444e4821920a2082477c90511dd20d6482883491d724144754059925e016248dc92f1259237e49788de911f24bc44748cb927e232a48cc949128d23ce4a488f291ab252446a48a9929222a2436c95310d920964a9882491e3254c47848db92a6236a453c953114d227e4a9889e827724a409d4917925224da480c929120122be49488ae914724a445148ff927a23fa449c93d112520c649e883090d32504434481992822062472c94111c91f5e4ab87d6922b25543eb486d92a21f5a307c9190c1d21ae48b860e90d324543074867923a183a431c91b0c1d068643581a090af21a40d0482d90da0682415c8670341209643181a08277215c09d4059905a0162020c82b0081001e412800690432084003481d903a001a40cc819000d0d261cd834886970e6c1a545718bc615c2236c5e708d911ae2f3846a88e3179c238441f8792107a211c3c9084510761e4841c89ab0f2c26a50f58a1a43d21adc3a306b50f060ef83c0a48b0f34922534583de4d1299bc3a3266d4cfe1e9933ea5f7074497d52b790064ada98cc68926314b9e1e892e6a59f0f44967528b878a4a2a0fcc63f03f14abe0ec92aea5670e6c959522b87a248aa1f1c3cd07c549f61e6927ca59b17ac9665275874e49d292fc5c924bd0a561d3829485370e9c14d448b8bde122a2c3c5eb0b0d0f861e683e087cb0f341f243df879a0f7a21ac3d1086910be1e8842e885b0f4421644858bde1212241c5ef090512262f78488862f0e9418b431b874a0c6a18ec3a50639139e1e984e686c30e8c1b0435987460d62110c1ed044108760f6821c844707b411144ef87a613ba274c3d309d1086e0f6821a87ff0f3c1ff454b8bda152a2a4c5ed0a91151e2f68546862b0e9418a4319874a0c6292cc0a524b10b4e0f882d284d307bc1344401879e10021fec3cf07f90fe61e783f887f70f3c1fd443187a210c2219c3d1086513b61e984ec8a8717b42a145458bda15121ddc3a107750ef61d083bc87730e841dc45fd8bd217f22c7c5eb0b1d162e2f5858a8b1317ac2c4458d8bd61632929c3d124a517ee2f485fa8bf317a42fc45ff8bd2)) (q (ReplayFast.packedGroup 6 0x9a2715ce031c561924ac98e19081638c2344c6890841568e15782a719e156865908aff054a2ce2acfc61b086138ae70183df1c56233aab4c6352ad1209e09c877b104d567632181f69c570e941d38009001a009c01c80370436088c112861d0cc237dc7158dfaa523119405892909c570e8c1d282d309e237fc7188e090c7203540f9887710ea212448b810102ba38ac29295691c79566e4378877103221240388100ab3323ac43b5597904221daacac2d305dd564e1d283a72b2319ac0258222a4ef18fc94c92a724ed563e32483e2ab1b004c045558b80661914ac4c3db1192561e43c9298ab0b21bc43b8873123e20d4491842100f2128434f5583a8b20592ac0c0532aff21dc41a807aaafb11cc352557b8072149c1f0557980720f82abbc575259d55d602b8689084555ce32583deaae321dc424956f825a03faab6c64b0a4a4912ab5c875122e559aab4c6f12acf143c38d556587460e94ab1c0ed0e1a0b4aab0c6492489557e42c8168aabb0b7c16b954c8e2f21d448b8716aab720c403c55598676090a988c6f101aa556416080d12621556619280ff26c61c6aaabc6cb0d3d55563439324906320c4439460990e2206c43989230c721b2c34f86090ce94a0601780ff250207daaa9c7e10fde1db2aa8c65f07fd553e37d80db09a555363f087ef0ed1552e94c95498e36551e48b8874aa8b1bc438d55438e024cfaaa0c7e10fde1d92a54c6ad2951514e25b9452a62f12ec98b553f87361de4436553d9002073c15793e2aa7750040fb553983de07b414a5537901a19fc37147078e161c1aa9ac7790f515216012935d290954ce01781f2904f0a9c413553180ea070c0b3552f8c9649f2a96c81303ba12f42ff552b852e0a6412f82110c5d54a635684b3054e1b62a93c1dd097a514aa92c6eb034e250aa91c1ad0b1d50f604d943caa431f6c3f586e2aa3f066c2b9551d829a1e342c5551b900a1cb43b45519901e1da2a8bc09d013e0092a8ac5cd2a27203c9c45511a74e0edaa87c1352a1b1de41a4550b8b2a10642489228aa13130c375550787120efaa2bc1d1093e515aa82c743023a0c12a81c5b102cd54060ed94bca9ff16e49ea54fd8d362deaa76c1db29d94d069a087aca97b0ce4a765417826a0da4a0b53d586d24f52a0bd4bd282d53ee7e59005046a3e3aa7cc383112d53de9308025058e0c62a7ad2630a914ad602f81ef256953ce0ed94eea9e316942cf8dd6a9df0cdca76c383077153ae09a83690ef252faa74c5531701539e093854aa9cb1ddc9e454e3870609da902d32312aa481422d923081cf03ac07381bca9c3324c66b9417180d537e2d685af0b2a317aa6ec4d90a85536ea6d85ad0b622da2a6dcbd10b5e2dcaa6cc4d90a65535e24584bea9ab32cc645941717f5534e2d685af0b4e314aa68c383077d533e1c392fea99b05041bc8188a99707642e685faa9931ff43bb85a12819531e3ec86e6a98b1b0c0568488a9870d2ca60c8a9116951261c09448a743074c9d054bf914e0d2a9e7c77b279d52f6a448166a8ab070c3fc807528a94b5e0e1884110be4b5aa5dd267017904560a08114a973096c1af54b791ae23da98dc7ff03a24c6aa5ac0a9042e0a62a27d44f017952ce26c8546a9331b0ca4c54b1852606d418e54af902e17f2a56c1c709525082a55c7770f5152a615386d6a94f52240b254a58fc61d3c3aa93390b15528e46f890ca943049c2a453c98ff64f22a4fd35d053152763f1858aa9370f4c1e88588a93302b414c549782820632a4ac82d11c5524e0a381bca9234e0405f548f835e250aa46c33125b21f6c3ee947aa9174f4c0b3548990be22aa9eac1350ef24f540b35487a7a61e9a41fc2ad107d521612e8296a9070e6c45388250692044415c8318a90322c4455547f826e15c2a3ec1af0b1951e6106829505261faca3c547b841a0a64a3cc1b5063551de26c9284a8330dd4a0c547584b64df6056937ca8e707ec11e5471906e2322a37c821111151b60fd866f0495504e0ec9412a8770e8ca1d546b835e033aa34c8b1026e1ddc0d0853b0ae1519e9708166a8cb050c2e1818ea737074c9cd5463829a0d72856d0ad22e151860ee88090dd5517e4798908a8bb0ed4a2dc16728b3217c45d5457812a02f298dc6ab012a4c6aa2ac69b28554f1640493c4a8a7204c3755419a83e096c1df81a3034e50629d1c7e527b94cbe3bd892e912f205497c481d90124e8a08ac25b265d044e08a81130582225c40e5451849e505609a9414827f04f409f8024a82b0da4a0a52ff83b64bfaa27d26510ad513647988dca89719cc9b5544982824cbaa23c837124d511683f9077087e41e2a21c44322ed51063a687f4a87f1064a1ec6b108dd50ee3c3835d0e0f1c1c3fa543983ae50de40a83bea4a7494c245541b8282506aa1ad43508b2111c8b75435a2ea110c8bf54338d2209a2a18c78b06bd50be3c085c10f7d50b64379298a857024c356931aa853096c9ee81af265d509e09a836502cd50961b587fd07691abe0e1942106d21abaa11c093054602f2a10c5b10ff617caa0fc25b0fb21f741af81af27b950764869265055a024c05f5307854e4c1aa0dc25b28334f743f2835ea82f04d4a0ac7790695504e40985fea823192c1f2540f8ffa50361da940b8f52502648c88b4a80f02340cd86daa69f1ffc9a792faa80b) (q (ReplayFast.packedGroup 6 0x57c781851b1e0d015601780d51c06081c104403f9bfe015401f80d886db190c37881f7050b0b04141c0d110dd0826141886f03ee181c30182c110fa0822141c87b01a23aea103c26b2b890366726826b1d3a37ec7648e6b01aa0d8c70181e7074e0e84141820701b20a1467982e31e2a0e3c1c889291e1e304c68c886f038a1e6c0688200850b09ac74e95c31c05081e1358e9d1cd6380c1d283a70a1e081a141c26b1d3a39ac70183a5074e1bc4103cf1505c63b8475882f7025a09ec5c540d99cd6380c1d28ee105ee081a01fc0551bfe37ec06c803f1c85081e0968ba0807f14346fd8e49007e391432280331c06081c75781f6840f21dc46383db03ff110472b403f81aa37b43228033078a143401f8e4b02770b8c0ff8e5a807f380c0f383a3072e0e941d383a105ee08a46948cdf1a5e07dc1a1827b050609441c7839110ee208460f8d45007e0714a1288251165036606c959301b204ec28682070a163a12103c6450066380c17192991cce3a0c730886f05ee08a4343827b110621ec103825684ab0714a2e413b84d6143472f40d984d6036472f826b1d3203543228033253221dc43a8849122e03fcaa28eab025a0b8c74d40d99c12036409d81ff01b238f2100c2c105860bdc1a1816728b224fa0ffc6451c06079c49481598de2552209dc64500660f141b18e0303ce0e8c1cb83a71bde3a1437892991d06398443b887510f21a1c13d88c7122e219c674838f07b61c7432b865506860d1460984570f2e21b4aaf40d981b204ec32280332b71036670f80d902773b6c70183a5074e3b1413d8cdf05c60bdc77540d98c8a00cc06c8e6501f621bc43b88e5118e0f6c22b8e7d030e1edc2ed85630aea39e402cc0db00b103ee3228033253103663228033036e1f840d487ef05c64a64437887711ca212446383db08ae03640c387b70bb6177420884050ac615d4375854701f63b64766865f2ac903ee06a80ff00b204b477240d99c060e941d38ed71dce0bdc66f827b1d7d016637d84d480ab37ec02a8eed05d20bc43b084111de901566ff8dfb00b239347248e430066191494c886f10ee21d44398849118e248c1748e5701a2220c6f680551c8a110428683da80b337fc6fd80591cd600bc70182e905e23c3c31f929910e2206c75882270ec23c2c329867480ab22bc18f80d51c060e5c1a0868702760b0c15f825504b21e643ca86f505fa09ec142828300aa245407d81a10382036209dc0d51c060e5c1a0868704aa0964161836f06e20afc34e82850506015437a86f91002056417e931c80b30ba417880591cca04ec0aac24f04dd04ee0198645253221dc4638e990a1a56941ed8ed108823b6a02cc0330c8a4a64439892310de034444180590a1a04ec72f95a52b9239cc74186831cc21104aab87611d0104ee1a0813b04aa094c3068005058504eeae88e0281b30d04457836d03961ff41db88bb1166068443680d900aa1ddc09d40fb87460e8407d836b1755016632280332b9a577494c80d5078a380c0f38397074a0e9c1d0886f10ee2124463810107b605640aa95db06ca34bc67982fd057a08040ff886910321a0c20d80972b9201646f88856abb7380c1d183a5074e576aaeece0307460e941d383412bb734a467481fd06763232ae6ce0307460e9cae68e5f068233a4ae8c27b1cc1573632280332b4a39cc74195b9a532110443b88c707b5564e2868e6484ff380c1cb827f05024c72ab2c47307f1557660e8d2d06ca349a75dc2090c160b026fdcdff2aca380c6fd86450c863c0c78a82d905be3b847358229005e56e4a998877109239a627c956e9bf755747098e691bf637da757c2271c8d37ee6fd8e031d76564c1138eaf05b23b1aac9c50d2b7200cc1d183a503ee21bc43b88e5109203fc08081512ae20b4cac986ed2537155c2694ebb806655941d183a50a2e3aec0fb887710ea212448b871b0dda0b4c069929b2ae13aee70181e7044e3aec49455cb871e0bcaab8c00d0036022a757d5cb1c05081e00182069cd3384c019955d2aca380c0588eaf045255c473c8e431cd23a1427f86ef03ee21dc43a88731cc2231c48b889307b61c74ae6826b1cbe3a0c13d869b0569573618f82f29cd3559473c8e03045202c401982dd03ee39a443b8873118e224c27a83db1cc2573472f95a51ce6110474155719c063abc1148e13006607dc43a89172ba21434adc8e03006608a4ab881f6ab73034cadc55d1aaca145cae88e26abb31bb438d4eaf9c26557475780332aca37ec70595db2bb2389aaedc2d91c795766aea81f69d5f380c1138e611c06089caec8ec705b23abaaecce03044e00ccab292991d77575475d55d7844e3ac2aeac6ef0a06552294ac5030dde4a52ae9c5032ba31bbc38d55cf85ba09baae6c27b07560ac2ae5c22704523abaae4c3a3074e56aa79ec50b09ea3cf2ae3ce0303f6090aae2ce9d2b8709ec75852878d0e4a1aae0c1f52b7f4a9c34f4e459c8a569472846758d9619d2715c2a7055e2e3a70cc7012669380e7018e2b1c32384aadec0331bfd56ee3118268ab73035cac9c3a3074a559416987031e793866ac984051c3101c60388818ab6f3d2c2888f40ab6b206c33a55b381c20b4aad8c2af054e33caad7c8c50de2245c38d55ad84d209baad5c05f04d156a60288078ab4f110494e55a587460e9c718c69300d2) (ReplayFast.packedGroup 6 0x2eaa2b5c7fd0eee50321f7d43528890fae37c87790585080e02593bc81930dec99b4099901a1db202cc1a30191001e04c80591036001c01c8f6b01ae1bbc278800b00123e7c10188eb1046135426985630a6e10cc7cb841b0a7211945c542039f3e18ec37784f112721c6a0abc6352acd054e34086b725dd046e330860c813301642b5881a800f0164377881b09e200e4013800701ae3dac020c6432a95001e40d8059000e1bbc2788039004e00240208f6b1ef207943218053285a186c34183cb11ca21a440c84d30a6e0fbc53040419036016430d86ef09e2010408d88e5126a1c6c31d8f9e80830164321881b008207ac37784f10f290106020809902a619d40a986430dde13c449d871a82a7186c37784f1004e3e3408d88ed10961e640ab411b89e200240a984d2813307947cf4041800e188c30d8027001a0024265863b0cae010404c81e51f2e3e247c68f9108920d34169928502a6299a04cc63b0d061bbc1e58099023621a20abcf9105aa03fc0968f8e8237009c003861b0dde13c400483cb11ca134c29b83ff023620641f78f950aae180a08dc05307d640aa020c0270c76195c34186ef09e20f2c0f4811b008221a208dc1e90133009c31d865710de24a47c68f9105aa02647c7404180a207a444193250082095a003c6830dde13c401c802700120f2c3498007057215ac7b58f9f1f12035c31d81e900a2195c0ab8f91264a095c16a8f8f01320104434409980723dac2788027108a55ba020c3cb11ca206426a84d30236026410183ef256622a40204007800e15ae2788643004e1bbcaa540078012009c01c84f10d26186c34186ef07963dac7cf8f891f1a035c31d81e900a2055c12b827902a6134c476889b113a001c30782c104060bd41118f8682a714dc29c815282af186c34183cb11122214475882110d6134c29b83ef02a70ffc7ca40599f42417c02c886f03f101664728883004e00e47c280d71f42206c278905f0c7e196480c856b2082079471d8e3f00160f2c60f860302ae054c0ae812b025a402402c84330d263f1c028955525ee206404c81a1105a22ac47d864f265e135202cc4f10ac6016416a8ff48ad715ac82f464f8dee1bec1a4456b80723e1406b8fa1103613c41b880270c7e19642b581f9089221bc4398d29123e248c210904a8ad71124342863f00a6079471d8e3f079620bc41b8835123e249c43b841b08461a7c351876f03ee15942b586c70ff21aac98f905d044a1a044a2864f10da1bcc4314d2980a61a14ac248478cbe0ff2419c8471065307e94181f897170fec7ca4a6187fe3dda43ec80d0eca1fac370481b86e20f7a3ccc15b25111e5e3c085868f2b5524494476f8c724a6232cc15b25064a62328c69308650e5e43c81f886e300dc01c864b07ba19241b884f9072d13461ca827688431a14224841b00f24a4434f43ed84e209dc1bb826880f3014c2248078872f13dc7c24371872e0dc41f6441b80a61a1421043ed8c623e0c7b58f8508363d321b8c6130c621844013800b0012035c26886ef06e23e7c7a783ed11ca24d4ae943ed8796134c26a85370ac60ffc2198f951f2e19440298685089229841f6932886e31bbc06b83cb03ca19647b3837109a6135429b856307fe10cc7ae8f5f0ca21a142b2860f1ec6245c423871d25121e443b7437183ca0dc232cc1e506e2196233ac8791251196632c86ef01ae134c29b83ff0a7240ca32cc6ef2ad607e232bd29502b624e442492888c1b0c1c11044d19ed2417c06b86130c621844013800b00123e840fc886f10ee21cc4728849124604040a8815d20b213447fa80590ac610cc2ed90410f221a1422486a289a3035c7d081f910ee2124080815d20b2056c80c815110de23940f283cb05aa402411b860d0722176c2b184d10a6e0fb41ff90348843112421046558ffa53041d9460dab3632a413b82d504990e5e318861100120e5c87c90fb218241a420dc6ef2a9207e21cbc41b07fe14dc06b83968c074c4c0fc441ba062035c29c8397a0ba3e7437781e509a60dc6acc892885671cdc3dd42838eaa539a13fc6130c2211cc1fe8207802610c2100c02b1eb5079e130814906b1057e06d82c305064a6209dc87503e5036611381f680ab15d499f403f9bf600fc02a873505e1015601f8dfb00aa1cd417740559bfe015401f84f11bf60364724813b1c8503666ff8055007e37ec135864500660f142788e0303ce06dc3f782e301b2399472f8e831d0a1a1c378929910de21dc43488c70c9e19641ed8e6f089a110473b8e7300c211cc21794b307f1036617184f101b238f4322803302b24a6206cc645006613c470181e71db63b7449495d510ee3b5446383db08ae11342208ed71da63b442ba92e708e610147664055807e13c46ff8dfb1c063b247268e6b00aa0bdc17e82ff1dc203641038f0f02be00bc6fd8ec901aa39341358e9d253221dc424810101fe0704439889310ea245c43780d10d0e0d8c6f98e0303ce0e5c1d383a10de20b0c38e929f06860d143cb820102ce3ac413f89f910b2089c9f482b2840f190c0afc2e31e290366735802f01b24a6431f8f0e81b33bb47648e6b01aa00bc278886f10ee2394424810101fe057c78382f101aa13c428d8f030df64a6a02ace032bae0354017836d1e2a015477681f301aa13c4437887701a2212416081010df6)))) (q (q (ReplayFast.packedGroup 6 0x48c10f5613836a033a066c1b50199584626d8546ac1f068c1df560d8676582e39a9518ac130cecb03c72f0ed15816162835cac0707b40f88316910b1f943ee8884ac0354fc3bc8369128a1e9aaffc5b72bfb4a441b48135294d57ee39a87689d071afc74155f9859a0d72afbc33b0e4a5462afac4df1e0503260a080c8abdf0cb410695eeabe7083419a9564abe300d408755ef85920c5aaf6c4db2bd7151c2a1812507f957a61e983cf0a8552360f883d30e1a18ba9d7c1a5275d0cc6198948d041a24b2af3c33725b1579619b83870775578e3ee87eb0e4a0cbc3b455e183de07b4a1255c98a9257242a155dfa5ea513498b55dd8b1e06b42a553d3a7a60592aedc235044e3eca231c5b307ae118aa2ac33b28a94e369c6812ea7034e0405c40af8036005405755d7858a4a4aae9c127063957461c29438a15716bc03a90aaa6a34d442f94c7f822e046463f55cd8346162aae4c12109d957161968244ab87411c11a8f98a57b200c95e88beab8317042c655b980660f6aacdd2730251564e25c938aab131cec326558581d206f2ab7c40b23fd4946928909121121104845556b880a40b2ab4c441126d559e819840b20b55596093831aaabf0cdc1e05557806607daaaac7370c99552e93380b8aa930714aa1c36b127d524e0639493019554ee3999518aa5723cc45a550f81ce13b2a83c137291652aa947d033080a409a211d28f084505ae47892f482d305a40ca816a85671f943ee82b2aa07145cac552e9a6864ba414954f187fa02a414954e7a95a012c3618ee4a9cb0d3417754c7808e0882642cb8719460c8c6425131845a3e1a83ad12b20ea110c8985423a84644ac2279074a95f334c2af8b86a95b012c10f54a19f0e08bc7ce430b808e0c2a907c6cb241d5256a509494a9471b0c25f54a18d9e1b3487c5495a1e61b2c878549383ba12faa42c7dd0fd61db2a38c6a103790c2e1858220a8cb3e4c2028f94a8bb11e402583fca8ab1f743f587330cfa1d9aa22c1b5018d50fe0ed92d8a86b039c277542d8fba1fac3b2542b89e2175aa13c14106b950960508292a24b243448d86d0a0e30a44362506fa0e24494224906ea0e3116c2209070a847113422a906ea467068c0d780c6a167487c9198443216550860ea8188a83711d4915540d8de20354161407b8202001403d540383aa031a724c0d51c91183630a8611060e183400a82d28f8707b43e14e9b89663a6a417c503105d4fee31f95c082bf1bec0af4c1f8056307a9f5d53929094fa6993952aa7cf1f94a6353e3854e50aa9f0c1cf27c51c6e31a871a8e2b18ec38a4c4d80623132304c2350c114ef62cb94e4a637128498d5399838e540a9c8c4ad28a94d8e40093e0a683073c9f34e7983a239e299bc02b03ed4cbe01781f6915300b445453258b3253c298bc09b287d4bde1be941aa5eb04e49fd52b3839e508a94fc49927214a6e0e893eaa52b205496c4ed382463b4a493c5b5124d08060198200a5230da4a87411586fe0452944c1c528494a0e0ec9464a4f3071ca1049539012490244ac3c512a507a60f488949253079449448bf900622fa936c5232a8549a60519316a4bf17ac92f4e698c8a144c7344e4b8a06392a8fad4fb046608e47ce51f180a247be3438256a1f715d421950c18eaa5282834c65b0cba1fd282cc1d72a0d3c2e2e38f0aa0830df47c4c25b0c1d3c5602f805b052d3c3e2f994a308e13c2e26c8f029e0f1ffc34d934129593c0e0a1858a9deb07642fd4eed8fd61f94387934c9dd701241fd4ee58cc60ff2770c7f30fd617b409285491dbb01140de4b4396863b7459b849b1b353b762588497165d3b5676a84b1095e128c59c4ed59daa2d742528b369dab12cc2538db69da7084c18d4ed18ab2157c5614bd38ab2157c5e94ecd812a127c2364ec99d76375c2ae8bee9d7715642af8be08ca70cbc19d821c8417194c1054eb19c06089c70249af8bde028c0de49ad935a26bc3174eaf838a073c0e58ab29d3b3a7422b844123e93a768f8844523dd3a6e04a8e9991763a1642080be9d071aec3174e7d8fca250a73cc2a7012612d4a5d92fa9cef200c93c4e73812a128435584709cdf077ca574e6b80ce15f42194e6980665622733c7dd0fca1ee2732c8050ec9397e2f594929cb71cd43b546db826206bc36d4e57838e0592726c1c5284d392e017882e9c931bc41604e458b2e2f42721c2ad017d193e3278c4e9c77192c29283e49be70354378926d2ad137c60f2892925ea22526f7c493196d37b632592449a8b00241f24d2981ae39a2626c50111512e2e66984971971299e0f4827b112929860e892688faf21843eb47158f361c52482c02b120924ee1ed947100f524e630883f88ad3525423745678ad2159c98e49278bd217ac2cf85ab1b6120be377882f251123ae06384c0903f207c46248a988860f6a44dcd831bb20a9468c488587261eea435c491093a2f3a434cbc509522f62431c7c70be51be615786f8909750243d24837806654ec1ed482fa6c61c72411c10b0319206618c831b0592085431746f38de617ca3ccd27d018d1e563f887df0dc51dbe1ca87be8df3200435581cf09421bde32c83b68de74e0c36c469f90020ec233ac9330da119669cc88b88caf16e4256807503861fe41b582af28065172327cc530b2e3132307c78d029a0d7a301c36b06d2) (ReplayFast.packedGroup 6 0x162ab95c5a30b5e373ab94c0670b06053a7dacce919e60d946094def806200cc85e4b8b97163ed42548deeae4f0a741558d169a1f0a7468757258dba032a647c137026a323ab91c0a1018d5c861b28d58ae3f199410e571d84b65ab2b82cbb50aaa35ba5f2c54d17c934c66988325177d5bfe699832517814e16b7f829d0556347a36bc7ff270a1b5aa50d4a12e095beeb7d8ca0ae372e1c5bc82a516e91a2634496e0ae330b141ad57178aa2331a892c7ff224a17ca838c66520e15b7e5bd8c97064631e27daccaf093a329a115d05b1f3e08ac7da55dba7561a2649996de80af015c3444f519ea208ac7b254a1abb65282b87cc6d19360a94660519785e65b6c1754887922e221a7d9c2f3060e0bc27c3c643232d08de11b8f9d1f0e08c47c74237ae1e08dc1148fb2ae1f5c3c8025715a5b610dc226903e8c6f18f431b913cae2718e431f864524395c4689b8441225d5c3e1158fa4a5db4bb4321864522f1414e8298f751efa13fc7c25053ae1e145c2809052ae1f40a42819020ae1b1bc438e570ba2f2143c8645709806a1474b3657059fb65c147c557079fb608dc7c5570584563e8ab81cfd5081a3f3ab80c2a1171d5bfe6c782a119f15bf66498365180d5bee66982a518dd5be607682f085671f943ee87bb05661c9c9a656f7adee128c2578a70adef29b42528aa88de71ffc37956f58932329a91fc72f1cc93b861fc8ee52dca5bd42bc8ee0881f4054805840f2021487e342914ca42b48fc90f84f7242948fe27a850b247d59de0f89676adeb3b94b72801509d95a8e38696a2ade720c40f956f1805e3dd2b77c63d22595bb63f287dd07225bae39787baadd33f6c2088fceac9310ec226916e9acf359cb2456d9adb212942578d728cb3200432c93acadcf16646d05649acb25922b72c7eb0cc657acb284d2b9a560c8c5d856e3826e166472b56e190020edab6fc8010dad4e0e9c186d4adbb35241918becadb7038408756d99aea128c6c756d792664eaab6ad66d0e1d2066196960310315b4e12e807f04e1359eb2c81cb038a2dba614cd6706ce0dac6144d679ace0d9463156d181da14cab67c25b2d9b05041be835ea7a71de409a93d2ad97096c1bf826ead931ddc09b85a50ae14f4e9e987a8ad8f096c1bb826ea5bb49e496e9414ad8b52cc2ec565f828e597ab4ed69d05e5137e26f85dca5ab0e5496a56c38b5a17cab59cad516595a5e345847508594e56b5982af2d2d4c8e2e287b8a40b07449ca4955a64648144aa845d08b2481ab60c5c3271125d64bc849112e94e5603a85af2729428620c90a0ad7f07bc13656bd9c6209c2b5dd483120d5ae60858190a76316dc9d85451914e514256acad515ae0da458b56b78d3654d2414c82928295ac60d285fca783170c9e0562dac5a35da56ac36706d62b52ad8d5b12d623602b5ac1cb03822b5ab59d6970546348ab58c2a31a2d5abe5928b4d054a2c0ab56c37706bd5aae17482eb0e52043ab42d68516595aa648c87a2ad0f5a1c5955677acee0092aa5d54b0be55a9e36693d4ad4b0a945684b239642123c59156a381da13b2b50c5c10f7158be1c1962ead035a04137569f8936129c6b5569d86ee5652b4dc2a7181d5a663f287eb06ee58e6162963906b95a5e6c982a719f95a561c782eaad2712d42558d749e1f1fec78756918022007c045568f834617fab46d58d07f95a2e1f9804ca5731f943ee92b8ad1334241518d74ad0b2c341528b5e9be309ec6f84b05ad165a245825683ad0a5a0ab45d68b054e0a8c6c3568789522c82b42d685055e5a1ab45ccf5055e3472b41d68316b95a2659382a516a95a166c782a31a3d38aeb428e2b157a0a9455b5687854e33e2b42cbc115960a8c5cc568396120a94594568180be022a00ec00f003a022aac6c0092b1959fe0439674acfb0e3c0828188abbb1f943f595dcacf70e4413b41e786ee0b140f35679849e09b2b3bc7f30fe20394ac25675871e09da130c26100d559cea7588b2ace320041d94d53986a354c1b48d90acdf0d9c612566d81c6043a180c117060159ae1528d14a1d3110c8745669854a34829dec69b2779597eb2f858eaccf1a6c9e45665acca1b3c3659048accb411c366905aacc7028c242566186822542b2fc58d09c21772b2ec09f0099596e3f2826b06ba5952b2cc1d3038e07345b34ed39da653dab2bd0150822402ab2ac68d04d1305660a8c34aca7075404380c6aca3198c1fc5445834a5112b21c6112c85593e00b80130012084c930804cac9b364c61b83691aa953d6af494f4ac97292c2478a4885a307c431782d127dd584e0d29612ac932efc0e08c34a91b1c0ca46564783de09c2b22c68d04e1305660a8c60ac87184c3624c15854a3052b20c5b90b4a36c2b1fc68b086158f602e805b037958ee02283fca8d7068ca355639835a0c62b1bc68b24555236a4685329af335e425184971ad535e66bc848f1ae558d652b8a490922292ab19c01b021d58c60d78360a483077492040cd834a0332414c8292a6958be19b83baac5b16946b8562b870e4c12b14c5cb1cdd589e2f3953ea9471ae4a51542786f20b34a1355f58b8e57d2a58c1ef03da07c4a58562586720f02a2ec66328b9588e32d8680ac43005c1fe561f83da090ab0ec4e30e1d586e30e86230d8958661c29304ac2f06942a35463859a518ab0ac319062e)) (q (ReplayFast.packedGroup 6 0x1f94bf94541835a06d473e858e884f26042468b59084e1fac3f2847d2a46151a213c48d16b20fc41e789812fae17845f481b51286109c2bd97ef001e26cc467852d0aba2a32213c48d16b22fa42a085df036e1fd44c081b51286109c09083f3079e585c01285df036e1fd4246880d27f23b52b0bc80d2ded2fa63a4854696b706bc23f858e96b315142a181b50fd612224c0cb5b17d217845ad85e30bca376c4c097d70e92151cb0b80f10a6617842f1848d1b6249f425380cd16b1585ebeb97cd07c637f25f4c5e30bc22fa25adcb5b1b8f17942f18dc7102637742528da89b8f178c2f2848d2716371aa05c1030e92585a5adc48d13022d6c2a381a502054b16a0583b296b712343ed938b0fd6178c5ad4f0da8b20eca5adc6e716b5371e5a884a71b512d06404979493035fdc407898094d7104c7864981afee371c24683d32fae178c2ef85e527161bac5ad81a916821adc3828943091226042538da914d64b124c0c5df0e0a0f4c2f185e513022d44962c53d07e24b143fa4b418bce178c6cc84a716812d6ebfd8b5b094a2cd2bfdc4a7096636cabfcc80f27153c362068f0c9b8f12340d386eb1026371c2f385e3094a12cc6cc80a31669371e2f385e31b8e36cc05184a716b55fde2f185e12fae12346d884a716b2103470a927d01952fa66e7855d17d151f624184850fca51f2a47c5870b121f94a4753f1829a4fc2bfac985094e29b2bf9c94301462d4c2538daaad1f17942f085e71b861adc6f084a51b55570640485c12d1e5702bf8d5dd09055fbe3c287890c5d3a9e35b89429d2f3a9c74b827b1d811ba640697b50dd15fb601c83e4afd7179c2f285e11b56370c25284a71bc249a45a957e9894e2d1abf3cdb1094a379abf2c7eb08fa152a010c00f0042043ab19c00b2c65197632e874d0c5d5f8e01b806101155f861f18530afbf203c2fc57dd8a1e37f2bedc50f1cfd5666acc84ceafb309e4ac857d7af9a19242098e3291fb107447e85baafab2034bc957d3901e5e4abe8c015021d5f3e2e18ef4883f179c2f1841ea67f147499f40558a3a01522ddc5e30bc216ea267c5e30bca1bbc26757cd881a38529b0c5e30bca13fc3779361126d16ee3cd85baa6c34d84267441d8bce178c342841c883f014c20f57cb89e20f82be4c15d0b795f1e20f88fd923e23f2be2c8130bf15f0e40583ba81b3191406c57c18b620dac94d57bf8ffe17ca95ec1d325795ef61d2874b0fe95eee39e87eb060a5ee60fd82988ca30aa4400978080d301a432857b78976028493a97b380965ecabdac67b0cee18ba924d24904455ece33583fcaf631d442a457af880a3f42a40c77b02724bd4a40834aa91304d4a0a94892a613f9e7f384051fc9529e09a94a7282951c6a389274af5b004c05297ab844249d28bfd19122fe112483f47058e121c143fa57a9908e197cb1d804b24e95e9e3308220af4b1bfc37e87f4af470aa40e7849b017d5e86082810926b95e7e40692a8a6f7026c9bd56e386d65b8abcec813097a4aa2bcdc7470e8a18babccc4b3100223e44219528af2f0cec126505990224162bc7c1cf2f1d5e562e585f8af271d243b25791839e0aa4bc7d511017d5e3615796e0af1712dc35b88130dd15e2664582ab1ab55e1e3968e64af0b14fc02483feaf071d242a457818d5a024ca254c718c36188c638577f8c221854af595c918e313b400a83fc95c32b846388af50546328abbed1930a0a45e2b57d5b12d5d5dee1fc96512ef3199c3fa4ae1aef20abc1528ae0aef331a41538ae6aeef080c14c86c32ca15dd640785fcaee707b414d5771839e576abb7c04507f55db60e783b4aed7073c4008e9b07695da6a8880bcac431884b1057678c3a58eabb2c2f305d21c0c1695763894254f2bb0c1a7035e021ca10967d0212545abafc68f08595d7615586ab09321b62badc5d10f815d667ec84451fa55d5e3f287d90dc55d563ec87e30ec95d4e39793d987221f023d7c7e30f5e39921d8c67b0cee4b7a081c80f0dd503f640093d907610006081800101f95d4632f8680ab2f565c0f9574f88321aac3fc869b0b421ddc3688931116223842b9819b08dd2fce5f98c07054a2fe2ba6c0d701aa468aba5c36717ed50061e79400ae930c9c1908ba4ae8f2fe465283691911354e1b38c64985330a46a957458ffe1fec6c957439bce37ac2d28c60adf74e14b7d57418ce61b52725c6431c954e461539390a0e31a3483846378c8a18dab84c1832e115ad60e496b4ac231d34b0855c18f025702af2c80b2bc957be3a795eeabe71d2caf954638f1a518a9fac6b127e95bae31f9336abeb1e14afa54278f0e509aab2c7552ac952b633594aca8371a2ca0d45678bc6159aa34c5e328d115a62f3856882a717bc0a9544b8966512a089c1170225539e3f287dd2dd5199633294e6ae7f11e4772573d85560a9463554018cc618ba853d40103f1425684a908da14e113422a843b21254226b9e908d089a1154844508da11a116c8e6573da3c647542279090ae77196c3248680ae7315e40a7570bae16142c28690ceae6f08f443f88b6a49b49345fd57339aea356c1b28c44a49b322c1b28c96a14f429c21e844f240d429e84d8437214d3726b99924d1b92125c6ce573580ca0d4c074814eae6749346e48db6ae631294669572f853a34226e4d24d0946123c6e4572d835a) (q (ReplayFast.packedGroup 6 0xf828d7d1b9235e43ec8db57f7889211741b84fe98aea13b21b8c3df07c2184c7f78fe900160dc487d8feca74f4e9c05d54518b725fcc42c945104dd4eb61b293acafeb0c8c1528688afe704d41b48166aa0f1694a8357f1afe22bdc1578ca4afe30aac1568b2ca97f15d49365441a97e39322f6c5ed288152fea5f8858afd712ec35257e98e0e0b4a0cbc4190ef604e497a857311ee065c46f846ea7330ddc136473f914e16c43bc8135282a0da4a9f953525864e6439f874125814ef6036967481830ddc7c440bb8176065c06050cf873a045c4164bd789524ef2435c5090a0e433a434c86917da2f342498bd690d321ac43457e7835a0d7212ac7fd026e169412a5491812a5d8aa2fc595083215ca739c095292239ca2b9c5f328be15caa61c365275a04d4a6157e586725e52bebc8112c5d5f361c197c390220ce41dd5795902a0eeabb9c49f24f157e63c395f8a40b12ac902573d87165f0ab5bc7f92d6d5cbe40a943e87730cac1dc56f78142509414b81bd0d82531a9c1c4b527064beaa87c0ad0e0a543ab47c2291f95585e397876aab371d2c3b655858aee139a84dca49148e00924d3c9a713460092229c45308a2426aa4ec38f0dd12d2614e8b48a91f19fc372548b8cf219f4317547f8fc60d72a3ed59b03795026a048c9719e20a846ba5409ae7a5cbc6584b5b889a2d6a9f9c44f08b644da857c4f50a1642ba418c02b253220c403b532d871e09ca989c1ef2ee5450633f880d066a1db285bc3a5023e5614858c74b06313c469a686e29d2f0da46a64b5b87aa49c4227844b21612d660e581cf15912d2619081fd22812ab634386a2906730f46d385b11b4503fe41980fe954b17b42f78426954700ac0204a9982a213c40804a8d89525efa26ac6ef09a929ae0198031216d26ce01b808a828f051c0774981a95a02b4bd9497b828607642e1818c9287167ca3f46ff8e92150a37ec7310e4618ba374c1d5010e063a370d7612659177e16e9292884f197c1fc4059af9a109c02c847d8a4a55ca02cc48d2fbe01620a5c14b2c2d0166be685df0bc211f42f397d70bca370c2f18dc5084e123426c8525168649f40668059293a52ca2efd573084d11fea4587a688fb5f5c23e87db0dd257a424685df0dc211fc3ee968f0dfa5bdc31784251286028c76a46fd901a11f2374c5e50bbe178423e8dab101a2602370c47d101e11f42f185e1101a5f9a2efc80f08f911fe213872908fd1506a0483b4890301d412a447f88fa109cab987e10fba1f642ef927f14d511f6213848d136625ec5a4847f0e021bf423e84810a82151a240c4270bc617843918dce88fb109c23f87011692177c24697f308fa2d6223fd7d7091a2d2424086e908fe25ec4d984270bbe17843708a8d0a4a5f32374c3d307a20f3cbf846e19d065a3c37497ef0c5e10944a181b916b61fd2240c47f169225ec4d984270bc6177c2f0848d154a373c551851b16b20fc4beb8e830c5e1d242a381b5036e250c34787f488ff25ec2f185e1091a5fdc5a4897b1366109c2f0848d08fe523ca3e83d30e02136429e83f1151a120437089428903109c35d94012ffa2a6223fcb4912f626cc21385df0bc21bfc0d781b9090211fcbd286e10fc6162c26c8a8d2ffe368a37fc425169225ec21385e1091a5fec78886ff0f024c4c0f781ed14da5bdcbfa8aad273a283499689d30b723a5a989c3d1084e5e543174f118bbe109c5a493f3091a5fec21283d112f626cc2f097e50c5e192c9898f111b455f964bd89b30bc24c4c54653f38e02162c0d681b12fca5e92989cb490bbe13642c581ad03625f94bf54dc7afde18bc212858c9693109c4d9897b0bca178439a8dca968f54cc01780d5262526062528de092f74fcc4bd89810b7e371a4c0c97b13661794246898127162d1a4c0c5e5136625ec6cf80b12fd125ee24686eb034e5fec0d4897b27e626cc21385df094e12cc5a498072ae629945318da514d61adc3238980b00f4fcc4bd8b49094e26cc2f18da09693109c2468b4892f74fcc213848d12f62d2628d940a92f726cc21385e30bbe1234375938b034a069c0d48b492f2a25eac02c5e5187d600e0a6878d06b95ffe1e88427091a5ffc3744b5b8fc614f45ad46e1814606e40da85df091a1fd4c0183cf07e2109c2f0848d2fea5fbc32386e11da9600e2a58581090524864909296b0035b746c757ff8c963c467888f09089a3d0aa43c5b7290e4ec2788c44b08a23c42bfec64b07ca003c31757fb8d7e0fc424457f79b62129493d8de6afe75e9438097f293675f5c27889b2afe71bf40db8546afd71d243fa57958c962a663238a6a92f725f44bd968f13021fac74184e389c6151a4c0d7ef0fea250c3a684250c5d109e213848d2f2a26042fc85bf15315f6e26c8530af2b203c213568f8c3a18841f886e8ac2f051c01255238a0e5f6a213c4270812386a73ec4e32a45109e73e8426aa471d34af54e7d8826197c7194427884e5f5c73e83fc8dd33a0c2418489084a06d4bd8862e884f1ba4213898109b22a66beb89b387be5f32374c5e50bc22a6421383d3091a5fac6d59523094a186c30e86bf0dd23782213c9810bca1784246842715362a644d984252fd636ac23e84a51bc2548c30e86e8aa475f5c1ff8e7d8012233cbe649b3884e260424689b30b1e06bcb478942936712342f285e1084e) (ReplayFast.packedGroup 6 0xf449e295c11386022c5298075214128de2e1856c9447295c2a984fb14a1281e4988841017527361b495348dd301d453045138d860f3c1e880ad091513f60d681a5031913ee3a495e8890b121401183cd002260f4087851309f6408c2808f7e89f713f427d8f748a270f341e98f7d209a144c810456d8286526a242c9cd090a0f341e8895514c912162b681431516050451b81af02621ba45478485149e281c043897c940f200c0e9877b140e29dc24f945f14c9281e1e783d109161b0c35b8a071526209c5324485a87215b40d786e9151e050c54583cf07a2288c2428a772a162992511ca930ada06bc043897d0dd22a3c0a08a3702862a2c1e783d114ca1314413986a8dd3021c2b6806d028228dc0d7897d260a293c374848d2476288c4d546e98dd20f3c1e893c52826121454a8a9314ee0d9cbb1523b8262073c0a08a37073606bc37481431516178c036944f055e60f454946e9879e0f44049809530d915b6c398a8f0ada4c14527456d94ca526c545986f30e62a3cc3b8a950ffa26ac0e58399144601b42f183d107a61684374897d307a2a4c34d84ad055e4f8c91d9231140e15b420c944f14ee1b0cc3a5877b0e620745474a23879e0f4c08b8119144561d61e783d1011a122c53b841914c961ce4d5949b0c520f3c2aa8a890e925722923c0ad248d61be92a818f03b226acc378a8eb0e30b14858586f879e0f4c2aa85451511288e5118283151161b653b986ba48e281ac34c3330775619e308861d0cee3c42c32c13d020a0632c31c4a90d361b5ac30c38306565e52a72c3670ef21b6a83ad4e505e541be83790749303260414b585f8b6e310ac2ed41529825522487c585029e0e54487585b865e575ac2cc4af25b9615e2af8bc2b0ab157c5f858538abe2dc2c28c55f16c1613e36692dcb09b00340058175029d6086c108cb0b0970abc65058498abe2dea772d4991dca0a62c23c7f50b0260fab62d6c50bb9611616e8276b0870da441458418e661daaae9d5d319e20a7c590583f8e0a13b2c12d82515d160f64099388863b0b1418e4261829209827a3cf4708b63952c1dc3672a6960e622d84431e514f262d881c7279160de407876cb06b157cb7d434f8d220d3c13458338822384ac18c5770f1d60be637855f16e960b62d685a7198560ae5c998298abe3452c13c9ef13b60a944f05825992e0a8c6355823ab3e0efac10c6c72e9e0abc57442d1862e0c6c16880cca41b483415682ab1579607e5af82a91b254e6612d9398b03b0aac592581b8552363ac0cc38f0321483e9078b86b02f1d2ca8d5815900a1db2b26c7fb0b6220a2a4ac7330c9935a628694949aa70b8413b4c2bac9a354c615836b1ad1354e1b28d529deb060c77a581385560aa459c574f96425d3c64b426784ce1af49d2581195ba0a8c60b580f871e0bc2c06c1371b65602e40793c2ae27097c137521d8ab63782907cacb05522f02906cab516f20abc5c3512b89ba44a60908be88e571c042764637ae2618dc895863322511c86390872b0c5d1b3e90686cf241d483690686cd243960269008298afff2d34bff8cc0b00f526435257ff85523602bfec2ad055e326abfbc4dd0a655a263f28294a3af473c27b91d6a1d743ac28390e688035a2459c420b8cce1d24200400384f61a1c105800304ad5c9eb938cf305423602b2fd65f053e0a74592565f99e60aa458154a98bba17642ba8532a657597c2ec51ab8c4646aa4a0c94129524caabafca59055a25c2ba7c2ad1ae9574e154829d15fd567e0d38298a9530a7c14e8b2aa6572c2c1548cfaa3870e1499551c1810258ca8dec27700be09ba5dcd7cd1771015e02b926f03d146ee40787490ed946e605082989037206c1f051b789265d3a8dac4b724f546ce4079592a36312b4a5446d38f4624ac36951af8eaa574a8d5c25f257d4466347857b0865445e23997b2a22b19ecbcd50d780d24df4217406380c611dc21750d58d4a09c27f6c539233d3dbe2bd975e983f13dc8d2437184424ccc021829680e3116c7f2845d089201c460f83711ede0f8c29386492381307e205807108aa112422e8c1f1fda034c8dc957b21ad3fb6869957b2355307e8d9957b21a9034e13f8473119e0024005959f07f901c622e844908aa5fdc038800b1fda034c2788029119e192c88a8c1f04fe46ec26a9116983f13c460f84d522254456014980881a7233c0698519235246dc13f91b081a7034c8dc4fed9f1a4454bfb8fed0a3201c400584f10052102c26a926b23794456bfb8fed0a4a3fd27f7c64b119d3fb622e8fee983f46ac29291ac879711cc1fe4071afee117403886131fde146429283cb1fd901c6bfb845d00e23fbc28c8fec87bb01d4000407188ba3fbcbfb852500e20f2e00388ce80e31154224864b0c9201c48da91bb238609fcc034071afee192422a844908ba01c48d783cb0a32470420580d2879719248d891bd04fe5ffa069d1b304fe46aa038c3cd2fee0f7430c80d3004a00f432484f108aa11240389115222e09fc88c407181ae0f2c01481e51252307c038886e81a75fdc324864b0c2213c4014844908ba5ff406991b1301344548da84d58dde0102069c01501a603c42198563028e04841ff911909aa470cc03c40b2359446688c840b22251356494886f11ca13548de97ff881646a2bfec51909c210cc8d957fb801a))))) (q (q (q (ReplayFast.packedGroup 6 0x75e316838d03ae2642316c3871016006430f83bf2bca069cbd541d78ef61644289838710160efcaf281d6870b0a0c08a816b0ef616441c287f710160e1c31683310a260cacc3081d707791fde4b58331065661843fb905913ad1fde28987f720b2272a3fbc7f711a6470c4de48d3839220fa3fbc7f70ff24cc44ec483f855a0254355944a83af07240eb81df139626f44ea89d7012a234c3ff883f0be525ae82c89c0870b26641418991070a0452456c30d044118b61c689c0850704540b5877b0b2218b44568979079e0f4cb12896b145a2abc1418555154125ae1c18513130e0da44b58a21066261844f48a83055a3f324b5c987026a0e6cb1283830386179c04a898f145225ac1989861104a27b455588390942390a4c7c1c3093e49e496e8909049e4b84139898b80da5fca4c3d6252832070c2898a35143228fc04a833130c2127c4ef8a43107e49e24bcc8ad28321dec0e185910a26006430f83d107a60bd41ce8117070658944bc8987146a28fc2f38095093e49e44838825026204dc51d858f0fb21f94b1783bf0442567a4c3c5910a26261c2af8a7e930f04d408b839d0386179c04a88250342216445597f3282a01b4b3c49798706070c5438a45155e179c04a8135219e244c97d97e5156122b63bd8513115a02544d448ad8a2625e4a0c877b0386164445689b91332266c3bc8369026a0e0cb12986106560eec4da89b70fb65aec97d48ad8a2625e4a0c88ad026a266a4bcc5e7135122b628988ad122626a44dc96252ee626d2456c39d05ea50640e186290032185c312861f079e0f4c456882d022204744bc82211372266c4d694150a96093c3f5829493070f3c1e9854492f318a430b86250c3e0f3c1e989ad0a961f6cb1749759eb625be2028f5c92c3499c97d462d822a202c1c5973d077e069c4b0927526da0904195862c92c3054400f8011011604544b0816a92d70f3c1e98117023228a41418a9a92c35064b15877b0b22144c1e683d1098a42540e180230032007c00883cf07a629cc52f8a6f1462269c2f3809525f604d42aa891314d2433c1418a1c8ef71decb1289868ef7006430f905912c21dec4c5881526da25ac4c7973d071650dc0d3927504820ccc110496b92d650644b792dd049e4dfc1c181a7286d25ae28989748ef741644b081c70a2625e42c886ab0ffe12742f992bb1022144c4bc85e7079e0f4ca0c896f07361dec48a873d070661a41df896b034a1d0c2a5897e8ef70f441e987710ef21dec4c7898310160e2cb07858e8773068c1de438583ae0e141dc416b822a05ac737898712ba156c4ad897c82d7045482c816a938f48d49058441245105ae08a801f0022022c0b5495b879a0f4c46bc7350a59234e24f84b515051e5e1e883d32936161c0d787e5052d15b61b4964c87870f441e9879682d7144c1e683d112aa297c4e383c314e61284a0c84cd146229d40b58e6f14dd05ae2f885b102d50f0e1e683d112aa256c1e186c72c4a20549548a6f091a506451884cd0d5e29d2266c38b04ed05ae1b484c5070647e208ac16b0d720452242d3bf289a24ba0b5c513149625cc1e883d31492121451793f114a610640b586db00ea270c1be819682d7144c525811502d6295c2428a2f0ada29241e983d127e2294c20c801f079a00441e7808b27ba1734b6781b5149e1f8c2a58a51099a0f5c90146db879a0f3c1e8909f080a424a2b6ca4911ae007c008983d011512160b58a57022a15b436d8a5d11a6270c4098395255e121246bc3cd07a22552469ca49003e0f3400883d102a2022c4aa46db8ada05ac52b89730a26292c5248115003e00441e88779307a270c04581c300ea16e41b48469214a216420c88a70db6526c529456d82d6295c4b98513149629244318a5d0ada07244cf486392e6292400f83cd00220f442e785c10b96270c0458a53149e01d420c83d7212515b62c885131496125404a856d138601d442ec46910ba499405c456d8b220e6c2898a4b092a02542f383cf07a628dc529841925ea04e447b88fb105a237c088846d0a8a2a4a234c0752fe505ae4318513149605ac23485f112e6292424a83cf098240b20b5c56d0b2225cc2898a4b149212540e888d314ba1fec2f9890707a60f440b58a5327e228bc04a85e71e1e54fc46b8a9387d22942547c80d26d9235e39e95e891a705ac52985eb0ada04541d388070f0217143fa8a4f0e921534528486382d6294c2b6859112e607442898a4b1492125404a801f00220f441e9886311a6117c54787fb11ad2a3e4b985131496292424a856d0b2202540e888d32a95235e52e925f0b8a022c52784f52145234e2898a490be20f341e8806d151d218e46988d711b62434431846e82d7144c52485f1079a0f440b58a8f898242520b5c97303a217c42898a4b1492125408a801f0022022c0b584c1255115b62f88513149613042b6416b8b2a144c52587f70fb217ccb67890702d628ba2b6c9731492125400f801107a2542c529856d1386022c8554a61858a0baa0cbc25b04d9045652d89730a26292c35584a1012a0f341e88a4914c2295c26281d10ffe2a3c08a8a5d0b5a4254036954a822b144c52583d324be04545298a2f0b2a065a547c7ff12e6074452484a1012a270c2d780752a95298652489731496296c25084c314c2297434d904894c329244b9801f0022) (ReplayFast.packedGroup 6 0x14e491149218b8a2a5c09b859100ea12ac95280f10e724d2247bc5132b261e5c504897f27222a7a479c72f021e414a471d0af212e13dc84e48df80e2421a269c4d304ed23762ab89b491a7560cbb6485b873251a445d92888ae7154c2b7c6290c2e189430f855f135914ee54f889712fd11ae09b81c710b618a401180190c2e007c312861f002226b44d38419092214ec4cb8115100617cc2b989070f9a236c478846b0a7215ba29dc419073e4c5c358809b11ba15a4479853b0add216e0e381370bc60f341e9855514d21cb4248853301e2216c08a816b14120ce498b809b302e238c8678a2490b7124420c81c7026e200c2f992a5120e216c03a88db147225fca1e96ed27be282244cc419262922163a5876890bb0f441e99355108a28e49f88a96908b071409b816489ab1ddc3fe87a689a70f341e784d3108a0b6c26a91a5080a46b226ac4d3108a217444284fb05b60f341e988992222420c8d1802b09a922661e78899080a42142218a6891330f341e783d1234210148d3488585b622141e783d107a610148d39113235242148d686450dde4d9c4544885879a0f3c1e98fed23452116269884490c753049484845a69221744d5885d09f6155c54444d390ba0b9c17182dd079a0f4c43188850a722264888908321a24664015974d1a5204b442288e509a6181c940823322bd22664318405110b0f341e783d1234e467c88990d3210a466c5358645189a4c3c6944863879a0f3c1e991a3080a46a242ec3d310ba13d4286886305ce0b7486c486390ba142c27a83cd07a6414c16d91be90bb0f341e9885d20a60b6c1e683d3183e468a42ec3cd07a60b9c16e90d109f2468a41bc1b30fe920a63229556904f1d2c18b47f781b60d04161889926311dee0a083588db707a422088831241135e2f285e309ad18b632288368bff204497c45cfadda4e921ddc8110775119e1628317062a1f8cbf343ef8e9645021e1c7e30fb21da21c2c8052c0d0a0e1c1979483af1f8c3dd416b9446075c52e877b03ae29741418a5702d6007c008881d01150a0e0eb8a5d05060f0c529816b00da04542338a5b13f625cc0118019003e004473c859521350a0e0b5806d08ce296c4b9811513f616441418e7914ad05ae4b981d714ba05ac52b838507de173c2ff43ef822a119c4b383cd07a20fba1c2c1d714ba05ac52b838514a60454233896707a20f4c31690790aca41f21f7c3ef149118b60b58a5705060454233896720fd0a0e0eb8a5d070a294c2f1811508ce259c52d89fb12e6024c1cf85910b9e172c52489c3149e12b40e18137017a513c41c883b0506223447892e114a24c0c0b38957023a093c1b18a2f2e32286a0b5c46714b625cc08a89fb02d6164473c897303ae29741e9862d14a6497c2ff462d92e618b42b1811513f6119c52d89730b224bec483888d2606093c2f881d714ba29242ea8827289228ba316c1d714ba17442ffca4900ea270a233ca2308ce075c52e879710c6292a233c16b03ae29744b9801f0022022c1ca8467149e1744241c7390f81119e0eb8a5d022a27ec1e683d32ea61cbc0c188852a6e278c14f918c83af288c0eb89c308ce173431644679492075c4e18467307a296c34d816b00da12340eb89c3146e294c2d0811513f60f44918841914961e5c25c8a5b12e6259c3fc8a072361119e0eb89c3146e294c52485a103b20f3c1e885ff28261f7452d84830d36489c525923508ce48c2141c1111305075e1e781d70db61fdc141926914b51fde52b81c70ff629242dc811513f60f441e98a4b2c6a17cc483890911b64b8448c9317287a294c9f88a2f2fe611244e646db83ae295c0e387fb149216e40a88791003e0f3400883d107a625cc04584ab12aa17cc2ec890927e24b842348a2e8507075c52b81c70ff629242dc81510f2204544fd83cd079e0f441e986ad0d3612a45469125121224644e68a2f27e2176491384072431075e524811513f60f3c1e883d303ae0da451793f10db6292c3cb8a5b27220a0c4b946db94a629242dc811513f6119420c931511ee237cb25931683af29240a8801f079a00441e881d714b61b6c84a952701151b6e08a89fb0f2e292c04d8a490b72054400f801107a20f4c24684bd12e6022c0e180750db6106452993f110ba28ba3cbc3cf07a21adc25b848283af04544fd83cf07a24e444b981d714960a0e25c966283af04544fd869b0d5a1fe42dc83d107a64f5c2498a5327e228bcb5b894d1296238448d93f508161b4208ac3cd079e0f441e98513022a0a0c3fb95011496270c52e81d714b61fe44b588d3145e1de452485b90d364f5c249882914a64f241278a570f2e4e942df95dd149e29441eb83e923fd234e4b587f7022a0a0ca808a5d03ae296c2898a4b1386008c00c801f00220f441e993f111a6294a4b5c11505061fdca808a5d13860da4b638a2e91a74f5c84d47f7822a540451181150ef720240ee85fd0b9618b6527855d133d0e162e083c285070454a808283010e05ac2e78a2285070454a80828314a629740eb8a5b0a26292c1e683cf07a2292434d8419236e488c2039206850704540eb93cb0a2628dc25f41d7822a5404bce8a2282d70f341e889551491045608a816b05060e140eb96252ba227542af899083af0bd40eb877b0a2618b482c89cb13b2275c3fc97d711a626f2316d0591321)) (q (ReplayFast.packedGroup 6 0xe3c4d541e383c608144df89b5040a26fc23f81e3072a07c417889950216156c502420583c60d6c4f9847f135a27dc508880103e2071409a836507220bc417580f1063e0ecc45d885f04090aee3c087bc83c7285c4d689f70ef626fc1b581c508fe07c44db95431176217c0f182f101e20aec4f989791416169442242bb935a27dc1b581c5026a08160b0806d2d7d078e50b877b137e26dc23f8a1106ee27cc4b2899503c60cbc4f841e3935a27dc0e295431166229ca0a92910ef204d445a89191176217c45b88a106d620044ac81e305760af408b894f01ee269c0b387a9258601448f892c111121d0441082050609253e4d689f7038a550c45d885f129d25964d689f7038a550c45d885f03e20bbc078894f934e4d523bdc47f03e21dec18f96948ef7285c3bd89f30ef226b44fb836708fe284440081f1071e26c4178810b132a28140e5893f116a24643d485b313fd11fe4d689f70e5e285c23f836b06ce26fc3bd89f288ff28443978a170e2226b44fb880103de11fc4df877b071e27cc4d887790f4a253c45e89b7127e073c4b2808704d926de4d689f703e207b418f89950646209c4f8447f94221cbc50b8711135a27dc40081c5136e282c09b85a50eee11fa4dbc9ad13ee0714508872f142e1c44400897913e604d43bc89a708ff26dc23f49b98b4a13523bdc1f103de0df43bd49b780da591a4dac81d141926c634d89fe935b0e0c4d5c1ef04dd26a60e4812e934f16e44ff499b83824e34011437b838e16c448987fb0be6253c0f8836b133622ec42f837b01e20bbc38884d50f4e282c3bc897913e5266e1b581f1133627cc4bc8a0b09aa1c444cfc37705d5266e9449549091a07c40f689cd0d9a2844372867f104e276c19089f092f305344bc437b86d616c40e380232dc6395c4f98a0b026225e21adc1f103de0dec1ad499983ba254a3d6c7ad09ea13e486d47ada1be14348e747ab8f5a1f143d543b9838216c409695fc86bb1f8c3ed837307720d72370c0110dc1265e19b91c29323060c4c7c06127c9261e43590cc92ff25fc206956a930700443c3878b2f6925fe80d8409203d25f628584f7242513ce283850509e6485a2cfc59f0b6e16ac6f4497983e207bc3c683609283250457049678b1e16243c085dc92b741e48b7845b2301255ebff97fd303a2bb2495d74f3026608237bc8010ded23e6906920e91ef12b42498ac091e70044391873127d1237674d978c90bb074425a93e28c531ab43144817ad1e3e8a3dbc8f927fe252227fc6ef09fe01023cbc66f1cb518a60fd828a8c4b1d2c18d461f83f6119a30bc78306fe4d1a2b9c7e30f7915beb7686e68a9742cc85492090892427229dce9d23ee47cc21f91fa8a731fac2a54513adda46e227dd6ed0dc511b635b86e287a70754043972287a30ddc16282e8879b19cc25792d086f30ab4a25416b841a571208ac379292d008e1b49352803f5aa4484401189f6004200cc2ab1ced004600c8573003e2a6ca89801912b6007c4e786250c3e185c31489ad0032008c1e6801107a62a2408780f921ea439c27990e4803f00644ad8956803313ec08a8553003213ec46e8114803300641e89527003e05ac236401f803e00442e6808a88db13ec47b811482d713ec08a854f07a2549c4098797003201b400f8011011605440c3817d0b9a28dc9e194370a7221744be848d02d6106404a83e9039e4e0423643d189f6144c08a43cf8a66176a08ac56f02d604541c5856f02d6045440589790032007c00892f9011504564bc81150ade05ac00c806d079e1edc058853b15362a843fd89cf038e16441e883d314d2176434d93f127aa28e23dbc9792d2200621e7c56f070605aa08ac9790ade0454504816b0032164400f80110c02205c534808b091a549ca6792f9153e2a841b183750ff21a6c3568a39079e54d449586d08adf18a430b86250c3e26b42b7896712fd15be01183cd00220f4c3db8aa10ade2a6c2e588f315111ede312861f0c2e18a44d687b70abe2a6a3dbc9cf06d61ff4312861f0c2e18a44d681cb00321edc4bfc55d15111ede4e7806d003e00442df8a6901162a5ca9387b72a0d25ae8eb850b09ea47a23fbc6fb0fed257625f84c91297028c245446b8ffa5e3a00cc94b08d6006446e494b8aa611aa490c3e927e923ee40082a50db1006600c846a91ef153c53243cf879a0f3c208956e90bb29dc2e689ca8a7327442e6894a80330f3c1e885130f2e549c4ab85cd0b7e00642ab8991136226a44ae83e9083201d484f4513901e255c2e685cb0b7e00642ab89b7132226e44d8869b0a7210644d485132b26265c9c8895c8033008c00c801f0022155c4d3446b89f611ac4b547b78d362a7a235c46b0f6e2a841b185910ade2a6c2e6880f0b7e273c5348a9711ee04dc53c841927ae4c5454f88fb2a4e2184a98897e8f6f0d8c2c883cd07a20f4c3db85d10b96171429989cf15362a5c53480f1038e04dc846935110060e1c0b544d381e20ba2235c967139e134c2c883cf07a2260c0b5885d1542172c2e28a9b152e29a4235880314f224844bf80a32dda122a42ec2b906d60f341e987350a660bac078831f10ba5164aa449838ade4c1454d497992ce25aa4b9c81126c925ae54486290c2e189430f855d1359259e08587352691255e2ab854f1355252e2a78a8a8a730f3c1e883d3245a) (q (ReplayFast.packedGroup 6 0x2d941b38b6686bb0b8c2ef432b941228f215ec32b06ba58e418c87d905792a9e40882bd21612a862ac855d17992a7e2d692bc953b1ccc392862e8dc30e3c3704a9b85460aa46374937a95a430240fc65b0c9259441fe96111a891446320851108ae1e6c40f893694fb12d453e4a978e220bba54ac45d22ed2a4e2558a8b8b5a4e6a544c7490ed12a1ebc987d91e152a160f682470ec2090a541c1d101792a0634d868894ff203ca924469838616e42344a7d854e07440498e9894f70e444d54a798d5a1bda53bc0491db929d603a92d694e705343c683772c0929be2d68a8c94d710cc34787be94d31d2c1c24a658156009252fc089010227ca52bca572a35297609b935b14b754acaa44a57af0e1cb473392ee94ab52b424397b294a712d40e8933a8e371c6caa381f494a319ec4c18a33029d293e3c087ba94971fe434d94aa94931fac3ee8766948b147499c41e583ca565a521c5bf0bfa0694a594a418b5a618a0c8c39503211c8633081ed0c8e1d7493f97a50d2218ba331c6632ef100460088720947f0044c334a3d8022527a51dc011222928e600891aa946f0044a4546fd80221bf251ac0111b8d28ce00897ee8cbb004432e4a3180223c420a5c011029504fe008813e945f0044bb043b180220ec2516c0112f3528ae00897a0945300449fb4a2580225ed2511c0112ced0ace00882b29033004440c4a218022593a50fc0111da528760088e82943700447764a1980224faa50bc0112a2d284600893e8941b0044a7b4a0b80224ad2504c011264d281e00893ee940b00449a64a0380224afa3e1c0110f8527fe00892f293f7004496f49f7802249824f9c01124c5009600880248c5f004431749f18b8639ba4f7c7090aee13ba302c79b0c0927b6148827093d300bc4f1c6f100810a1606a86f10509277e0f881ed065e209a4edc749013120de0d8883683d718540f544bd855e12f21bdc7fd06f526e61b589b892fb141c4be48998b4222624ecc7fd307523ee35688fa867b0cf4c1349d786fe50a212ac36b04a927562468b5a93a3089cb4749cf8c3a39f24e5c7812645036601980d88ca3073c32849c9812a5e8a4e1c05f2cb5253e3a6894e93830cbcc3849bf902261a24dec7092b0926de7588dfe936b074c5ac49b1839e5e32401c8032e8926b602c8eb8934f0164780499580b2388a4c6c0591e65262602c8e8e930b016479a497980b23c7a4b8c0591e6125b6008827901924d724b4c6631dc125961b493d292c7071c9a841eb8c3a5232089c1eb0225257e1ea971492b307049d8494f8c3a57b245fc5ad1e0d21762da972a8e8704f4b3e45678e8a57da24ed37d25d111c640b8f8a88df0b8c4d543bd8ffe21721a4c7492f0d0d1619d82ea868718643108680867b032414e82a114b10bfe404942e85fb112c8f942f990264aba168d4bb0be50af60d283bc83c70cf41dd411d91c24fd2064c1e303da07bca1280c903c60b4415e8959098903260f183430192578424e8979093e25644c440c98686253c0f180c903e207b40f795e12a724b9414989630fd61a9c3ee87e5131202340d781a729620d84af387ff12e2074c4b689690bc2259408e8391131a0be41c7895e85f31de40e9839d0bc204d493c85b1120e4af4453882505f20d2208ec39d03e207b40f7919d22b60bf48a540c98192253c0f181ed03de54e414987dd034e0474a6889e0823b0cecb0f40c9868617844a781e305a207b40f780c9023a0d144bb953905261fac353808d29620bfc50f434583c6253c1a180c9023a0abc0f881ef22c20d048a7411d83de25e44ac89ef068a02540e881ed03de54e414987eb0d4e1f940d781b5296228ac08e831f048504764018399117e4af445d859111c211c423783e7082e15242c68a9d154e1d0c08e85668193078c1a180c903e207b40f7953925ca0a4c3f29631148125e616881ed03de4b9454040c985a207c41578965273625dc519897914f616642cb89c901922a124bbc2af2ed525960f7834586c609ba1a1c2bd03c60b4453e894f13d6256455486ab0bce07c40f681ef2bc254e41498985093a1fac3ee87e5011a06bc0d394b106c2289c51e82ff2bce295217fc39d03e207b40f782af1002073c8b0914f22860bf61a1834505fa0bfc98e495983da07bc972494f83c607b40f792e503c60b44af0894f12b212744c4849f150125660f181ef03da0a4c0d394bd03c657844ac898914b20aa47ea495983c657847ea82ab2ebd253e0f195e1057a2aa44c282ad093a3f5246ec0952f1d127615e81e305a2237424e898491bb0af40f182d1096a128453e449d893a25da444c5b12735218627785308daf074c24e86d690431aac3bdc6730e83072c19386f6897b073c46e44859ea23d3a23fc7d927110dee1b3976c86b70c9cbc842d1815a1b0c98942bd83c65784a9c81ed293207bc9728293034e1f74a844205883212120f1c9ab13fe0d8c0f182bd003a0d6c5068813097a0e4450b837713e600443bc89ad13ee1ff40f18205137e07141cc80170c32189c0f686212c8e49ec373806d14061fac3538e4d0bce216497088a710da22d494883b3063e0bec16889f086b70d6c1c88a1686b70af41b18205137e26b44fb837713e6591c0368e4d25c2218445a837b063e22fa00ec20500390af610289bf03c616442d78a0d2a5a007600e9646840b) (ReplayFast.packedGroup 6 0x4836648877919a933de67b950b19e144fe32086452dde44fa87bd14321ed482e030848aa413198471252079c6a1c1429951ff901e4e3a8fdc7011e612e5e5cb87f4a3f30a4412151f78fd61f743b44a318cbe5ec23c3c3a30fea28c43c351f3820e00928f4d027081a41228f3ca2d0ec9475e1a8857f3099473e2a98bbaa387155c6f051bf93e606f28dbc8070dc546c6949820289f7201c27d51ad835206e406351ab8bde5d0a8d4c1ab07fd1ed68d38e41029d1ec63d887b4a34f031406181bca34b0e9c14a82970086455a8d1c0430441468654e942ca33f1d2c1979814a33b20147114ae395c62ad28cdc6b904f203241d3880d145a1fd28cccbfb25ba322a8c6cf5b08223d92571c32315c545be2ab8cc6a2c32e242af8cd4a2b70c8c6435159980a32bc6508ccd0b7229728abcdc704412c3e55d8323161d2c4e5928ac306462c4a3c3c7870c5d1d462f687510c5d455617396d4a29f2ee46be85551afd15362a6855b0aa23612876c1cd1579136e38780e709b604a2848c78b0c5d423e0968f4ca11742448458445211d43a6519961ca0d7039c99a47b58f6a1fd2833d0e921d94196832906b0882419a8a5cd8117be0c8c6a151438a1a143c284921aa283198c1fe51259f023dd42038f76a1c343848f6850323cd1d4e3a9874f0c5d445613c80c90d821af437e942ca2271a3c3fa5111aa5e1daa87aca9d05dd439e3ac875f0fe943962058f5ca1bf249c17750dbac760a62869c7eb0fba434a86cc9ab13f642aa869c6bd0c0543463f087f30dc53f164f98eea9f7f3ef47df84071f89433ea429536886f455c8aa843722b142de85587e3302942ce4d581af034e28ac0c448ad8cd222b2857ca17018d42b60fd8e03037a27dc71250ab8e5e42a640287baa14b088409f89f70379428e0d781a7031942863f187d90ecd427e0be81730379427671a870705e1426ea3595f8a12f0e9c1488661210d424e11a9014a11b53145c55087945a27fa405c80b304542161969590a1072a74524507d81c20092834c9fb0f7141361318694a0771f6c3f586e680f700a4424883500f53fb607281289f4755fc0f94f518f421e7c91c4f3796120a745944f358c864cba799d2a70c093cc63a495ea9e5b1bf43ef44238d0a108a790c2ab054233f2528c55f0aa6177c5f34017802a005c009867714a13c7e2ab8de28b0b161441b4f1383fa1ff41908f11ae6e0eda786ca330b192e961ab8268972f28cc3f649838746260c3fa4b49977e2e945c28b49172d346e2ab855f1a36351c6638b491b0906ee02981ba81ff00a407f80789e0f0b5413b4149829205140124f018dca4dc40654effa15a59248c0843722ed3bb625d927a9dc3203433f936c9dbb029c04e84c69da71974a7a42bd858a0dcc15e4eb9a9564edc9ad4eb19fbe08d482e4e9d90124ff274cc53d0aee15e43fa81ab2e7d3a3e32295b89303011c02181bc8ccb19944c094ac9d071cd433f833b0ed5287e1968a1e9cfb03145054e678a4a4dca53bc63f03e906ae0d58a768e4306ac39046638356198a52bc1ab14ad39660d598469caf06acc1f4e53835651f2727c1ab2fd139360d596f69c8b06ac85b4e43835651c2720c1ab2c791c160d587049c6b06acbd24e2f83565dea712c1ab2491388e0d597bc9c3b06ac834470783561c1a505c1ab1415039e0d580e69c2f06aca1d4dc783564cf23e1c1ab0f8532ee0d592ee93ff06ac4ff4aa5835649fa518c1ab2561249e0d592728feb06ac3fa41bd835606f2475c31f23ea5c1a418c1c506ca3c349aa4823a076407422c8f5e8fdb06ac38294348a9b2efc2a68bba8fcf1f9c3f68cbf0aaa32ea3f6c55b2e2d1f9e5bf8b810a9a2e123efca2d0ed11e560d58a7707f917bea6f89268bd30dac95e459782b620c20ddc1f90056556a0d9c61d0c2a1a020d5c1b3035639040dd95731c2d06ce0d981ab8e221f7c3f681bb1c2e1d9455281ab0b2e38720ddc3d5037506ce0d98e2f1c82149470b81bb880a1e520d5c1bb0bd206ac2f7937111d51e563ca8e35154a38723cac4111c2d046e120811a8edf1984340459788123892161c5971805094612882c28873190cb8641b383660e441c78a30836710e42c881ab03661dbc4118a308edf1f9c3ef92ac88731e543b784389a8b0c8c69d4c4d8aae36aa60fd3710ec92d6e6b885971aed17ae6598597195910e621c85e90bd62d6c6d88db90b3a368a5b2d2eb1792156c6cf476f8b221f9c3ef876e96b72d6c2d485931b692d6e6d385971b412d667228bca946310e42f485eb124e36e46d885a51885249e3f88c470b2e31023f8c5990b6236d23cac4390bd6249c3ca85ab2dcd1e566208593187910e621c85eb0bde2d6421644398f2a17a42f784bf08711e563f887df0dc61e542f785eb146210b45ad937116ca3cb23cac5ef0bd628c42168445087e1e545ad93711e2528c63ef8b5916b628c45b28f2d087e3c4a5b2c457088a3bfa21cc43908a2111479044399e5a10e479b4a318c26189c311937114612d6e5ad8e59088e3cb25adc45d088a394a5acc6130bd617bc973842f251a2d64789845d1c9d2d6622b84591cb1249e2f485eb124e313c621859b18b9249e2f485eb124e21746d14ae18fd654da558c3e107be00249504aaf8b5a39da555c6c30bde0e9ca8746bf8fd61f7435f86bb0c072a743b445df8c06)))) (q (q (ReplayFast.packedGroup 6 0x32c36f9725235a03341bb914f24d2233c1f192f8a29f426c99980cb2c8e0334b9286df235a4a841388691229e3e943fa874924e531f663e8b7e80f301e4a23929c8c0719dc4068602a42f2ed41908b9ea39f2a845e34e479d8a116c7234ba1864e0c845d05187901a1da28aed849195d456e1bb8e30a29f4224bf592508c0728ec3014f5f9ff2116c8034c299ebe30a284dc0cd249134d669a8bc294a30c9c5288bb29f57456c5c44f5fae8e0dac1b28c9498533024ba58bf894bb16d42dc8dd6947f05145034a2785960d62411c1c50b19175622388228b1b1ff4962446f9bae357c1b38d7e819b0cec066846f1cad137e3e08a4f0ba911be1c880cd89be11bc33d875b147e021c40680cd04de16341d386b926ae48b412f92a923365e9c44bc017234d163644b89ab0cf601fc04395270b1a1b74502909b2ca916364d5880d130656ac61486911c1e1fd226fc80d1dda28fc23793712a4e0334135939d2666137c0648a2713d658840fe8fab080a3ea226fc46f147e09ac9ce9333101a3bb49b8867b0ec201fc0439527019a453c36e963f28d628143f2831f06720b8416a8a1b0996137c29a858d213a3b247af85b9139e328452e8ccca29f021c40695270dce030c06282e126e219ec3b08677101a3c3c65d8a330bb214d45ea9053197e375c6278da30b72273a6c2cbbf0aae3612868cb6f0aae315a84ecaa11b4531366268bcca07f00fc84e446f901a548437187650d661ad42374a3f84ee40fc33d880d2c8e28fc7769527019a0e3c8d69725197628cc48e85d9197619ec3b09647101a0b841388691144a1c1429883df12aa414c6d1503fac8e12426e5c5571b953d7e5b7855d189d33de33f8cf69e1f01b48689371007d3c064f985469da7021403f89f3234e59742a280eb140d3aee5029216837711240dd4d79839a2ed2066c33b019a35e472bc9ab18bd382e4d583b10ec24d1a6bcc391019933de4038a3f0dc61acc91d4c5f87221cbc27d8bd387624d1a5b2ca4d1ebe11047b34a4d88b6110c81f49cf9f623f624cecc0106d6332a313c5f129a64d32066d4f9139e26ac1c78363019a186400788cf0c56189c0f6848d0be20c7c17082e306ee2d94a5089b70dba32ec3c78bd30a6a4d4c95e899d0ab629325e9c5dd0aee14ca5b2c55f1325273ea7c89cf09222f4c9a98b6497a7033436e875b0cf6203451f89cf09760e9c9ce9357262e48b465d86a52f4e4d6c5198009002e4ba446791a712a92d960668491139e1b74406875b147e19ec3c384bb0d8e2d948de826f04ee09a435293710d061a4465d89b71c2637fc71b93fb0882387a5b2c6dd0eb619ec3b0880d147e12ec24685f1063e0d8c17092bd16ca01b406280c326e200fc65d8a3325d214d45e98bd581ce395a5e9d5eb20a6453a5b2c75b0cf6203451f91ad04e232ec352834f0d2228cc0058013144a4ba4467884726ba481c4aa8b6494a30d945b94a2f8b5a16bc61c49cfaca60e3c51746e1869e09c2248c80d1c161b8a00fc7fb003e17ca066d351019a1864b1080cb24fa25fa066d4f926a24d9424886e10dca032c2f88d792cb201fcb1f867b140a1ae435987e50d4e1d6c780946b2c26273c066894f0a8e5b149f683e71d761c345e985ef1e1e270c67b915d04fa461a4e7c42712fd271e2f8855f239d125e2ad8d6c8923032c043946b2c264d4418f93650fca271c24881ef2c425ab4bc18a508923032c03f86b90d6a1acc3f287eb1e02021ca3583a9144a1244af5894f139e1c3475d85ef13865ab45e984970abe177c95e49c78fd6203462f8e0a819b19ec7699783010a0332248cbd52c7e29449ad837728c612449a992e9138d4d9640686e6a6bb57acbc181b70e0929465ea8a5126b7154c2af8bc894a30ea4248935314a24af29a9c55f29b52f562a9855f17a94d464068eeca69b536c2ad8832a6930ae49485261a4c2559299ec2c914091d463a887f4a6770ec465d5327901a28fa7d2c8171f1d274635c971e902f205c4e882331f494c8e033842ea63b260410f40838f3a412a03ec07d0106009298cc43b20393ec67d882271f354416882958b22d511be2378a9ca62f1b74bdb922d0a91317e62f89aaa62b041408480249097212c1da51a1a02a102c8064e0b8d661ad48d042299c06382c1148dfea6271c0c502530f859a18ba97cc2ef001a393a841c6b30d6a420a97ac1fb043a371e7018dc6a35f1bf4ab94937926e46ba979d7930a3e2fa2977c13f1ca54bae2ca85af18054ad62d692b4a5d3549c2ec4d35994a0c9469a51cfa39e2efa641cb8519420c8c6414c7d99360c8c63e520fa41e328296fcccb1712155466a52d1924e043a960c1fd26f54afe66685a3180923ae47594faa56b16e46024c5f8eca0b8ca4245938b26317a958c92701ce14ca946d28d1f314ab634a8a3aa54328ec5128e350ed14a362048f94a5030cbc4ef927e97474ccc5d1527f901a28fca9086e30ece1acc54e4ba397463f2a939ccaf0aa632aa934c7352ae52e8e68d8b490aa6473c5c083211745499e5b0855f1809498e8d79261af66430218ec1270eaa0c725b9c5df16e5497e3a48128a493548404c523b802250b22b7c8070add3e1e31f8f86a46304b47b6508fa11e3d5a916c1b50d420a62913d4e91709488e0da937ea42f1a543175213a412090a907cb790aaa327226fc4df0bb1) (q (ReplayFast.packedGroup 6 0x41fa955c5c32a25256e955895aa76f1a2c3478cbaa0e7449c9f99072a763586c71a51138d16444a9ceccb1095e32ba974c4e517d113a62ba84e8a0c74ba4018802d20c54e5eb7a8cb083ab0754a6652ed863e1daa8ecce2322ad038607096d0a0f71a4434690e6a0f32afc5e784b5179927a697689e8887b41ec83c843d210141e622a843b20f141ee83d917d089246228e9c3772d7910f621e9180a39347248e9840523b14e3664482a518cd4726205841123914e06a4a91e6a6cf12942478cb8a6cb1f34a075357901e1d92956c5dd29b217625d4c32706422ea2955d2ab28864202955c44126ad2fce95692ab05562fca9aed63f22321fd29abc44920ed2f965f28d6c9f573eac69a435386a656ec169527384be49ca9a9c74b14194d466458c9706ce32ca9a6c61b0c261a02626d35b1899487655091cfa39e157c6d14be5855636922a6c4f10a9a1f9c155921d17ca2fb290ec55124394cf62ac855d17da2e141558bbe985f0ab4617532b85565c12880d7272e1d27a64f4958b07b6443cad79100a62f122c03498031c614ab69568c3698fb31f46524d2f8b622daa63ec2a518e52e8663e8ba11a5e0c945dc4b498ab215745a45193991a326c1b38cc2a2cf326c661836b17fd4556b6d9154a18f4594863850122cd033606696de867b48ec19e4c27984e5df2629cdb7055635ca617c2ab1651309e285850722e9261e6138c5306ce30ba435c86b130e143c8c952f994120a62974d07700524322973c30f05dd4b16a5a8a18a55b2fcc14e8c16a5572fcc1508c0ea54316c45f85273843218ba937c5350a6616fc2774491802e00742484e7d85c609da0f4c1e924de55d20c4c1a50311260e4068982921f030c73e48f3a47623ca1a8c351121d483e0e5920e9f8b58847e252678c7e2ab23f8c5af0fe1292e2d08a4a947b54e451e4a398c2628e28ccc8012331451e2dc914683d7188c0f54a11a4762842501d23b14052a9e1998aa6a477578400e44ed8aea14643098433003618542764dc783f6371a469c1c311a5216e2d2885a8da71fe436952178382521a487c0eb121d39361d38e4ca41f1ab4bfa4e43874e390a8e6c01729251b5e35586d68f6f0abcbb846db85461eda31ec63d0db546d640991b4a33319ccbae515f855a5e028a4c369294d451e1b49488941b580c50642b393560aca52ec62714ba313a8a1d5d3304943de08593e4a1d7141487b4b7da28643aa25dcb7d09753aee00b801d1d7543de28590f6a20f597c8a38c9a93d345e48af910713d243228a3caed054631b28a2d199195d005ea938016a13728cc2ed40cda556485a00bc0cd002e048c08f909b13be281a84dd445002f033400b9093865e42c2789d0931f213bb66bb85b118593b4e18c960313ed005e7698eed019a0e943a58087018601fc0f8808513ee03140de80e9140e4a0440686dd002e1fd2776c0cd25023b4c066874b101a07c41d286dd0fea1c1c512869104e109a6138834d04d13b4e40681f1019a1b94373867b267935166a29081272e41ea6a2cd4522e2116c8c44d4588aa113c8bb4b7d96fa112c22891d4869b09c41a682769453580c5144c7b8b1e14647864ba3a6e209325bed1e3239a115c8f041698e0a151a066c0cd02d229ee33f90ce93c3297463185b3189d27766a28bcc93270c8c6a0416982d229ec62f8168923b0ec446ac3912155225e22091da897747ac8e8844d23c1117e14e8f12886f03a40de41698976021c84d880d0cee19ec0b483a70d724d5c91d86e72f4e531c44b919a82d3452425d914521361b742468437101a3bb49b8867b0cee021c066972f1906117c4d5816911aa1d5c3c38c291c1e2a94b6f8a330bb214ea46ac9ab26e220343b483c311aa1d243a28a3b24e6098c614853b26560b4c17541699ace4dc433d867700da1a94973891d0c1e30a48b081691c1e2a920b4c7fb101a1da43a49273256a17cc809890929524b8407881690aa6300222fd149086e0334b97845f13ba2784191899288bf02c4066972f213612ec043880d1dda10dc8a2848d0dba03148a4845f04d64ccc46a82e70e6a3c3c8a38ed30fcd2356406876907864ab222fd3710cf619dc0368417123a458422f8aa505ce3c3a22fcc830ff6359c40686c70ed255343a49147174649cca3292b50be6241c48488db11aa117c414887311260ad415b943d18f60c8c5be4a51864e177c5285149a13612ec043880d1dda451436e80c5019a4ccc40b9371136e51948a3c677101a109c42387950e92005c41b5145901a3bb484d84bb26e219ec066903b0dce1acc3b4897f2c425b9438094009a371b9c3598602886f426c99984bb010e0334b978fa5086e09bc950826318523fda21bc80d213612ec04380cd2e5e0d8c21b848d2666346c6578c970abe536c95e4d1b891a499c8a28cd5170a346c2ae87492bf632fa8a2c55f0b5e4af45bc4d1ba41e346c54f8b48886f12ec135880d1dda426c999937100fe0334373963f22ba60bc21b8eff04f6451c8a4844d22894a864d58602a3334664659514f979a2eb45e892dd16d112ee06580cd2e5e453c84d96472e4a1b7c8d692a1247619ec25d82770c460ddc9629269119e0f8c0069594a58b4ccc13886910fea1d242139465102e320c68d94e8a29f033484d80cb2c8e5c9436f91ad2542453c91dc25f2739453e13b909b0cf6) (ReplayFast.packedGroup 6 0x52c60759728847f562c11f54ab80ea02eaa4fc9330da951f63ec85fca8bf50e49009246a86b35ccb908c4282eb05d42ee530da61a409c22e8f5aa7c7005c236c46d0dc94f16519858e88db11b4260531397f201d4573523195d2225c2588caea4470dac9cd51eb8c4e617c6dc4e179c2e488c8f5520b93f61eea8fdc1ab037a1e5405380248567201c15986e6a3d7385ca1a44039f26100c7ca487190e218e4ada420787f20fec30d82068417082c3b651dd81265e3a8eac0172285472e23b81bc93bb27746b9484b8ffa212a5cecb9d064e0c946924b9d97560c845ce506f86aa517a75dc7471d752b8e5718ae6815704940555023880640d2729c45b2045361602d920a9aaf060c9f240ab81565a2a68dcae7159e0dac57b4c7b9ebe3d5a44bc4a709462bca176c7071c6a0bb2057cc7b015e115c44b4c7ba3aa47ac21f91dc89c313847814b7383862b225a4c1d1038e2aca161c5b105850136121804c938f271c6c24a459852595a026c04d2491237e16d827690c314cc29f92308907172c241422d8112020451440afa3a211148e5404d90c219dc33d8b49102601340fd8e0326261b74a3e87570e4238d41b8826f05ba42c4b0a81b5293d013663d8b491026005c1e0804d015e17f40d281a70c4a4f8c93a80cd2ea60f5c5d4822d0b6645d42ae842b96ea2ad2057c0af009a2d241e08c7b11be54643a5842a91bf02bc0268c7b1692005c00e88df074a209c3818a25281e573a46fc3c108572e8406683d7045a2e02057c04d16920f0463d86770cf6204c00b801d0e925594a8c8ba123f6180c39286dd096e17dc9e280cd16e63cc41eb8e131d3101365a486770cf6204c00b801d1e5a188c8da8eeb084e02bc2fe81a3034a069c026873502f614b4071810d004a13bc2158f0c815f2d24409867b0cee31ec1e08017003a3cb451c8eeb0c4616fc39a954d0d661b9c2fb91b5015e2914a8c874b084e4abc2788e53019a4a3c75d826527ca152c837827705b6080402089e30dde237a63dcd1b10c32d249b993710cf6233c1388039001a19dc4098017003a3cb431186b3236a1a4c3488e231aae52ac2fe81a3035231eca078860a95711f4b4e4d578e923cc428f95189a3719dc33d8b491026355c0fd93131c061b74a3e87211c6a0dc468d949f036a573c8584d57802e007468d8a390c05346e5a483c1002e355ca558b491a3612dca58842724e152c625b86dd0cee19ec4098017003a1d2479895190e0228949e28b73296228cc2fe81a915494f163a497832b9206dc9e254b187fa2dcc00480130aea170c0459250a9572d2440992af1a3612dc1e08677002e355c93883f907fa1d2452180132b1a10bc9284d1b9692204c00b801d1a35355e8a18fca8cbb30f46b683651aad05a6518862f0cba05a2a53c63f2b7e4a62a4fc017003a49cc9bf549b84c65ab2911c2630c5d2d2600b801d264e2d240fd93131c061b74a3e944d0eae0dc413782dd2162488cb0a5497801a5a72a49c2eb2b660bca116cfcf045a3ea2a46c47122dd4c4e33d8017003a4c9c406979f20761b9c999961526261da2a3ec80d002e00741e187691c4628eca3e821ca3f7005c00e9327101a1b9c93d91fb140949c69388ff89693005c00e860314725f34406847122de1d24ab287690e6a2d2465f855f16fd2dd65bc82a316e9522e08287c2a91308cc7cc548788b63f3aa3ec25f06e13cce35c8a3c976718fc79981f696e70fe46388f30905f1e7441745df8bbe2dcc5e183651765508e00a94229ca7018c991842f0026394a7d5c73507bd34d67a980071fad2ea669a8ba91f5551c65e79469957e12845e25181887e4602057c53324de02bc3f6545f8d221e3aa27c10b05e5199ebd98666a89b07bca078a9c9687005c5a1544b802e130275dc7e30e8a3aea8d4c65f23515126a62924aa88f5e9c23851318fea38743624fa58912205e05593c688e311c47d288172261510e05a8ffe9dd71d24afd4667aaca0fe47758667063550e63619438a8770f0c7115439815a0a6aa1ad4310c5d48c629985350a7a5b12913d2311f950dc63308370a2df489c2af916ea85f536c9cd542980260054b9c81aaa847004c0a78980862f1d4c18b5413ac2a4ccaa07c68d0d222a929ffd0ab0fc60e1238fc0e505a51c6649395f08c0f1c7c3038718a7fb072cb7051f3821a47ca9fbc981278d4fd690094c72f054fce94292010a86151433494c6a4e310147fd52198c925d42875cc4f1afe0d946af45938b3e16a42c950998e5e5d5446a4d638ebe38d49f94b7da1d62df26aec69b139927566ae8d7706ca311a4c3cd63130e360c1b48d4e90470dac4114453a4e227542294d63930e0dac1b28d6288a7114c90c8455213142fe27b850f217d4fce3c790e6a7df2bb46618c9b152632fa839d42320e50626034848682ff06b40c4417582fe05d40de53ed89465cc29f5c55f21c54fa6c1a90e2a10314d48408532804326ac0c08020a7c70c7c3128ba082f71cd429a417182f605c40de53d3ad9a0b4a871d71b21c62e6414e8bc0886f0094072c0e5086d4f1651987f4a77f44548dc5191901e566a5c0c55d0a9e2e02871c2ab2e01419e3f787e10ecd419683290670892116c8714fe9a1f6188c7f445858b0a2f52840c57909dd41de8898432952b420483b8a9522e942068c8845708b242028c8d19108b6))) (q (ReplayFast.packedGroup 6 0x59263a5947aac8f0aac19383b695031aac2498a80a75f1f749d745838866160c5f45131a22644c2b21c2a52dae23ea499c2a511f624cc9d04d799af235cc0e58bcc9af3074c6bc4e51802e60020ffd83903fe3942b20c3232c7558f6709862d1bfd58ee8b2862d22054746890862d23a157361359492a9a72ed4663c5571add01de01596f300ed202e3fe87a88b330e2c40542c38586301466a8cc709b257da161c2c30b62166466584d919a10b0e6008c0909b20b0a1e5c65f0795290e2df84d9148617f43f195cca18b5644a698222933b267464e487190e207ca818c411206130ce61990c4a0631014818430d861a08728e1d05d081640d28c4cf5d1f3945f600b8b65281145c626c85ee9dff470c5f646a3a2e245f48c590cb23123bfc34286a289cb13942ed5635809204a2b18cfdb08163f42b16c7491cc9588e00b8dc8aa0f1b2c82a521fa5222ec2837d5071b213fce383906f0fe93d56343921e80e33d540388ff2a427484c6ea556b8fba1f943dd4fadaad63eb29dac63f276a5baab0ec78310121eea9f6c66307fd418e2088f9c93d3418c4ad89e8a24f0aac616501dae22449a5b2cb6520394e768768fcea71b4fb49ce4ba5a71a324a032c065106e1a445d25213acd635fa89fd21304990dce1b982d2a25b44fc896561383da012c01242fd88a20bf2945d6432c45230e05495168d4718ec35188c32515583e0bc955112fd56f6ac195512dd1382670995bd1c1143f687f90fd04f64422991c7352d3938f62be93229c13382471e89e31bfd0a6e101829b28725942aa3d54720a9581e5f994090b5e5bea7caca0728893d762058f94800f102c81780071eb958160de80e506a526d650380c6878f26d41e35539936a54e40e48b28ac07334c657869b19a957ee5748af50d362bdaafbc5a50b6233325b9c1c116e557b6131826eaa7326d41e38bbe9ecf11347b35319a632409a8fecfcf1f26089c7d450edaa724092139c26504e54076813901d08923d6a26ec01b09ba3c0262ec20d29312d6e5ad85ad18b90f1e0e890ec852b4dfc8d18294878b0f141e391fc9d5f3abc5b34dc38bc217942f38dc2abd73f54a44d4891ffd56be2dc8964a56b371c1114c63976a2f3c1578abe8173072405c466d8fb619b262ecb5b0b2a36323f8d2b52b5e30222f7c7f10bde310c63185a118b954460e79511016d56be2d78cd4a93708d47b553efa382355a698d7491a61351e654919327dd2c7ea6d8b6e845f0c8c6a34003845e000a201c4031f311fc63f88b1e86a701941a95353865e4d4a97cd23b25f10f363ff83cca64f010cad744e18b8e1382974c78b2935075604381d4a15b048497450a58c424c9a51cd23b147141f60f8907c9553007400b8aa894b3007400b8a5894e3007400b8a709523007400b8a9089b706d426d473f8ff61cfa84bc1ed21491ed606287b494d707b484b4a5d83da42b242dc06114d5193e0e2885a8b27193c2c98a5ca93f06b40da949e9f4700ac7d1413d831a04f40a184ee83130624a1c55e9ad265a1aaf3c12d1ef52d260e68b488e9f18743a79614abcb25b4af0ca09052d574ea5a82170fd628a2ae8c2a7162d1f0e0fd8e030f852fae2ca8beaab8b25f441946e98b5e1ba23a9c753103156e63ed96b09bd3001c81c4b1fac8237a256fd6b315aa2c7c1b28adea8d33d840039042a2772fc45b8836b17814316b168c2c986756e46198c3891ef23dca3450bfa17e44ec27c90c4a9ef0f8ca7b55c3882640528c2ce4b2309570659d8d77055e36eaadfc2af2d3556ee15796fca9b3480492394d8967b2d3424c8b3cab73168c2dc8d8c9867168461955b5afe2607c66b55b3855e30b2ad7c28f0435567e1078a18ab3728641114b45894a123c2538b44a217442c3169174a78b052c9e2486190c2177238bce2b0aba5aba0fac6f10e2e07d2acbc50b1c255656404938eaa1354246b95585a9e25642ac1d7af1f9d42d685a958b219155fe120876ea05740ac81e840720394e569ca9684a9e34df4a7840a9aeee02a405683faa9f30d9c64954f1a9f25ecc30894f0aadf069c2fe4de99b72168c6f4556b844e3e62a6bc0c329ad556ec038e309d633ac47d05557835a4f12aa5c96d0525551e11a8f9aaa870ab49c1553fa9f252b2977c10925dd139e2739052aa7308d47c9553597be2b0c1578bb8aa5b0abc6b65527901e479aa92c1dd2e454ebe9d786eaaa3752648dc84c2aa2f4df40349246a8c31234a30550f80623daa0b7c16f297510de0fd8e0303de0a3c107825d086d542e04080890049522e0fd8e032915421684294ac9ddb080c9429590945f28bc77655099a0e0a946db5507acd237aaa7dcc2b18525fc41568ad4a9f34df4bd98a032ece0a4aa7bc5d1032153a635686ab19fd537eae18fd4a1a325b414b417982f24344208901ea1a305e48234b6da1a2157c2a98b6ca9b352b410d971f0086122a532c6ad1229029e0538a64a9a7010c24452eb943a130a95fd2eb257d19b63ee866c8ae71f6c2b951cb9cd6472a07ec6ad01f905e62068413204905be0bc816f0379534625284a715e9527e03589f292fb25f42db85b5196525f660485b317f513ce279897ca47b527cb7047518fb61d4290dcd7f189e0dac6eb497d92fa486c27a923ca983050c2c44a5d98c6167462e483394ba20caa5dc0092fa11d463f187eb0ea1) (q (ReplayFast.packedGroup 6 0x190c0fa43198c3a0c62704c1ef24e524460a6878d2d590e063c185d1070224426ffc1dd0b7e5dd26fdc7812d41319619d839111f5308e04384d0983f2a74a07826e982b1d2c50f4beb8e8e1db25acc5b1131749e496e8909049e4b844c5827087a30cb41e84b1f8cfe0cec8414a6795c219fc51ac33b013126de35b84be8fe707040e181c515791fbe6c985b1186d1fa69be824f29851f860508a108f7b00bc7bd441388263f6a3cfc79f10021ff46dd479f9aea1fe46bb466ba93219aca62474d85de41d4ab14605a59a28d2211c44900a65bac2118685089256042d293b480f3112403c45a787e21bfa2c7c1fb1c0656340218047213d0c663a690e8862b06d418c91a28537080ca1c976f0535048e09183148a23115c8c044ff96b216b45f5443983061f02200d58d278d0d0661b95bf15ad08a6ad095a3080105660ac806d0c0a37ec70982290fc206a42fe97091e7a38220acc7ef045205643f082e10ed1056621c97091c0605643028e1300da37fc06c8877118e19140198439030637ec11487e90fc206c4713844b1fea3be40af83411d5656947a587bb1e5e163ca159568889700cc27f415984523b1c0ac86052b2d05666ff82291d8e01b43028dfb1d5a18147098645006626dc0ac959c887301b43028dfb1c2608a46ff803308723b1c7568ebf0de214447624439889637fc2d3818108720e9c1d096071c0607ec17082428b4f09ac70186051c2603644378883006626dc0368dfb04523d1476b8ea504f63d0417086871dce095c17b8005800a0db2225c229089618144db84391de601b46fd8f450fc21fa43de83a70742169c9ca879d1e81169e0438ef30fc21fa43de83a307420d14614444b8fc208a43f487bd0c0a37fc4db8e1308720e9c1d087f314ce112c83780870b723052225c6051c26299c22b844b07420e9c21c89b71bfe1f8411487e90f7a0e943cf85af0b4e226c0858b1f1846306461c920f18c9299e3028e13136e1414b1e47f3ad064e543cfc5a90b5a18b2302c2290fc21fbc60f44398fe61f8437189b7002e08a49b88e131bfe44b4414886f10e6220c49186050f3e164421c479f802e1b1c701879f2b4e3d047628d5700be299c754479f9c063ca47928eb51aae013c02f8ea304f647ba302c98f2b4a0604137443980da37fc709882910e6248c43a8917045244b46fd80170d8e18147a58edb2b6e10e4b1e879f087e3bdc7948181131d1816ad384570c0a4a5c79795a51d5508a611482e52aa508a63b0924d216e08a404382e707460e843978c291c1d493685b83a707421d8492689411c09493670181fb009942de17295c6927700b449d45eb8a1a141486645958b2a33542d08cae8b2b16542f54e978152531242dc0e50e3e216c1878e409caf4bbc9684e0b805656a238ed4150e3930962d996b696cf16e4b5b4b5d864a2d9a186c7e30fb6371c186488590220ccc44249d5985e2d724a3d3a3128d0ace15989d506ca19745da49d5975a197632e855f286919761b18e970cba2752159cb692cde3a5c4ea82b315b22664a1a86f98abe2da2159cc2d05663094b9982af0df23a5c4ea83631c164ffa37cce9713aa1cbc24683632ea61a8c37c9616984b3a5c4ea83631cad1be62c89357063e39dca1a42b39d2e27541b182b30df12f4e4d5872f17a51be61b18e9713aa1be4926872f067623ee54190b68df330b474b89d50df20c7c190955c8df330b4b998c251d2e27541b18673096626c437c8c3b100a1cbc45c891b117622c447d8c11090e5d4c52784170b224f3c6204e0b8162382cb4d84c89c173a5c4ea83631c155aa60e588010ce65cdcb23569b9d2e27541b18b690cbb1574241865c89bf1cbc40284deacdf157432e555d94d2557274bce972cde30b274bc36b1d2d5a56bf0852ca18b531486247518ea2150a204c4091fa159a61d3966901521c149f95693867e38c2b48d16f14621db2ad6c8eb0cc211c2a7bc2412d0d4f260939584a74f15d4034520ba0ba104481447398ef20da49e4431b855e4e9c4d8422d845a495418d417f8a8e26ac52f817e89cf05ccb0b4395872a1344325873909cd0e561ca920b04ed46deab591b6a5970a3c137520b872a5d6ca02417382e60e543978a839356201433c867d241502f605e8a832a71216e012821305a505ce39781728d471f6c0eb4173872a09bc26883950f82060c965975b010e216c0b9881d00d20e343c884c91daa1a8c9a3c95725ab157447c485ba6e64dc432494f689cf02241f244c184be46920b9c017103a05cc260839505650646ae484e682e70e5413b9691032217449b986b7072a01b401f8173154a4d1a0b9d691032217449b9806d007e05f40b980810d6e0e544d587830efe446442d81bd0916297c8d4485b815a56b23dfcb310962368a0c8c6b7100e4b541ca89ab0f821efc0c8864713f6216c32f90a309155a46403839513565a441d887bead23060c268568f82fa05cc98e804cad170ec4bab56878c921dba6d4c5e50bc636a2b3ec7b92cfa1dfc3be8a36ad0b03748d3567da1421ee2ac0c02b2b024cdab3cc02b1ea559de278933509e559ae084803aacd35264bd44fad9f5a3f52b31d837308228b292fce2324bd59760c18718acb71d243fa81690f5d59462fd85fd1026130aa25c4bf05f2130a25fd44b097d593e182964d83f65262b25c66f0ed5) (ReplayFast.packedGroup 6 0x28bc6b94161832607a400b838b02e6125c6168bb5038208a42e783912d961cbc289824f21560acc6a687712d0e04d41a5967b115640647c8900b00da217ca818160892f064c0f4838b02e608a424b8bfb2dda4e944eb824f0566322c09a97530b222354b3d877100da510224bd6ed03d2005c1558bcf064e064c1c581730452275c159849707223fda24bc03f055607a400b8193045248ec8dc866107164e9412f908702e617fc4eb8d5b026a0acc1278bcf197618343b8834b114e22cc2ab93871b5a314c8d9926327e90e2ea6781e987160e340f4438b832608a491d892b0d7219ec33b83b12336467412f829483d3064c114973d0ec24ae41c589bf0b325e9cac684cc8327426427280170c121f4c0f481930b3a540462984970556156c6d245ffa24e31122cec0170b3907a601f909909ca18243e994a10452028400b81dd23661b34a9297b30e32501403f85ff2c7e0a440f4859d979e0aaca808bb483d3005c1148279224a3efc81581e90ac6176c4568c45188e30f4339859d20a922b600b80f92a022f923e9c3d30451064e27286090452028400b9115274a093c9ee85ff0196064c2468c5311d6453c2729445045202840c986092942005c2aa832f24025e0c9958dac8bff08a405093dd274a09ac2ff82b31e251b3684c86092942139411480a103ba54544078dff222a4e948fa803f27ba097ca118d63115a1d92304c4e504520284659965317f61824a9291b30d9a44549df93a527ba5ecc1358c8b06d24682366cb7b0aba32a2304c4e516f632bc36686090ab632a2366ccb304520284b298bfb195e16c400b8cb10ff24e949ee824f1916451436698428c13445411444e589ca2a3c11444e5af9a24aa26ec8c3097d08a6be68228857f1374272854684fb5b246b8427b866a4982114c27b14c2291c13e8229182a35dc3cf833b0c12090c5da967f185a07046ba8c770fa6353409a87790abe54248d997b31ad6179c24c8921057e1cf4b068a718aba35b2490c09b0bce0e7c47081a112420444bc18d6e8fa700fc33e867906ee57b460f930f06891826bcb8a6084fb299c530427b94c20cec63b82a504f629ec114967f188909ee63b82a514c209ec5338bce84f731dc1518a61067609ec53d95a084f731dc681836b038a29841528a710676089400b8e032a9222dc45d88b3114222c44538df51a7a045c13d8d5b06ee3b7c88d827d22a6098c8e393fb14ee1a1430493bb238a36cca318a3684fb0e7c127827d122260340d0427b873e04d4a0a827b04fa0c143e981a09beb0cec3a58df71bea356a701cc77054a298400b8d0306d6071419d83231a7a1d2c2af95092c1a369407c85b71bee356c0118df510b137de19d8377042937d64538135282a4a443bc827d0572520c94985e51b59340e63b82a514e20a8c5308d032b42317c59d4d03802e30546dd4c7794c22e4463b855f1a0d31de5c8855d0aae34046818a658e925832530d1d5281128fe22b958a840f11cc10349b78a1614347c24947a01a1014805480b8c46180a3f9c6b7298a3e92325c88310f6000a31cc64924fa09da1d3c735289d08564d5874b08ce2984b1c82150e661c94848419784b60a5c149820f0fca065c51f835e874b126c2598dbe81ff0abc94440d78b4a1ddc09b81c5117622d442f88b1123221140b393b90ae2202c06b80fe87470dfcb0e43a19ada360c34d8d80863b2d3c5a6869b166108162d18204857f0e7c532428184b60d640d7894684133a8c89e41ff841e552a0dcd0c12bae421418e41a98c7e18e48ca4159936e132201fc03f1c0607ecaac40d98fe65ad4757403f807e381470181fb074206e476283a71282389c1d182711c6237dc70f84491c6d00fe01f81b9035246b43cc93710c96550201fd833007e09dc0368158807f0364104828103fe00fc03691ad074e0e8411483a7007e01b48d683a10cfe450a0ffc209007e01b470983a3074e5af40ff428184120a0401f8e1300da391a140c2091cc2384c7448ec72b15082617082e72a99036606c82e701b20b8483340d99c06384c7618e9301b221bc0688e811caa00b4036838f072208247a48f472a0508267018ec31d26089c6fa81fb074a0e8438882dd05c63b641228ee901aa0bdc15f820905822fd463b8c8705021bd40ae83ad2c01395672a815982b200fa77bc66128251d3e0f68a050d721d3c4e84ef3802e2e1a773c47324553b6e224929c805300a40188f5a9daf0aa4add4ec78a1a384a762d14324ea24aa75fd367272d1ef63de8f9885171ab41454eb5865e1892756c3e305e513b6276851907ca002c0068fe89d5318fcac388ec9d4b40f42248f651d4740f422090251d463a947544eab81be57c2754d56d20b93a9675194050a323a947ce904f1bf718fc6fd4ea59d4655ec7c04ea3a07a111482a45c98ba21724b514dfbabaa24a23d9c5f50f6617722c2c79d0c0d037e06f96852ae106c60d8858498cb496c9b74c158e5e31924efc9df1829108e31f84228c57072cb2344dd801a137218cc62b0631243e0ac890e941705645054b73901237ea513c145144d0f1ea9c85f1078d0f260e38b7286a703a41a943c587920f1226dc2210c3a07b430895e1043506de0db84da8e7f178439f45d58b221752105c8470415385e4d58e168b0b068c2c24a5187522942713c1591e1d383e91d95e483eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x349a1a2c85f115a07a432e8d3f04fa30741a289150452058409a941512b2093c69b93a50fd6157cb068d3a868b07a432e8b9e83d30cc413e81e916d20cdc4568bd1134a2ed400b8bcf122a1e7c0b0822904f20d845d6833b071659c445d88b3116a217c4538345123250543e8824f0e7e24840ee8bcc86c30ddc0cb4345914e08a4a0a824f26fa4e945e286a72c4d07a61a28331185a07044568d7704fa005c6ba879f02c208a413c96c706761f5c0ee8d7303d25b642ce434584520d1412f825d049e058413e8323002e0cc4456879f039624541d988b711420d8445988a7044a48ec19d87d703ba17fc8fc91b903f6083c1088301153a0ae417791f30bba55e4313855b23a10d16114827d274a50944f6832304fa005c19888ad0f3e072c48a83b3116e2284114942503f60c0415c8161041e4e9435e86c10fca028408b97bb2476021403f833b153a515487a83450fc247cc8aa4921867617a21b0d23b04b64f7ca1287e503f6083c18082b906c205145039232922b09f4198816104520d8c0cb82b284fb24540b0833b04f924560b08ee104510cde0e28bb4866354041148161066e0cc20cbc0a12476065a3ebc03f045209f405081610fae243c49380e505d209ac063490fae4647e404284968faf058413e82290bd300fc0508293041e4e9435e86c124762a7413896d3010a281c51190de871700fc1c5822904fa02840b0923b0bd207743eb93a505261fac36086bd041e2a74b0682712da6021438c8a2305dd1f5e2f4827d03ba1f5a461c21121e91f5e11481612e46496c042826b0486083c21b890f05d117a6114827d02c217a462e820d125a12fc92d45e98bd21f5c13e48878e6a47da3ebd5010abe27722f4cbcd179e12bc1c5827d045217a48dc9425049e096cb76914e8bd32f345e784af071609f40b08229247608442f490d3274917a60b08229049e096c60a914e871759fc13ec27d02c208a4198c997066258bca0c838324b2538c9f295712ec909f63e982292d8e09f463181610abe2cdc2ae85570bd22994599427d98c609f46ba865d07160c8c443465d82c208a417dd23b05f509f60b08229247609f417dc16b041a57bc51c8a3684fb1f5c1578d4d026a0e6c631865d01b20584114838b022e0bec42f88ad2b82256425985e904fa1cd4407876b1512159c33e8d6f1422179404681a0871734b41578d3c85f71f5c09a839b18c61974455888704520c8c6ba838b115a1e7cae08779282a4a4412782fb26fa24543558d6a915b30540b04887910e318c2ab8dad0aba157c3a485e92c1636da443c161049a318c15782290cfa12cc2af8fff1ae6130c2b380ad14210e2e11485e70f9e0e2c6b5476d8eda19f479648318986510a3ebcc452b662b623e9c16104521f4c3eb838f2b960ba412687030c8e4b2c50847d7848605823e9c1610d9b090c304d48b2ce917fe6ac8c43282a36e22f4cda52a5a2cc22e7c4b309322cba2ccc1c507321de4aff85b710624d5417d87d689cb1a9c04697b8892f567c51e438ba5a64df213ecd731aee35341598c2d03d204d496e9377273d064e2d885e882c308a40c9827d2f9a24ac35c838b02c252d424b884716f64304266c5571955058601f81612f9a0e2c64b87fd04fa2ba40e78193125619dc33d880d04521ae491d8295049e513412f825b1476466c6458a3306ce32b49e888a711660ecc18f8768871705840c9827d2f9a24ac33b867b04521ae491d838b16421ff426682951622093c12f825b0642466c58c8a3306ce2cd49e888a711660ecc0e58abe899b09f40c997cd12560e2c11486b9296a125c42390c1157e155c599438b83265f34154827d12560e2c11486b9296a125c42390c129a5125e33d923b0cee203435c8e2314664df4a4c95172cd238221c5d7cd055208a413e892b0d72064c33b82952476097c5128a3b101a2ed4301922d2cd215246634161af9a09f40b08d7716760aa4659427daa0208a4050801702c248ec3cf9653099a0e2c2e7806d010a01fc2728591092e4bc40ee880f0b322ed40e0827d2fe65b1c6a6427d807e216447885571ade1d244f98f010a92132c74c827c8b33005c114923b06d607142ff860910b24b8445388b50b320ecc4fb80cc8c1307141b582292fe6059cbc4813704b6244465645ff807e07141b582290142005c91d82ab179e0c9caa488bb10be155c0b38dad026246fa24bc4e50b22005c2e7807f010a01b40b0838b04520284b2984cd0f3e35e424b85ff0d9a1f4c9d293dd049e505cbc444e5802e173c03f808502c20e2c11480a12ca613343cf860923fe125c27286cd0fa6058400b82290142594c8ff84e5099a0e2c304836b0b9e4e9413590128fa71b0c6e446cd838a0dac114923b24f24af44838913019a229c45e89f70b3118268ff85ff802e08a40509653099a2ed40e08d750b9e01b40b0838b0f3e09e424b84e50bfe3534b53859c8bff5b1c11445cf82c2005c1c582290142594c266879f04f2032ca929233288a12346bc849709ca17cc4838913114e22f42cc8d75176a16749ef87e52e3916762f9890912324b8448388a7056635343bc81350e724b7494897f325864c7c4ac91f1110e55122ccc01706d60ecc18f80cd2162270415c92912f110e2e1c58d7689cb125c26681e90b620e2a266c5ff17f5125e6298cae871736ec1558cb283d3) (ReplayFast.packedGroup 6 0x2e4c0e483b7256e1ff468a8d1907a61e0c85548c383661d148c34719946e4c82289c1ab108d0f4e6798ce91f6a0d9c40e8d1887670484503419785fe144c68a83d30752065c00b82ff22020ecc5c983271a2e4ff445c891b101e564c8cc8d0c8a27398417fc0c90296230c28996cb07220284b2981dd2a4a0bfc38c8dcb140e039439782f091870284b298e5690430aacb5442938b2256520a5c0a1032e594c1d983d3002e03240a582930a760aac2af8be116d634bc3bdc4af244514ee2af8bde852725541d480171baa2f7490d82ab064e368c2ee883322da0ddc461414b8752005c97891b3091a0a4c0a581611b4a2f1c4108d94852702840ee965306c6261c7c4941f1ab9052e978848d0142594c00b8293052e052c3538c5116d60aac3bd4293aa4a50148d980a103ba594c352826b0a7615e44a3414b81420774a92808500fe01b414b82930fba3a049c785911c9a27dc10b814b037939360e283a9002e2e84726813102ce4b8445a9671127e3762740c0a1052e1f740ee96531abb176c2fe43b3832e0f4c00b8c6d19822dfc05088010396594c5ff8d5d076632fc8d99525195232d40368e8119861a6c2dc93d727aa32f40608c8c9d030284b299525280a35748d983910a265ecc4a343b3995217c405096531aba2ffc5bf81cb002e330440083a9095216bcbdf89091226246445e83b31742395c661869b14961ce465e8a731919395e1c884de9abb2ffc1d4916706ca5b2c646495583a6072c5ee47378aae3732393c6bd153917a682b95071fb1065e74083d3075217a41b18197014259fc4c382770a260214393919704825e5a393c7370e4e2842487c95502c117a660a8e81002e03242f4890f17be2ebe2af8dd4921f0f4c74080c90bd20cecb3f83611cae028448789931d92357433e8a110e4a47dc9d2824f0abe2dacc2c8bae9a5f34bc5f0499393262f72487d67f0752359c1b0890f118648726aec33b30821dac3928a10921f59fc41948c3900259c445d88b5257624645468c4f1bae35746af45e98142077419d85e904be243c8fc80e5124e230c8dc4e81af2e19d619d8c151cc234548d983d31726346433a832319be199c5c983d31a3219d48d98d0d0646337c13d8d1107d2005c68b8d010d3640ca33ac0171a2e46cc68686ab0cde0f4c400967f1a02304c249869b0cea5522730c55f1725397e3fc94fe9b771a6c947457981425ecca7891b91dca096c6dd96e487a70324a808cf317720f4c2af8d7e87a72ee40ee880f2eea564c2ab8d7d0e9202848e683d3010a01fc4f98f0129ea06f42bc97b30a26176a72cc69b1a01395e050820d065a46e48fc8292967b2cf47a744239ed63de47c18f4d08463dfa59ec15d1f3504461d28b3c81bf04440de403f807e037a38fc03f0e3d395601f8e569c9f00fc968485b807e216a723c03f2cb9390601f968e9c6f00fcb2d4751807e1d4271ac03f226138be01f93ec8e3300fc38c4e27807e3fca712c03f227d387e01f931c9c3b00fcb02416f807e05ba0bac03f02e9384e01f91ca82d300fc0b44e05807e427a701c03f23f50bb601f82ec9beb00fc9fb4d63807e358a6e9c03f2351372e01f94229b7700fca144db7807e51326adc03f281d34fe01f90769a7b00fc95840e5807e039269dc03f276d349e01f907a9a0700fc8354171807e05c265dc03f222532ae01f935c991700fc9d84c7d807e47625eac03f17a931de01f933a8f6300fc3d84c69807e481a3dac03f0f69318e01f9208972f00fc5cb4c53807e469a60fc03f22812f9601f915697c700fc8734b43807e3a6259dc03f210d260601f8980966f00fc84b47ed807e1fb23cac03f0f2906ae01f81aa8e4300fc3904663807e198a52bc03f14ad2cbe01f8e58964700fc72745ed807e17b258cc03f1c811c1601f8704962300fc71a4aa5807e38ba53bc03f1c4926be01f89ae94c300fc72f4a47807e38720a9c03f02a51c1e01f870681cf00fc0734a23807e32ea4ffc03f13fd277601f8aa4924f00fc49347f5807e1fd20dec03f0379275e4eb855d1b95275e5f1854f17b926fea5984d92e59167e00b880d24f6167cb4f8b22932f33e44a7c55f171d24b62af8b788b3f1b9433f979f0cf619dc406927b0dce167c00b801d140a1acc49688cf001600dc1f6492d8cfe25fc213894f1f5a24ae5bc855d1935167ea56821f0012233c4bf43bb807e05b498a817703550d56126803f06aa07bca07867915390d563239245007e09ac0f783bb0b3e503c3ae87572b5624ac3928a9d0c06197c70e835506ae1e3417495c9006a043ca5d80dd2b7a25fc8d38940925700fc043826b0776167ca0781ef153a180c32f89412b05167e01f859f04be096c13581ef0eba1d5c48a847112422a94a268e3505321e3c0da8a2b12f65a42490c65b1539245601f89148b3f097c12d826b007e167c238891585221c822cfc1ef18522a7432f89468b27164c992859f1ba616c46e741c78b62071c93c92e32fe522b699a803f2c361c123ebc1c9017d09ee8d9827a8fa74e4432b8c688e7f003408693228cbb1e0c46a459d9e4231f21c5c1792ea225fa1a2cb431b910cc601f8eaa84fb002c00d849684530df40f4c25b04dd05860b0833b0fa60cc445681e90cba30746968d3f04fa552445988a7045109f613e8017063e0e2a114c1e90cba08a445d83452d8e)) (q (ReplayFast.packedGroup 6 0x1546fc8397006e5f2c1cb803707c2133c2058e1b072e055c28c89951c7e034c7168e21083a38e2267c39726e238ca0abce291c7e133c47289351c7e1bbc27b839726e238cc0ab8dfc89ef141c71f86ef072e38e427b84cf11ca24d4abd87151c59141e1cb8b331c51107622288fc872f0e5c20e8e1489d3115c0b0441d9c0e058471684571c710e5e1cb8e14883710147198e1b08e6197c71e8794872f26541cb8e21082238cc2028e1b08e60f2c71e84bf0bee06aa1cbce390882058470341f9883a2334ab4405580aa38fc4c281f9131a2624283839683f3015471f8985131207e44d3850b005a18ec22d90a707b507e60fc897109da25e4274898883f313dc26788ed10f207e44c440559c7e38e420d802d08b64d8402a8d0086f3179c2f18d99080a11cc78c405580aa106c71f8e3908b60de42dd851d0c7622a4710451d8bc615d46368da108e614742028e708b7700b431d845b07b6231448085bb119221e40fc8e9086f338fc71c8055083600b431d845b07b6231448085bb119221e44948e911c7e38e402a841b0bda1e7431d845b11520de40b08eb686f31f542f18199033e1f242f0857518da36846d885f50b9a12dc25c8c411b662cd41bc8cad0822058402c87d50cb258bc53845ed805a18ec22d83db119221e449488c5120216ec2f185e10bda3a442ba8da11b6a172c6d845ed805a18ec22d83db119221e449488a91d19106e47387090836015471c8e3f11fe2ccc2f68e5d1cfe0e5e2dd8397120517b671f8e3900aa106c38488e711fe2ccc5a88e2d00aa38e471f85e50bc21e6c22e85bb1206240443c892512524a1c7438069174e2dcc2f64b519d1a3c9c73a85bb16d624a2599c5212af123fe2768e2091cf1c2420d80551c7238fc5998f23099e23b4473887911fe16ec793957b1cea24a47464b338e1238e42f285e101a62d4462c8b330dfe36ac22e8b531e3614c4ac78b5696a717942f085c70b8a2d4a599c0d318aa2cca62cc81b1c513156a6e87db14852cce5b980551c7201b471f8b3321a92d5e2058f3e9667179425b84b918aa31645998b570d362d5262cc7d50332067c3e485e518b236bc6cf8dad0f3616fc1bc8f391d225664b754c5980ea316c34d8c5898ab170c0ec947d1e052d462f385e30bca17846748da91bb6370425b84b91bba2d4434d80751bbe0e5462a4ce981a61bfa5a9cde318ae1a6c03a8de1002e2d4a609c5e70bca367c6ca8be188e61bfa5d3cda709b236ba2f6c5ed1b4523462f385e11b8613646de47099c7e3a2c71c805508363bf460987091e0a1174784806d274e09c2384c02b1d52133a20dc41b1c7117b62f185e50bc236ac26c8db08837179c20d88d110f207e470044e98bce33a202ace3f09e22f8402a850b2a4655e4784405589e238e471f8ba70a165f74abd80e31a1a3bf42ba805509d25a5c31187090bda43ec2fa800b2cda174c1c990aa9a1b179c7458ce988360e5c4684ba799d2142c5d34ce989e255ec2878ce89a03058475e4cf38bca17846d54ce9903639ea5f0c5071c7d014e02985e70bc6111cbe38be099bf1484bf645bb88ba16ea636c5e70bc617946cb8d9909b23652609c1611d6526b60b089ac97c3178c2f084472f9122a6221841f119a22a25d3c4f71e092e4e32195d496d721e44814b1f901e2a2254dca9b19420a7c67c441d88821072538c5e11ae617946b785e31ae22ed44078a4314e12c0e00b96ff002e0c9c1908ba6954f011c1098e1c946b401c7ff84551ead27c6b918c62930f39145108a06815f02bc0b090c692ab0f041fc8aa502824c2a2a5c54b0892116c27b920290ab073cbb447a390261b8a232d03108c915c65b283fa88cb406c205902487f70584ac143c183560fea17fd10112ae09e417f42bd857a0f04be6910687830af40cb97cd2d5e2b8451a82bd032e5f341c4d1070cfe5aba15ecb9307120c7c15e8cf30646337c3a583c1070a34621e0c4650cde0f0468b819716060af46798b9307120c9c636832319be261c6fb8ce906f622e448d8e590da911965c98389057a33cc1918cdf233e34641e08d1710020c9c6368197160637dc674836706f61de445a891908ca1c4472c87a488cb4bb41c443c187122e4c15e8cf3064e31b40648b1f2a6d0af61c4831f2e7a20441c4831f2662346418f8b9318265f5c636832519be0af467483c11a2a0ee41c182b9154d0e261c4982a87a70ce4b9e438987a633cc1c481970c0211940ef84c306724a521c4cd0d1a020f4c6798b9303be514c68b962b1a320e242ab8d1087130f4c6798e6f0b22065c58184a70ff21a6c1c48c132956210449893a90ae10e2634d83d319e639bc2c881971606129c4f88d130eee15c445883888ae31fe4498894d0daa1e8c33787112fa50e263a481971606129c5c983d319e6072442a88410fae066c0ce8571025e132c078838902fd0f4e0cb8b03172607241e983af117622d442089193056203c4c392fd0176343468080751826076440e96c128a6255468c4987832e2c0c2538d0092ab344c5258d1687a7255445d8841116e21441d4819716062e4c0e489871a2e398468a83d3096602fc18d819d00da04bc078815b18260764a664987972660a44aa88bb10820ea40cb8b03172607241e989871a320dac60981d91a02129c97e94531a19261e397861692ab0d8c1d481971606) (q (ReplayFast.packedGroup 6 0xb7c1728ecb00b23b8a03ec5232cd901664d3805900a600d406d86fb02ae23b444e82c105ee00fcb098e9480bb0164029818113560eea02cc059072e0152010c05900a601540ad87011bfa00d4291933900ba01f40108b1903f214fc77881812cd9008602980550a461c0499c8021003a00d403e97092cda17f41dd87db29e907e602980550a461c0499c80590bce018402f82df163214fcb848ecf1e363a8478b843f2cc101f60ec966c80bb014c02a8523006a01f402e81772cd901f602980550a461c0499c8021003a038c936803500b2016c053802511a2011428297091e35017602980550a461c0499c8021006a01f402e816d011501f602980550a461c0499c8021003a00d40de91c113e5008607180352cda00840b6817700fa285c09281bc82b737f42088e01063a056c0fc431d802e014c01a805900aa38cc4ca8e1b0c8e0314061865f124e1a043b0824328ba3bb478a961283f300cc02c80531c66265470d865f063a0f2c71081f91c710c76009801d27ca067e0248015006a05b40bb8e0282b713d47144059880a141a029c0530a3a016423f85f70a0e104420d405986f237f46fc85071c72116c23f851d02b612dc25c805882b7056c1bc850707aa179c6ca8c6d0a5d01666fc85071c72116c23f815b00a614742f184c308ea11cc0cf887900b236844078749215a2cba0cfcdf90a0e38e422d847f1cde29c40b083790bca36a46d6841d080e30fa02cce6f14e2058402c85e3033e1f2486084f7179634e459a819986465e3a0adc3790332141a029c3790a0e056c02981998a1a141473f40539bf2056c22c8199083e247c46083790a0e3a3c0298e5c8333056c22c83790a0e37e42f185e11e4e39d426b815d0b7a24044628e8f1d19056e23f84cf0b8216fc2c883790a0e37e40ad844302c210440cc850d1cc506666fc85070886058423f851d005a015438887d50f9e179c0fc8d951b4e1b4c25b8da482b711fc26785c10b7e0de420e851d0b22141c6fc80550e2201643e785e70332067c3e48e7509ae3cac22d8161187a36546d3815b096e12e43d3831d1d0a2532267cdf90a0e133c23f851d0a0e01643ea85e70bc606640cf87c902c2366425b84b91b662cd4208936a89af0de4283850d1ce911fe2f185e10bce11fc26b8dc488ff179c2f0847f1b3617946d58a6d0b0215ec2c885450a3a015438887cf0f92161c2c4847907e214f49f88d590b7617146dc83690f4e251445385ff049e1cec394862f14661a522ddc0550a3a15142bd85e50bc211fc6d585890bce366c23c853d0b0e17743d989670f021d2441b453d8a3615dc29e87b30fe9162623f857b0a8a147402a85890a3615dc2ee87b32dda17842f28dab0e921fd22c4c5870bce178423f8d9b0bca36acaee848b036a5e0a2c3c5e108fe179c6cd85e51b5615ec28e857517c111fe28e847f097d16062bd85450a3a141c02a85e70bca17846218c571896274c1eb8c4f0a361cc437f8be90b4e11ccaab457b8a8a17842bd85bb188515ee1bc8df90b760584760815d1cc5101e6fc80590faa05740ad8f1b080e19622a2c37930321c542f084d70b8e427423fc51d0a0e11fc6fc44d78a3a141c6fc85e30bc236c423fc44308b63cac23988a886f30de423f8df9099e141a23fc47f0bc2427426b847f06f201542f285e10a52148c22c85870b121f8c0d694b31b55135e23f837900aa178c2f084d70a5211646d844d78bc6178423f8dcf0a0e0f5c6d8447f86f2147428380550bc611fc29485231cde116426b84b714e205842a28bcb1b5236cc94288cd064634e22a2c5e52766161c27b87d90af636b226bc37900aa11fc29484590bce179426b84f71b2d135e1bc805508fe14a422c85e70bc6366222cc5071bf2110c22c8f2688ff0de42838df908fe133e221845b1e5511fe267805508fe0b9c2e182e505be4c24c0184d688ff0de49d98e6f08fe135e02a82b305ce384223fc47f2781133e2f184d686f3178c1bc85bb099e135c2a280550b020b9c941458186f216ec2a2863b00aa0b94173930930060acc708454586f216ec2f385e11b36147423984750a0e0f5402a854524da16044ee84648a8b147423983790b761bfc67944cf86f216ec28e80550bc6178429184cf0ea223242f684730a8615143f181ad0b1636c22f6c51d06f216ec02a8523099e1d4446485ec919b01643ea819908221bda464c5e70bc621e42398d9909ef290c3ed84f690f3150cadc85448ea3141c2f28cf31b5a36a4a8e880f0af739bc2f28d6f02c201643ea9389300a0acc2088658899f0de42dd85e50bc215ec6d58813099d15ee1bc85bb0a3a179c2f1857b096e204c5218d988af7005c00e80550a460de42dd851d0bce178c2f08d9b1b6211cc212873b0ea1133e00b851d1bf2179c2f284b72712133a1bcc51d00aa14a4a5f887908ea11cc4648df90a0e116c28e8055182613d41bc8f190af6101c4ee8f3a9193147443c84730a0e22a62028f1c90f3015435282e704e91c5625f851c8e1338f47b785f70bea06ac60f463b85be01522f6c5e70bc2366a2ddc5071bf2116c22c8f428a3b37e4283898508b626b2203c4070a0d014e74880531d19141e70a926900a9111e223816089ef1f644df44d79b4215745e544cf9892365c03a8b3e883b170c0a181d903150e5e4748efa82af1bec06d84d680ab) (ReplayFast.packedGroup 6 0x5cb9d80e78fba1fac073403d802e077428381dd09721f7400b817b010e00f4bd99559251615e42fe403d807a47dc0bd80c30972021c01e81dd0fba005c19d834303664a2c1d9827903ca0b8419883bf2ad609bcb6382d709e241c4ac1816104a247f4a328fe707b2089c4f18fb684a330a44a341e583ba07940cb8d3d24dd07962788d0320a505ee01e81dd09721f743f580172e464a2c073c33b0ed100f63f287dd0fd6005c20f960d0079025e5b28160807b12e40ee80170fba17f43b087e5083e144406180e7010a005401e91f903fd00f600b87610fca1f7420f961f0cb612e40ee85fd07f20ecc28880c301ce005470c803d2c6e391c2c8943f0e221a9c36286830d1a1cbc121826f05ba07ec1b183c5044a02c4ac1847f251e3f9ca32817b02c203540f2863f03ee21bc43980d111ca224c4918523073e025c2b9869d056e1ff41f587a7128a2234160828d0dea09422b9c0170d360a9444d855d1785148e112867507ae148a073c0170ec21f943ee841f2c3e196c3238511010e1fac2b0800d003632ac07393c5182a176a288c65b002e14422b0c017140e1446b9196450d890ecebc19445024a0eca1fcc7dd07fa0fe4b7280150a362d0c3954507ae760cec28345098cb61f743f5876d26e5141ebba8e6723ed10a665d8429101e12fa1fac5ad1999067e37f87012b910116022867f219e0cec022417ba8ca00bc23f404587ea01144068017003a429493f867b0dba05ec301880b009a067c65d868f08ee4d143a5829725e9067e2459247102d05ee00b801d07ea49fc25f86dd0cf6317c852817b101a067c6db89dd1466141c04080892712390402681710529141e25f86dd002e56342ed9651009a069c236c297278d067e00b801d24fe54643a5819f0d4a0dc4026417b87ea011440680170e6a11b49b886dd02f612fca8a95192ae2230c544819f131e49ba0bdc04d002e361487b8735101a05ec3b483c30b1e1d2c5f2446da4920fd61fa8490880b0ddc16682f087eb0ce41978045101a005c00e86770cf64dc436e8a230eb61d8463b878714660fd4202846d071e09ac2ed829516fa0e24ac1446d84de389c1784405806a0b8419891c1020a09bca458f3328650fd633d8017003a1d6c40686770f0e1d8419783f5006a0b84085968087eb13c429995631fce519423f802f0809067e33d8017003a1d1451d874b0eb63aec13195cc82e3085c9a941598e964bd2024c5eb0a124322022c017008a00d40ac867f0dba01240b8808b8a0e022a0b8c159002e011433b801d02ee05b40cf879508f6249ca854159901a005c02281590eca0b9404c4159803a1d1c2cc819f2b19016659182f0808b4294022801700b2545425b968c80b34294022880d002e00740ac84bf08da54dc23d867b26e201243b08c77144614d42998a332f0a0162024c80d009a158402587e318f9011600b80452ae200541c784912aa2161cb7c9128808b01144068599009205c43b282e3013105c6022880d0b325cfc3fa804904d6171ca028017003a19fc33b867b108e260c1d88a330ac253c4a9f91b50ba60ce43b08b7d220e351c8fe89cf0a224872024c045101a1664b9f8017003a01244c185610ae62c8c3b082f080932034022973f0dc5011602480172b1a0114702880d02e2012ca02804d27120cbc00e806d02b212fc81f83f50b920bc4591814125d2385c512864c8b93013440680170ec211b22e3ccbb1dcd16f6813841120b516ee8318f928b0f20342c38017003a19ec3b08757140a15822ccc7e30e9238ba2c4c6771b6e09c22c3cb110e021adcb724581a1ca3d922bdc017003a281435b88470092207a2b9c74b065e158633d867f101a01343b485458e4254fa29ec0950c9d14be86e91e523c637ec8ef452ba0c2430c22490ba8a473dd48108fe509f2553c2ab8b468a3b46d4430440593c640d420290288a0f0b848de44e79dda25fa26bcbbd175652045db44d1897e25fa134c26904e1133e044803a898b412c3cd904884d34d1434982690e1d11fe7ba84051eed11660218aa68887116c316443f82c258ea21cd5bf2d4907a60f4894086130c241888242883f191c5238680883b371c10f441b862219a411080151645101e00b801d14090e5e13c80c9141100860108598872b0084a414393804220aa1c6c02110c90de60108856834300840d0431d8042209217bc02110590b06010886c83f31b74262417d8c8e491203ec72f00fa139a0adc8052cf901f619d807c82af0a3c59b40dbad16388a03ec4d100fa0e4c0b991b680fb0e4c03e82f1259217240be85d101b6308c1c6881d0f2205441ca8173010209bcaaa815b21521e0c38f9433264e3b54a4c84c502ae414c4ab415b8c3a43620abd109219646148c540db8726308c00e80db02ae0cbc179805b0726060c98a8573008628a20abc0db036a0e4c01a8fb31d69036e611801d0102022496489f71c0901f60c0843880bf1efc25184a7169501763b390a10e964f4a02cce050bb101563238b110c5d014e8d8958480433804703802100a6383409685070a1a17942f082332a6621dc477856080a7014c719876100a9014e20885068043014c02a802100b254bc73640598042014c02c808100a6017c030803500aa58cc03e852b05be0b9c7828efd1d3e3b2c3fb8eee80b3015402e88e900aa014c01a807d1e0a)))) (q (q (ReplayFast.packedGroup 6 0x136c825406989d65594ab1400180d2000436f86dd0cfe179432488cf00160f7c9b880ef0c7209c41a78e2311861cfa034c0010dba1924467800b26e2277407786e10c7100060348001101e19241ef85e5119e003c9b886791e5a188c0bd822f04d207749c7923313e211f4a1d42698c92233c00785e50002203c1ef86791e5a188c0bd822f0012130c13483c30ed217847118599268a491c11142698c923eaa0bdc649119e003c0bd92ea845f179412140698bca19241ef8001119e003c9a68a2d2c1500062f28649119e003c00584c9097e07940009219269a1dbc4a58a2d00d210ca0adc805139501a61ef94dd2919000626484bf0146079405885e50c920f7c27888cf004e003c00483e326e2089433c96530486511491982711b6e08bc302815b0bde01a44ae95512c221f8411182f520ae09a48b48001219909a60b084230002111c84581bb23b500060968329114a228c4248875000207cc59e422f899209c41279445097e028cb2994f307be13c44678027001e002c004851917d20f0c1ff894b268a1a4c37687450e1e2cec134947b069a179c264848d189a2db4117900900823e3a117c9c70bda157c2ab822e8bdb154c34d8e5125ba2ec22a9cbe70aa62fba2f3c0271f3e010482f45e58c92233c005937104ee09c42f28a230dba0cecb9d45e58fca0d3c077957f2a35178e7c58fdf13c63f222f0c4c909865464407937d0e964ad22e4d591122a56120c5d31503151656a458a2b05310fd62ca8cad07ea33422c3d139217a44dc891882f226515eec168cd50b6632fa2bcc11f1f29137601b968089af51c447b8bd9092a2b2a1f2d7a7278e4b14af18e0e878b53dc50d93e714450cce1018242852b199c510412ba21e562c8bc40ef81de04ac2bc874b0e6a461a095ca8f0cee19fc35c8a230256589419982950d220f92095ca8f0cee19ec00b801d0d72288c51987710eb6260c3b08c77245a03bc278979f008a19fc40684dd04e2093c3488a2502d21bb4382832f01b209dc1b182e107ca31a42989243236a01a446785910bee475c721808d1a6a05841e285d30af6135c09585870b920aa42ab8c308b93155c56d44d789ae0aa45608ac729022aea2c3c1a10b0e155c26b82a91575068609a81a111560d2a2c3cd5105522c6a2bdc57b0b9231fc2c345d3873a0e641cd8d248b932ff4601948117ed161e64781a108ea22ac03a834b15c915ee5b08ab51712451c5bb44dd951e1ae451180ef2f3e005ca8a83e50d224df4a2543e5951e19dc33d8017003a1ae45118a33245a5e7c406816909b903be2bd8339151e19ec40686b9002e00742bd922d144619dc33f8587052a1a4451287050eb6260c63b8a331c4e5eb4bcf80452cea09dc17085c901de08840048dcb07ca34fc0f085f7121d17262bd8a8f2f3e011435c8017003a1d6c33b867f0b0e0a54511869104ee0b8433d880d245a28943828c771466389cbd687610b925e9c077c299035e03bc4b693730075172600483e51a7e414c4f44587865e15ee54786770cfe15e43a591871b6e4dfc97295cf062915e6547867b0cee19fc35c82951b6e0f0c12f919a8ae708d44384547a9b63c2c27f452b971253f45c341258a8e150c09288468a4715dc2bf85130a851446860928516865a8c49b8aab24c514261b58888888f4484836911d088e440a182c1fd12921f4418245078eae32ec02a402d805a00cc7a744f9a12a058227ad49b1f01136e811902886e300d4493961285db0e3cb3a91bd0112287a164c31f02ae492210ed2350f3a48da0abc4f909ea19fc18f84db009a198403e821d05920dc410b82ed04ba133c0ab42ed901a388c17693e686e31d2c33f83711ded0b2610e867b063e19fc0268017003a2814164874e89f319ec33f831f009a005c00e807d034a08748588371140a1c0c46143718e9619ec4068661002e00747118a3327ce389c176c0452659087633d880d09ea0c7c33f804d0cc2005c00e821d13a20dc412f838f05da18ba27ac31f0c12013226dc38f0c7111e66988c828247084c0914475a8ce0e321a4c6f902c2310c5b484db002e2b641a48c4709ea30ec24d809508ea19fc5fd9625185a1ff4193978e88eb005c56c84f51876126c04a8349188e11d45b481610ffa5e3c18f847889eb2da440784b728a61adc0d281a71d4e5e2c4e2867b0aae30fc3a48cbb02d10d2640789c509ea5f141a486770cf60ec436e89dd20d10d265b4855d0aae30f41a48c3e89eb2da42e5855d1879136e6218b69188a589426d84f515b231146168801064e072c0b086512d5220fc60881fb293230ea27ad625185a20045b4862b1172246c8cc91b31875136e6218bfb16d215742ab8c3d14ca30fa23cc3232322307223ad6251859107e15f8a0687f32a6c79b8af287d70fac27c850d20410fae7ba84f51ef90f160b08f85008214aa1dfc48d2e0615ec204428d89b652820f2c1db018a005c0739559297a00f425f86c327d200f425f847902f6560a0edc0e703ca05ec00b9233288a0a3435d84750d8626bc0ed955903663ad41f6827706ee006c16991f705c245f4b8589e884a32ddc1918c7481cf09440f280e6851b00f425f4251807a528c00b865b0ca607b49a686bf0d89079601e81e50d7612fa0f2c0170fca1f7420f8a85124105ee01e80172e7605ec3b08a852e7612fc35d850882f7) (ReplayFast.packedGroup 6 0xc8c3fe88d31f163f247ef813306d905d68d8882682971a343488a2281cf094423c8ba917424b742d4939b18362d745fc40218c460024007800b23e600e401a802104ee0b6c173944529da005c073814b05fe1574871414b8486093433090b10445039e13b83910196511413c80a12a4a052c85881db0486093407393a504be082c0ba83ca8417093433e8a2d0a9215644eb41db8142032c3b597a703b60a6203bc0d905fe082cada4021806a0024005800f23e6188c315802104ee0e0c9a380770e2d082e057812917f2301c1578ace825316dc8a440af95ca32241578c928153184430d8219062d01de1068242804318ac3118009001e002c98a8035001a5f342ff9399004201dc12f80af2886082c05487490252078426380ad29324804126867d07b628440de84e3029d082e01a80090c4618acbe685ff2732008401c9270815f0024311862b2f9a17fc01a9399004202bc804800f0c4618ac01a80092f9a17fc9cc802100164c5439782e715be3fda094c00f0012203c1058b1f07e22a72057c009001e002c31597cd006a188c2ff9399004247cc01c8711015e04a42118b1f088e4722094c71101522c7c768850b169502be0048623006a18acbe685ff2732008401c8ff880ef002431180af006a18acbe685ff2732008413c800f00164c5401c802701e209b49be82db05ce20c48048ff901b23e3c320929910de21dc4398883106a224c03b40af844a181203bc2b51eae3eec7f080511c16094c0fa84eb00ed0086004862b2f9a003c005931501b247cc01a80f108a602bc01082af229659ec1d68323184204a46a543ad96e204a45f84021875a5f3406c8b130c762ae45658ab32cf62b342db80210d92259231dd7cd01b20c8c569967b162a04a62db93cd229102be0068009001e002c8f986230c565f342ff8039006a18ec9a380af0012003c00591f3177219e4be686230aae157c6be8d7f163e2a741739712815f5f342ff863b268e19f412185590aba153c5df8bbb0ace2c7c1cb81290b9202bc37f463b849a4d1a229d7cd08a6353c2ae8baa88a734ac1578b0e84a32e741288c888797114c1e5890e8c57188c004800f006a013453d827705ce18acbd3927e8c571d2c8c34623806a354a30ecdd5055e35fa302d44723e917fe4a0824d0486198411145ed8b922c7a016c02d04023e4a2f3c1611f95087e2f38f57009a198433f80172b1a03bc10f45e79f963d7c0b045e1a4024b14a56445388a605822e7c7f5264236dc3b444678e960ddcb4c82c508ce58e49ef8ef72641166618f83859cb61dac9909573097e11948dd880f1549075e1c288050e5e0e440eb45938e9628a22c5c723143a27722b0c5cf1b3a126c59c454189e25044435453994663c2a297ca0b018d04ae09590b5220a1e74886950322ed13563fe854109a913de4f98025014e0fcc29c848a819f123400b80cf01463afa275c7f90d3656ba26dc4571fb911b6a56971f09110f9635286931c250e2624697f92c450c4e0b08fd4852f575479a411b8096046a0f5d5e71ffd06de1198fcc82fb1b5442194aa824304845ef82a5177104860cb9534823f09ac17940af8cc207b42e4875d0a0e2774bc189bd121d010608f80af07ca011c35081b5034a06b417782f3061e03947f6838f06ee0e44b4e95630dda1c2c58f85dd008243842c5859280833dc42ee858b0082164c01791208083162c2c99121008247b208fc0af07ca011c3508661023e4b9c110411f815e0f943508661023e05f433e80af07ca011c35081b5034a0834508874503d604820bec1a50cfa19fc05786a107ca06d43308799023e0834508874502fa1c34a8c80011daa14bc88f417d8e8a069402386a102430f0c0db411f834a06b49738a76815f1cd405786a1008e06d40d281ad0cc2047c53b821f024e19fc7e5817d018e53bc71585571609047e0da866103da24543938296815f011c0d281ad015e049c09097a70252318a057c1a5008e02bcbd381ad18c6191c0da8a110c4619840f68a9c815f191c0d6866103da047c05783130d4206943ee804725b2047c1f2866103da1eb423686bf153a1af42b083891f9511b6350888686271c0470c851b09de18bc3458f0c815f0c4c32381b5034a19840f680af0eba2e5a057c75d015e0c4c3fa866103da0154348811f008e542c13840af86261fd433081ed00aa1a4465d864713f628cc588811f07ca011c35081b5034a11b4508827125b2281c26d84f10bb602ba26dc67f1f961cd4b57446d83da198418987f500aa1a4402381b508d90f96350804701ba0f6c26d86610442049c1f280352b7a09c40b09251211255f493843e581ba011c35083db278e28641f2864723ed0f969e381ed07c9136e9e381ed0c9200e41f2c02504ba0f92211c4c928923ffa1edc3db2b1e1a8493886a108464022223d55124e10f6e02380dd0d42563c0f683db004a00d47ab87110cc2111cbc2896b20021bbc5518f8e888f1a8493843dbab1e011c35081b5034a0f6c505927108674f2410143dbab1e08943508c7b1eae013c7c782010c863e8c0f9815110ee58cc46384f107b63fe2211c0470cc25544bc292850b9104a63238047036a083450881290b921c0437f43ff872e0a5a1f1cea321f10d3e5da8bcf157e52445e2434d8066543a018c031005e3e4a134c64b10dd08be2df84f682f7)) (q (ReplayFast.packedGroup 6 0x1aac36b931b2bb616a455f81d5178d091603680d7179a087c5e7937d17220ef40438abe8317035c5e6821f095e2f3a06bd62507d22afc12c834901ae062c5c8829103f62ed410f8bcf02c20efc5da81cf043e2f3c4d18161275626c418f83ad048a0504a1392e9146d0a4610f8bcf0d5a2ed425981611292224442093bd2565062e06b82590692076410f83e902c22f3c55f84b31faa130cb128bb502aa2f444d1947529324df41488bad041e093c12e877906ce0dec45988a727a25394a038bcb2a7a170c036818a81af09641a4821f07d205845e78abf09663f542619625176a035c5e38b7b0ce619447ed8b9126e64df4a4c82910e421824b854259843e0fa40b08bcf157e12cc7ea84c32c4a2ed406b8bc702aa2f443fc92891172246c12c8b7b0ce619447ed86d917224dcc353937d29321c849ba425982c205545e8836b0b6e087c5e784b3251222ec96b806f04b2108c5c883bf86760efa12cc16102aa2f4494488b3111a0dac10f8bcf096626844d287cd0ef21dd43b993db0cb22eb434c867128ea219c5c8888b04b24c0a1f4d1b32c4a2ed406b815517a2087c5e78161178a1aac24c967f06920dac32c866f07b75ba4558963087970504162925c858331742618fd481af0f2c1608abf2c4a2ed40e780d7043e2f3c0aa8bd102c254541a4928906d63a6c5e283db172202b41f486590f9a108e10f8bcf02c251d43f48bac87d3087c5e7866f0ce61dac4798b7a87b758945da815517a254541a4816125120f2c1608abf043e2f3c32883bf16f50f2eb1282c101ae54541a48bb502aa2f441b58abf043e2f3c18f81cf0ff2058419d8b7b0ce61944bc78f110cb213945c842c185825f345da42c1858254541a442c183aa0e641d4821f179e0f2c25c8bc50d56035c0aa8bd10ff2058419b92890cb222cc337880f1bfe4e3c5e585910eee135416087110e7a1d921e5c0d7062507560aa8bd106ce0dac5d683490216075206bc48d2f9a2ed406b94cb0691035e246821f179e12cc55f81dd09e205545e8816125120dac06b8bcb0b7e17ea1c3d37d17210556402838707221cbc8559753149e1e0c5e58bad03ae0c7c0aa82b3103a174490e4155976a087c5e781610d3e22cc453815527a10efe45c891b1166223440086ad129251b4a944387870e087c0b092ff260a41e4129c4c91fa9087e10f881504a658945e642538be24d6c90e83391dd5087e1298bcd043e2ed400b8abf1346058425883bf256e39dc45d935b243a164447097d50e921cc4bc3845329b613fc26c94dd2982169c1f384171d9a2f121dfc253179a087c18f89db26b50eb65da8161175a0acc1bd807d17a1094e00b8abf176a05841df848d096e2f141d687490e962f245cf83e904a62b845bd43ad802e0efc25b8bc5091a0eb410f8bb5157e02540b0846b247e2f421dfc21f0dc90eb61d6821f063e46ec5e48e830a9e2f1a1d6c21f063e4644066421f87b60f2ca8a8423043e0c7cb05421f87b60f2ca8a821f065e0f6c33f83cb2a2a108c1a486770cf62dec3378bb502c22e7c1d686b90dba5c7c1df8fac875b005c4098b7b157e073c4d1816113fe1fd45e88a3308be4a241d68b90884719fc3a5875b019a087e190821e87b72ed45e6844708460f6a229c4ff0a72536a223c017157e058435b86dd178a127c7ea44238e9231321edc017157e12c433b867b101a268c0b089ff0fea260c5e88a33175a13fc1b3939a87972f1c55089a3123a19dc33d8813178e19fc00b8b7b0cde2afc5da81cf134605845e887fd07960edc78888bb03f6210402689c9178a12dc0a997df2786426a1e5c7fd102619fc0b0831f02ae03341a486030e960dac94485b70d66546445a87f50e2224643b887a6875b22ec42088b710fe2dec00b8abf02c2272411e8bc503f612dc0c4411d8d5a072c9fe86f71176102c08e4373a3d620ca1b6c3e924490c860b08317000249acac7937300120c84bef8b410c02532c40797f90206146429285bf0692069ca05876923ee5544244836d03d62ed45e88abf17962f2429e8bc486db000481d856086430c5c9b893732b1e0004324832106da1f643ae8805101a0dcc0b081eb179a2ed475683632736151c626437381963b521b6d26915123132190c317063349ac00693732b1e19244089269110e0bbc75688850e0e0dca18bd2690ed509b6321863f2471094e04a832113925e3c41c87c726f109262398709097d082e34d8e5e83eb024c0e788012eda590c459866f111a18a412441db8d5a20e4420888d12620a2ca3686d88267073c0e48bc081cf35d42598b20804f3f3c3168f8a801f131c00740058c460012007d24b1fa90016002803511bd0016002803504e2002c007868d23f20fb2007c005048600d4138802704be0934112800f0cfa28dc535800f145a00843908039006a002c00491f3262a5464ade95832e060c6488b85ef0bae256c613910a804f001412682430cc2008401c800904464a4cade4005806a09dc16d800511d611c400497a72526002401080392b79001601a8271049e09dc1b180210072009c007800b001203c48f9931529c659ec1bb82db05ce3f2c00280cb091a511485880e702532c7cade400581b2001409981290bc504ce7c58fc903ea3f7a002cb6117f20c8c7a98fcf1f163f747e48fdf08b600147d14129825216dc5728c8916ee) (q (ReplayFast.packedGroup 6 0x41fc4a080c10a8e2bd466b8c93279a451a1ccc54715ea32c46518cd706d6054409b84812a62216445388f1113232e405686c326fa4f7412794e0871b151c658962519460dac57a822f19920e341cc8c93018225048b6439980ea070ca28438d8a8e2bd46588ca306d60e640e1837704d6324c09a846909024b849be8cb9012a0e3408c8b8680f303dc96180788a8f151c660855d1de5151e2a395011945151e39a83a90a92334c407854707765fe458f876b2b260f0c6428001154a49c22a4c55f1de5151e8d98cb919620c7c7798539101e54549208547180e296c66b4547901e54549208dff180e335c44c8cce8a7b09fc65845398aba33021e8c3d1251112060588941194632c43fe827f090107d6153836b03e910e63a2870e842f0024009821714510d061a0843930210a8e9278ced05462c721fcc53901de0fe229cc80d24f61b9c13b83450d664dc49158fd525b605821fcc3f9101a49ea211c67f295a108a1fcc01707060d8c33f83451faa05841fc831f0cfe19dc329859f1f5a09fc95e408b85c2022c13b4525802e00743ad898289ff1e143c4871889d71d34ac244e58b7e46cc21744e39eb63d9c96344c78b7229d21fad6330042277a1b9c62713c20dca1d8c1c3052701d4105427f817201f405c827f0af61644a89427f8172164413f83f502161cd4bed916e84ff545405cc3b101721fc413f8c090b420a4c601427f876202e42dc85a304fe33421d8c0b912fa2ffc2dc8cc284ff02e43f8827f05272d842b1855709c509fe05c85b90fe2158c2638557171102e6272827f0b6a02e495f815b197d02e614985911cde164413f85b50b4602e41d88aed00ea129c64d8cc106360c7c5348ba0876309fc2c885b50b4613aa05cc3b109d62bb403a84a710123a742fc8b7f0346069c25b9393196a105c3528095017220e446d943d26fe0af2275c3b10f02202439687b8876332f457884a700ea2d0457883b1096e333c2759629193d13ae5c1831b063e0c8cc0b8c8087632e0c00e84c30aae33143968b1f2faa0d3e36e8c7684ff1394602827f17fe166c601872f16e509fe2728c050b225dd40d2962917f2266456797df091a1cb45b089bb0aae300458f97d30e925e0c18f8a310002295c4fd83b104fe301c1a7831a89cb16bcc2844e3980208bc60144c799a208bc66543d1aa564eea1ddc74b0e6a0cbca8c428d844a0a32091c377058a0f440f38123006a0524a3f8a0c848b16e4aa4836b28b506067ee82351f3d05de98684c6811705b401a808a82db021c06ec0dd008a060ca8984c881bb042c06e818112e503760c089ab09ca09140b680dd065e4dc4b1a897e82db0cec271817702da06f477a8181135600d40828a2b014e285c4a0800e848b0b9401a8181135605b40bb84eb0c22186c8f384ff0a4a2c641dd817702da06044d582450cd914960da80dd065e3954b1a89810cd913fe0c089ab09cb297c0c089ab02ee1392275c181135605dc2758a5f09cb1394bc144eb82ee05b419d8ef509d6387ca5087e689d70b94a16817702da0cec0c089ab145606f4185829889c7138c0c089ab006a1d248e083bb29e9139658c83ba89c70b940b6817710fa4dc46e9897e898f3d8c729905689634df425f449fad460bc2012c025041e28f2244c78f0fe9117e22b8e6887970ddc1e544538f16413220dc7db0835111e00495d2884719fc3f941ff801207fa1f4c327104106c60d781b081531884054415b8e5a056a1dfc0332de10cde0e08336857b065c15e43bd900a38da0f8c1f110b5019e0338582832313c40c84007806e001a1d6c01729ad0e1e92f87f485870b0cae240fd854a03f2195d23b06550d3e03685d48523225c9184189a98a48040c442758d3616cc12cd3652bb509164c09314843f16b4b3341d58ff65b0a0c5c7250e6628420aad28906d651644ac40bd82c2087c5e7815517a2035c5e697cd176a02f41a494db0ef502f60c5815517a25f345da81d5048a0d9c5d6825b172202f406b8d79179a087c5e797bf260e59fc55f41d5817a5f345da80d7179a05840c5939a817b05545e880d7179a16a45e38591017a01b412c40bd82aa2f440ea87930f42035c5e684ff02861644a4e81612f9a2ed406b8bcd274222cc45388bb10820914127821f179e2afc83c80bd14fa066c1488b9083ab0914be68bb501ae2f340aa8bd1043e2f3c0ea8abf069e0d9c13a8bad00da096c1de8b90869f035c10f81d520f22afc0aa8bcd09fe0d3c03680d7179a05545e885a9178e164412c434faf9a2ed406b8bcd02aa2f4410f8bcf02c24e8453e8b911166229c3db87cd048a093c3fc93e103360a461a59041175907560c581612f9a2ed406b8bcd02aa2f442d48bc703aa4e8445c891b116a246427f8d79043e2f3c3fc95db0daa1f3433787a50e222a1c626427582aa2f4406b8bcd0b522f1c2c883632d710916122821f01ae21a40b084bf1fa90916b3f824505220d8c13a429181ae087c55f8bcf2f9a2ed45e68161274229f41c34259871e5ae2122d7cd176a035c10f8bcf02aa2f443fc806d048a021c55f907904b20a449a08386852301b4122815517a2087c5e7808704b22afc06b8bcd0f4239e41c34259957e5f3406b8bcd02aa2f4410f8bcf02c22f141a794570f422582122c06d01ae5f346bc8bb5179a05545e8821f179e05841228bc510d2) (ReplayFast.packedGroup 6 0x480452a812707224d343e08be92aee09da0d0d2db12be4c6206dc0db0add065e953929881bf0e447d940db8dba005c00e88070cfe036c0778c77014f4ccc026400f801e01f40cb400f801e357c04d97cd1afe2d2c30e8dd706f622ec4208bdd014e066c02f84ad0fad029ebe68d7f169618740078d5f1bae0dec45988a70ef211bc0cb81cf0136543415c80df071e029c38882f102da0baa053c0a71095037e0078d5f1bae5f342378d7f169618741bd88b3114e543415c88b710a2065c04d81b901e2037c1c78bdd24aa424c0d040df9abe0dec45a891901bd06e66bf8b4b0c3a0dec45988a72a1a0ae445a89190ef2026cc0c859107324c7a06fc59101bd065ebe68d7f0136003c6af8b4b0c3a313c9d688bb10be065c2348dd68343073c6a08993022e04ba0cbd7cd1afe026c0078d5f1696187462793ad1176217c09a90eb100a1cbc02f95310b2221741c882ba801f026cbe68d7f10022d2c30e84b3032e003c15e80931bee35040cc8bdc801f2d2cbe6861d28ea003a0cbc09b2f9a35fc4008b4b039e32fc328883f057a36f4a4c81fb07d22f7206fd6b700bd029e34d805e81372f7c5d7809b01be120405396251b01040e2d7819681bf169c06f831f0752040c628809b169a2a445ef914b0b361d2c2c18df72b6235841b28135072a376440283910e5e07d43dd419f8cfa610206fcbdf0e6e1d2406f8dd9100a582206fc33b01362d343c880df1baa203c0818c512a9222d448c87fd0e920ea45488b1f2376159c3888a371372374427f87f50d761af46df83a52b62237206fcdd90206314406f819282072f7c5d78737013641646c080a709020cec40781d9169a01f46ec87fd03422a443a48b1f2376040cb6085670e66067c33c84c3143a11ec2e78bd526fa4a1415e95b1229647720d0c09b0b962d320cbc1d105a1037e04d8b4d0956017a04dcbdf0e6e2f7c0cb8baf1522026c19d8b1f23760ecc2e482428137065cbe68d8101be026c6ec832d2cfe4a4caeb8c51057235844319548832f017c04d8dd901be5f346c082ff034237540ee848117be072c3fe83b70aae3734459888d032e203cbfc91b31b7e4e3c96085111a8506862518aae81bf0c7c06f94ed1b01037e5ef83a9064e452c240853b01be375208cc13503424ddc23a40df97be09ec39b409b97be533c6c081cb00fa31442af8dd5100a5fe4a30938f032e12e46df809b0d62017c1cf827917be16442e08dd1026e1064aef85691ac2045c08c8d430372373203cc7770ffa072c09b836b0b4a0f4412a855300f20592053cb4d05520c9c02f85a118a2029c6ea84ab155e1252053c5a118a22d3419382a9039e20746ec87fd076e22ec42088b101be36fc2da819b01260af42e8848d014e02ea2e8c81d1bb20764be785fb090e37442c88417277116d61938b4d0552073c2d08c51103a37643fe83b71176210405395108b43017c5a680750ba1125603e8dd8814f2d342da80df014e36fa06fc2a9039e4bf424a805e814f0c9c15481cf18a220746ec87fd076e22dc42881d900da2a4402f85d51ba216841b183671ac24da40a0874301e2042405380df135117561c792828b43073c3fe83b7117622c42d0877729921154224951f08d516d62da8b4c8ba30c9c5a682a9039e2ebc2e8926511724a241d78dd906ca358439783a28ba32d3415480bb0b97129c02f424580ea09122dac07500bd169ebe68d808b37024c04a82bd18ba36fa234c46900bd0e560e7877906f60e54459458395220c7c193848102d651e4af7825f146d15963e287cd0db1154e1e896c90aca15aa24dc5530abe3c7a1a7d5471fb103f665080fd18dd0a46148801727190b067248fc883eb1dfc3be8a37214106bea6c94c71c2503a60d781a3124e03a4178405f869e0cec05e83210b0635b424d8b3100be3694259834f044a05840fa82c12c8234da0fac5831ada126c598805f1b4a12cc2cd8349069e0af4bcc81f50cde585c6d3459b8b36126c59885831ada473c02f8da5069e298c2ab980b0ace367c26191bb163e19bc51b97991ab64df415e449b8936166e19d834e8937017c6d2849b093236548d991ce8937065c8e781611faa12e46ca859b0136126a2cdc5831ada166c6d3967f06d60d222cdcc15069d126e8e781611faa12e46ca85831ada02f40e5819700be36949d59643117619bc470929f2376367a02fc01716620d3c33f859b00be126cbc58d948b37160c6b680bd069e19fc2cd8323250234da2cdc0171662160c6b68161069e19fc531921d2f16365404a846b19ee369a2c1c34f0a8e557c6d1457b8ce629e22b1c4a125f91526be08348869f0d3c90e45478abe02f21a7cca902c202f4b128d6d069e2cc400b91b3032e36946ca86ad0ce612643a0434f82c258946b683271f96298c2a38da5236a365424d80951faa11ac6d3834f07b5151e193865107d212f415e81fb29323652262c4c5208911b63ae8054843706bc92940438436010c23640498bd601248ba453d901a4f8a29cc08901024d4a240cb87022a14e21ccc711301d0e3635e91f70d821bf208ad4af0a7a04542e685cb071a301a08ace6f19460e6460381d9103a335c085838f022a53e480943999cde151c7ec894119460e341cc839120250e660a8854715ea5b2c76b438dac4a0e6466785bf19ae58941cc8ccf071a32c42a38af500ea))))) (q (q (q (ReplayFast.packedGroup 6 0xf843099051001610c40038ea4818f2a941e087af0afe25542ed409d83ba00fc0a7809d018d053e01f84b9002e053c3b0934d000210c40af81bb8aba02f20afc8e30a9648520a7c14f0972057c17283ea82bf203cbaa8aa508c9053e40780e9007e12e4ab9957907be0f84baa861300121074218814f1701047600b811d0179053e0588485045642fc0dd8de8823b05842408c97194e047463540e9807e549206fc1cb150100fe0f8952f007e0874074403f83e249f4308803f040e50144cc97cd2a5e057c06f808702c201b425c801721c62fcc0e0880f2fa65d543298aa5294212042ce820b174a0ddc2ab899d234103a60f8927d0c22081c01f952f280a01fc04380c323724f749d2830b04d6314c0748dff029d07c6042807f03e2314c25c8fc502be11920f8c15f007e037c03f8087002e5f3419e82070186077425c81f105c2249c17283312b1209bc3528dff2a4e50b4229814e83e3057c06181dd03e20a541a8880f2fa631a469e908086a31cd40f8429582be077425c821d2eea146cb728464843b1f743f5815f0ec907c600b80df2f9a00fc17f83f1040d057e01f80df010a01fc04380172f9a0cf410380c303ba12e401e87610ec64d340d980010bfa288c3ad81f10766057c629857f0fda019413782e10f620f3a0afc03d007e037c10397cd002e48b4871855d0002005c25c97cd03ba00fc103803d0ec6288c3ad80df00fe02140f8922d28ca4a3c19e831f00820ecc3b0912d269a48ac0d9816101860bfc4cc8d3d1bfe49bc3c784ef05ae0cfc7f3815f23fa120414a859c82bf0f6422089e302be48ba06fc207007e077425c8017043a00f43b1800114461d6c03f808503e2560a032c35700ca1e3c8dc80df14d507c61a1934d0a26109cbd98fc5024a05a4a8d835103e1087610e963084731a6c12c421d8972021403f8fc5101e0874b74927d25e624e210ec4b907b5081e01f8017040e19bc10e83f709ca08e424086cb2acd13961fb82070cde44448e443f7807e0874103866f0972005cbd994a1090216643659006843b12e4103866f2c6246ec40793211549081e103821d07ee465475283212dd10fde10e803f097200042729582843b00fc25c821d0002139493884b9007e0fdc272c42702de2c7a1fbc017007e021403f83f70b261d2ca9d876e87ef000400b803f02c25f341fb8295160608cc1cac69b1f3d0a566dd8480843b203c8dd93210ed62a94a978464840f203c01f84b9002e0184218842f1976184c9a68dff0e9249141038599239100fe19d803e83e30194137403f849a00f412186610a4e01541c8961f010a021c06181dd2eea159c01f81f1072a176a02ac2f31b6e09ba01fc5f5007a2e8cb0f80870186077425c866100aa281c01f8d3d18d2191c3f0821d0445015633084b900fe13942df85f5007a587c04380c303ba005414a8dcb08a6015429384052d39149e121961f00fe021c0ee833123e626048ff85bf0a4e5cd416d826e8a4f16fc294899f1b9507c617982ef06ee07c210ec667130d00e62cd901f078a23a42b7833b007249ac2d388e92eaa42a4abc8527202245847a8821c8b4f55ecbef456f807215ba2d0ca0704ed166e80f88e900720b842b74583a69649acbc3456fa4d61daa290c0390a421824b3645698c6a1c6a2a6cfd50dca091c1ffc6cb09010f162a683c505c257aa1e2c54d203e3eb4a6f95eb13560b5c3b0864919be0f12041d0490106404218ac7570e4a245418a83fe8a9b15a4112901f29be3eb432486610a99131628c84c50c0d15a67cc8285844a537caf58fad1ef61d84999904b05ea0c1c49482851fd50146028946f23e1153607786808a8b001483e441fa8d6496c71243f783ae2ea21f8c33b0a9a12543b0856f05c609bc13b91bd13561d7c39787490e661c9424897cd1a4e18bc240854525aa0214b3f89f329ea0fdc1f884bf083e4e3a2a6c569092a1d842b7833b09e20b8c19c826f13561d8418f87e70a9a1d7c39787330e4a12443ac8d272b6a50040f488f90902358c3fa855112f61dc40b0897d1802327434d88228adf43b428684f48a9b005c2a691b3268652845c04569892a1d8423245459ad21b3a24ac9b7092a3dd229dc045090112564db850f2051091609a824488f703bc17f42a781260a9c52944758b720962237c1612e1511a67b9906505650a8e1518ce52ba20a8c6aa4419849249c21dbc3bf25310e967ea81eb1c550e8e3b0961f06850e6634d85ad270505263b0814883df19e43ab875d0ec207bc6ad876c872b13fc4ee437b8cfe1d8402680ef1ded0b460e781c515b90aee01890b884f705849ca85b9068105ce92b9048829305242f3416f8c8e197c34086dd0a8a01320a4d00702de00047fc84570882400c0a48ffc82df3ffc8038a3508a21134801956d1ff105260008fcb02c23d7c7ab941b00c244644ee40e3acee13cc0718b7c81bf0e440a486150c2655ac351816f048209dc13791bd01be56aa0b7c1b90f8209dc1378613029256ac14791bd0d4655ac30a817301be1a8430682f1000a00fc6ab8a190f6a17140b740dfa92652d406f800514190526330827b06fe28543e086132ad60e8c30b81ed0372507c13b84c9018a030c0428a5d1cd60524025895c84f71e0c1bf87ba83eb1d2c99941b981b606e460a9686837306e41c8824111f506e606d897f0406) (ReplayFast.packedGroup 6 0x2564014931081cb59fc00395011ace010402387ff091a03942f9890d1236049415580fc824b39dc07ec3cd129d03960928017044a038c0038d67091a157c5e1857b1735038e2ce85b117e5027600b939b064e44ea033c32725422dc2023c0412a02089400d8017008e4facac14047891a59fc0209501008e069411294ad1d6a2c0c04e404781be23ac06f82252cfe006c003801703664d340f280e5266652b43b78661278e37d43a596150e66011c91982c5097e0eb40338e132962038c296809a81cb11c406fc31f2a020104b3f848d013b157c03cc01716e22fc40c98bc080835f34b3f8007008201e404e8ca1186a36446b9869b0b7219cc06f84791b2230d46b985b920ae17742ec9477138d037eb3f801b000e415c813905b200e17643b087630eb6079482f87f51f3e112c2bb9050818f028400d867320b6401c0f2832f30124a3a04ec0790082001c04e8cd5018e037c0038bef293207ec1f440c7800e01e404e8cd500822fbcb3f8d67064e0aac246857b1a41027603c80412cfe001c246801701ca30141b580c7013a580c07e409d82be01e4b3f800701ca30140639549116a246445d885f06d6010400d809d06ee0304140916322d63334afb915905b20b5c52588450a0204aa04ec15f018e001c03c80e52cfe3014020848d241a3244a61824f26fa0274657415f80f259fc00380e5180a031caa488b3114e01046b380172df65b1c6489415049e09c4036820b195d031e03c800701ca27ac00d8017063e11e43a5815f2df6085c2bc8eb5212608641638a0701d2002c13392c5153a031a0afc079000e0c7cb3f80e5180a0dac0208d67002e4a2445c891b2c0659fc003848d04b21b543cb95c481cb0104b3f80071ace123415580e502be0c9c5b780bd06d611d20afc2ab091a19cc91e40e580820aacb3f80071ace123434d80bd064e037c1f4857b03f65264683409f8d3602f2006c20f001901e619d97972c3e090c0358079035a06940da804718c626d449380e503160bba03cd79703ca0cec121961f0cf219f4b3f8007001a002400a809f041e012c03c8c53075a057c1bb95ed029a4b3a0afcc53018a079400d8007002e1ed4a588a330afa2774b4a84f31c9e2f74909922680f309dc1bb833b04860034025820f2f2e09c40f28007002e38c44ae400d80d65e5c0f2833b0486587c33c867d2cfe088c0508a1103161d1403c800d059e0bac17781070786455203cc01b092e281c002803a80d70cec121961f2f2e19f400d8007002e1d2c109806a8083006c0038017155237ac6c780790676093412180412dba1d2c109867d00d715e48498819058e281c91980e904ca10a40354041800e005c6c7967f18c20dac19d824303f60934aa488b711662284453804102be3524a828de1030235941bb8ff68303505412795852f05057e6fb8181212501e600380171bd6363cb3f8c6117da120419395491166229c03c9385000e005cb3f8c612d8e3594a0a824f096101e600b967f000e31846f58bed09020c9caa488b5123222cc45388bb1162217c45b8851003602c403c8de70aae37840af8d4914e60cbc9498181a69235920afc1c1022e04bc2ae80f101361cd429984cb09b25b246f3414f843e0d22092c5b10b5a0d2208ec33b1cb503ae5d4836704a101ae76e806a81d34d4c2a2803a81bf001c25f40c783ca2922055c32319c5028e1c693a4813b09fc73b8b8501be32da00dd2690035018e0038c4d0936001c4e3848d155e005c6b38b6d00c616e41b582591dfd00fe8b88372803700fc00d833b000e12fc0518001002e500ca22809d090245bc29b962d0e922fa4b6282c30bd1027601f9445000e12fc051940300360cbc000833b2f9a0c7ca50803d24025e0c62689c716da018cb3d849a80c7001c24680170d36064c77f403f80360cbc19d8007097e00040629405006e49f430886130c3200fc75894a1007a4fd40d7858309361e6c1a7403f800e12fc8b7912b27ea02ac503403d8302416a00dc001062d001e01f84b921aa077401f84b9000e48cc28980010ae1001e00384b90709001e19d81dd2eea005c03181b3000e1d2425c8125007a288c291933f06864d343b0801b013a254c3d8849e813b077401f933f013a00ec2ed97f7215d027640e94cd0f1d018e0ee9775000e006c3a4880f01d200fcbe684b9002e5f4c2328c8b2c420924031851b168614fc4b4872b267e31c4bbf83bd03620afc171942080c71194b10918d0e9202c47988be90cc606b439a923f05ca0b8ca10803b0c6e16ecb2b85db1e021e34027859708d1006e000847d2fa5001e0ee977501d200fc00b800700c600f49a68a2313de006c1f64063897207744079775000e027400b80e900c6119204ecaa5078203ac4f740638a325fec456400783ba5dd4407803f0972001c2788dff013a018c063814f08fa04748e1858123122a8c37790511d4a11242059220823b03a404e880f03ba5dd40a7847d0eca0c34be684b9063e1234a50811c829f031c04e8464818f00fc0ee84b924660f02031cf6f1c7a10bcb4b8063037a004c00d8386813b001c6ff84b9002e19bc9a68001085a545418f80e9007e5f3425c848d002e2d9405e8349066e02742ab8dac813b53a40b086f7198d001e0ee9775101e00fc25c809d00be001c01e800114463dbc5b24007818e1194ab983df1036)) (q (ReplayFast.packedGroup 6 0x1c01495eb0ec2537a014c0071f3220a443988930082257c03f81732232011c1ea801701623f5402a901104d60b9c7bd80611ffe0194b3283a30c8e579c28681210eae028c2c5802880cb0f5424082b507ae090c13c809b0a36139a02ac0071faa3e644148873112621d4457895f2092011c1ea80b106c609bc02a8fff00c31d840bc405587560adc158869b04f25a4c1b74047800e032c003904b1f32011c2259042808f001c043807f1faa05840b9895f07aa005cb8490fb0aea184c21791b302f20e2ca5481b92ab100fe829803e8083001c065403f8a660bfa014c75d1c6900965be82fe80370924232400d9fb2136c7e74007801a1cbc0068391000e59ec0064007804a09bc00680c5018600a435189ab2dda59fc00d8007002e201426f90ab1cca056c0a58d3d12ba1df403281ab140d00a600687c104ee018488c90aa804b075c0064019adae1b52006c00d003209dc03f808504de031406189ab000e12fc01f955903ca09043308055124e14bc1b88025005100febcb80188053116498b4019acfe00640148b610abe0102014c0290cde00fa014c0192a020034b3f801b148a0064a808047194a00a4020806b00f25b1c2ce4079891a39dc2d78cb280d70c7c03c403faa0200640238ca52cfe001c6b38029091a01ac18f809d2d8e30a401f409d994a31cc2ce8a7880d7540400c8047194a59fc0038d67005212340358c292d8e31cc2ce86ad0dee01e62338ba880d700640238b892a0232940068029008259fc00d8007091a24cc639806b1752156c95e85551986164416188d680d726ac3a582170af2424c16385a0808f010424685b1008e0dac9cd8161091a01040238193063e0dac93c890d123659fc00395011ace00a43ff869b117e087c38887cd2c961b42033c6c327bd011ea808019125a0102006c00d07060104c2b8029008e59fc00383831ace0d8c020848d0ef2087c5ac8348808f0e0c1bb80410abe2eaa006d67f000e0e0c6b3837706c600a4020848d008e019c0c985b1063e4e6c152898b00f201ac121800d171a0c8c66c4079891a01041b1804700ce16c49cd967f000e0e0c6b3898b00520a940648193063e0ddc00c801b18ce09443a582170af2424c1638a072da603a2033c0472cfe001c1c18d6706ee0d8c0208029003212340338bf70ef2053a033c36300520104b3f848d06765e5c121866f001a24cc2af8b62808f0d8c0148019008259fc246804718120cecbcb82430cde00344998c18808f0d8c0148041091a00fc18f80472f2e01ac121866f12660034031c0ab1735011e1b1803f06ee0e0c02080290ffe0064b3f8007091a2ea464a8135171204b496f8555250a0b0c4b1403f8032010424692bd0b5e16ac659801900360cec21f402980320104b3f8007091a005c24094f31ace00a401f837700d6018c023985480c7005cc294047802e064c2d8898b1a5500fe00c8017090259fc4d5827701860314042807f04de037c12682430cc200fc1b095ed024629740a283532d5628da01fc019002e120406f94f32cfe30ac121824d0cc209dc03f80c50186006c02a8371128d00a6020801700321204a79967f000e359c2468d93186e29643f7898b1aaa0cec1bb827704de031403683610082005ca798803091a0934121812318c604c41a984d325490066020967f091a005c0239501003200a46c98bc1186e49e448589071142229c01f80631aaa0ddc12d8281284a0ae416281fb060234ca031d2dd26ee071a01fd5012476005c18f8b030e96085c2bc909313820ae49488d548053018c00c8041002e011ca8088032cfe001c6b3848d005217cc95e8907114e00fa031c019008e5404b3f8007002e30aca5193de807f540491d8017063e2c0c193874b042e2dc45f885792126270415c921e80530064020967f002e019c00c9501002e59fc00385910052010400d848d00f215542ad809b0e6a14b40b0803f0b5a3792014c0190082005c0239501100659fc0038d670036123401485912356030461583b529b60dcc45d855525761cd4296803f1bca07546d64029813a39da00cc673008e001c25f9499018e540411280412cfe123401480e30032018c2f7837309b24fca071c029008e001c25f949903f6031c02080172a02200cb3f8d67091a28bc2f9890b10fe08f2014c047000e12fc36193df018e010400b9501100659fc6b3801b091a039451785f3121a246c36a80e30d3600a2072c32714a250ba063c2ab018e038e020950130ad031e023822501c6058434d80c681c708cc1ca8160808f011c020967f091a039407182ab064e03f45cd850916c503f607280e3064e011c155831f2cfe001ca808d67044a010424686ad017a536c520939b1752119c52840e381ca59fc00395011ace011c020801b091a038c07e86ad024a615c52080299a9a0d2401480bc824b03f407180e52a02011c020967f06ee615c0038d67145e1ab4520833f0ffe12342f986f3120e08c444688f105164dec143819b049e254430793b91ae103f6072831f2cfe001ca808d67008e0894020801b091a303c67e8b8f064a336c014846719c900a693c890912324b842d8802881c7039418f967f000e54046b38047044a010400d848d002e0a842ce90e317e6038c192927919b62424970891908ce3394014c3690e72071c3bc81350772008c98f869900da) (q (ReplayFast.packedGroup 6 0x74a9342b1803a47ca152c00729f50a860038b4882d300740b44295800e4c4a149c007131d0a2e0038ae2850b001c68d4283800e30ba136c01d235d099e00e8a9c84cb007435f4255803a297a129c0071321094600393e48483001cb2f4231800e23e2116c01d146d08ae00397e2827f007409f4227803a28b2110c01d1449087600389408433001c56a4217800e5aba105c0072b19081e0038e2a83eb001cb4141f1803a287a0f6c01d143907960038ed483c3001cab841df803a27da0eec00703c1075e0038ac2838f001c56541c5800e2bea0e0c00715dd06fe0038ae88373001c56741b7800e2b9a0d8c007163906be0038b168357001c57241a5800e2aea0cbc01d0c5d063e0038b06831b001c568418b800e2be20c1c007161906060038afe82e7001c57e416f800e2c220b3c00715d5057e0038b0082bb001c560415b800e2b320acc00715d9055e0038b4e82a7001c592414f800e2d520a2c0071655050e0038af28257001c55a4125800e2ada091c007159104860038ac48237001c55c4119800e2bda074c00715ad033e0038adc8197001c55940c5800e2d7a059c007161502c60038abc810f001c593407f800e2ca2023c0070985010e0038b208083001c5964033800e2bc2014c007158d007600e800780660cec0034017832e499a003c00700824dc406240078066005c1978047000e52849008043010d005e00b8029008f001cbfc4029a71a00a2019c033008e3f2a019c017005253b403f84a50066128c5f696d9000e0c9c062938d1746032a03fc321018900ce02080b1006607b40ee800727161f6c9fc807f143e107a058c03303ba001c63295ad03ba033c014403388e207740148243019d004680b8011202a18cc058900b00663d640748fcd0d963e44482887312463b6c05940b1802202c2019c01101d2405c7e680332026058408c900b0882006c807411981d200cc8099017002240547e686cb1f2208d400384dd2ada060c80c8f730a1e00bc2b9860b0ad100ce80b80111f9a03a4019900b02c21114059c0b3201d00ce7e684e9202d004607480110002402a008cfcd04de09dc1ea80e9135600cc80c87610c8e1d746ad89470cbe05bc0088f2d06a900ce0748277202e3e4401983d502323fdc3b1875b128e171c285900f13c611047f1862d0236089c7d3411980660f5407481b7105221dc46389470a1655f4ab4900e822b03f4330831481fb07d477b40e981d2402c206901081d3405c80880e926e2570c80840e99eb211540b08fcc8133203404c932126da056206dc0db09f5028633f8153014103961c781d90286170c072818d02165292072c38f031e0634c3287c30459037e76a825281bb001c26440c7838a09541e8836b089215aa062c047000e5c0a059c0d3234102c61ea965681470b4cc0740a1868a12fc03dc0a1016601ec372948f002e09dc7d680ef0801028605880a10dca055c0518017030603748f040b181660f141ea86e5018a1d840588fd50112058481d8081291e005c164804d097619842c78a0d0441031603d815101663f54137816101de0a1405983c51bde0f5490880a300f644d42c393a7203902ce372807b018e0394a4780171faa03143b080ef0165031603d86e50c720c4c03d86e5018a037c13780e901de052cad540e9802e1b9403d80c7003a57b42028a2481cb5e54a1b81df07f1038e00b801d0296289206fc07b05e6031e03d80c704ed031680f80c520e5031e0638183002e00d403d9680818f4114051c313291e09fc1e284572091028613b807b9f321b9406380b11ec2523c062826d078a4cdc43b80a104fe028c0ae904b0a2a01ea050c0c71ec203141e286e5016209b499b88731246028436392351db648a406380ef23a5031e05080c702e60c4a063c0df0dc9028e2cd87bd078a028436390ef217a43cc5d98f848143031c13580a10146005c36390491ef63f042cd89910d0e0f5401981a1294d037e9b8901e818f028405180c50b363dea050c0a3217a166c1ea80c701de09c40508fd4818f028c85e859b226e005c135899121fe0f54a4786c7225e18f413c90fd295a100a051c3132092031c37280f1002e061cac680a30ec2037c06d897f2c1e197c1fe91b52559037e9b886e481473f54a478017291207ac07780a281931464ab040c79f321b947b0845b203e1124058904b206e13b46fd9042818b031437280b1209503161ea8f61018a116c8f440c58a16562a061c813255102ce0f5842a816309dc16e903b06f5028e55a828316e902868ad84f8813b101c3734085a05a102c8234067822a12642598aea808753140214047800e032c02380290142001c9e5923b002e01b403f808502c21294251809d29321b0c335937d090e531474b806700962864127825f04d6435c4f997cd14c24bc40df96d918c235941b281350146103c17e846d02ce06e442c94eb1bd5028e9b895c2813b0e2401440478082005c0148161000e02742528481010a01fcaac804713be56444bf409d802e089401481610946123c25297cd2df646cc6878d7a810f0d14014407985260582035c0b302ba0462032c25b2d125b3a030d84f0ad901561b2831f04e259c41279672808f4dc4bcb40298082001c014901f078a00e4a02927d2a5e13c43188f7b0f7a3e6482581f7052e21d48218917098900a60038313008e) (ReplayFast.packedGroup 6 0x5f3403d800b046202a4a628085001a157403381108153002cbe6823100160034240855d0aae0bfc39a80a92fa60372054cc9d055e0702006c00b0aba157c2ab82ff001a021c39a97d280f74804a4c800b2432011c00594a12cca120203cc7250e660b741ae88270152382424e402d805a521403d8079101e4644260830a80f301e439a800b2f9a4cf417f407b805a4c8203bc07701f2029a03cc02d0ed501a6246908c80930bac2a282f2805b00b402482db04de00b402482db05be002c12e825b0a8a111c0d9949280c318241c54049805a5f3400580610092096c13582f30e6a245417f80692ac20faa024d7cd00c24dc400594f1009101aec25814280c3002cbe6806b05e60e4418a83632b964e6401682b901b208c403d827113da093c20d807900c202e41548d55186e5f34a8c800d16b20ee405a40b9836205143bc8347064e1952030c00b055a0aac07481af00c254640064079af9a0364005848100f2029a03dc06b2b965f3406c800b05e60e4418a8363273200b42388481014e4f3403cd7cd001602bc09a8779090208c415c83471156229c42f88b300c2256417f8079036e050c49f83bb051501e6be6800b015e01e4240406bb08a00b6be6800b029e00b417782e90c8e1d7439281150e6a0d8c1bb838f072e4be45018a39104e27740da824f04d6174c06c82310ee205a405c8149211e1204057807718fe0a2c035807a805b053cbe6800b004200b40af86470e4a0b9c08a83970656280c1408827068a093c06f415f829e00b4175826b071e078401091f721a1053e397839105d500b69cc80212f9a002c13882772cea00b4127825d04be0b9c324822723ee0f0c76980df147a19842908439032d037e0788015020e181403b402d84ee0b9c138824f2cea4e6401080f12f9a002c016847100ee041c8fb8a3c805b09dc173827104ba59d401081710059021e06f80870556053a06fc2a9055a361a053c1b900f70abc5fc402da4025e9c01694bb09e251947f39271251e278c1198f69088640a2005c0ef00f60114138849100f61b740538525144650cc0058e310cf601144678096814f011436e8589101a0f0c71180a680f7203403d92a924f6037cbe6859f053a0aa40af848f02c1037e03d80df02c1038607082fe81b70e7c04982f6819303242718455204d0326271844f258d02e63b08471122a09c2050c28f142100c61a683bf0575005e248867b008a42949f380a0801b0c34141981a80070e3c19d800326e20e0c135801700620034024c16712fd00c6006804512fd00360018761002e0034170826b04164dc4423955129e200c41c1821c8063036c28e4003802e0584024800d05c2000c232822b006e38eca02927d2386146431880311eba102c7bb8297205d00c6752905a8007005c0b0804901be0034170800300620f8c87880d3003500c613582e1002e53c4a56800302c2012406f80311f05000e13580170092000c00640318d9614ec2a64003a9e252b40b080b90c6e00c42dd81790b7a07dc1248ea510de1044441887b1f7a000c7d440b982c208ac01b8e3b280a49f428c8631017203241048f9f0d960ada064d32f17263f0c81c8df11f5d02e682f8ea51f8e3e847db8269265d012600b800d05c209aca5084f50cca46242328235006e38ec82e94a1007a0584105822b070e3a9402d8235051a0bd41838df31f19005e02496e91f1601240d48017001a0b8401b8e3b280a14647b6932f04823f7a024d3712b063e2c170800d1eda1d847ee8fcf1fbe540c226844100923f5200bcf8b001a0b84135820b002e02e41c38fdf1eda016c494886f01a2070c064824197263f5a0e1d4a1051a0bd418382c081730b8400680172e163f747e7958b2e06560c220804984923f4a00bc7612ada5ba2006c2e104d6070c00b800d04563e2c17180492eb23f72024cf8706923f647ee8f6d005e4a64437891f00921e6c2d291512aea460a024d29910e6248c93b8aad229900367c5804901724e743b08535001a017a05ccfd9009228fc7ee401783860b84135824101720b8c7c58f871fbe3f747dc8f6d0f3600bc00b42419fb2070e12081c3048a4dc42f482b789221202122d371069d070e171824102c20b84105853516fa070c1a78fb1278e5f3423d41c38a6a2df45ff815903860c7c1bb838327b2323464d8245198509060b080b904821d8401e8457088a43b411582b71d4909061c18161017209ac17093d9048208ac9b8803d1d4a111415bc2351f2d09060b080b9092a14d417f837304824dfc409956e82cf011c9be821c81bf0cfc15b848f094e46d40b34007800e037a00ec01d21a5019e003806685a3001c168438d800e4fba1c5c0072d0107e600381f88547001c1514389800e0e921c3c007136509ee003827a81cf001c0734385800e2d12007c007001d0dee00e84fe8117001c04540af800e02ba03bc00700ed0dc600e84f686df00749c04361800e17fa1abc01d0fbd0d4600384dc868b00742ca4343803a141a0f4c00703d10bb600e82ec8223001c0884341800e135a19fc007112d0cf600e90f481b3001c06c4331803a4c52192c0070ac10c5e0038340862b001cada4313800e5942186c00713a90c2e00e96628603001c1e342fd800e0f22169c0072bf50b3e00e949e859300743a942c3800e57a215fc00727290ade00394d0856b)))) (q (q (ReplayFast.packedGroup 6 0x30c53380988187024435b80c3101a1b8a061c0910d6e005c29280ef2d79027602184a3094e01fa048c01721a9011604880be802f011404e80030186005c04e40c390261bac0d1809d01865e7c13786e7237a038cb2a82cd1385030e02286e4813b0114026880d14ce4aa404c867b266603f43a587690e06027205bc16d006a0b841c5408d84da1d92015c27904ad006e8038f8f011a3ffc00d8ff9000223ac00d8ff900563d5c01b8fef01be1daa015c0df200a18fc0468fff00565bac437887710e6247c41a8923016e030a06fc08d1ffe006c0008ff8816f006c7fc808d016e3ffa061c4211ff902de069840b1ff502362f3801b1ff2401c2468451087628d48018ffd2ada13b41158253201240040a881871ee200443ce8e4b1f1d006e803801b20063e3c51f801b0a0a400a00dc08d0036094c7fe84410bcd02361ea808c80370f547c78ff91ee202dc00d845f2005006e7c78ff900364024a818441089a3ff47ff911724e1006e7fc81490bce11042268ffd00363ffa05bcf8f016e05248048ff91ee2145ca818a3f088211348018ffd08323ffa05bc04d200a3f2ca50824b07fd023663d85e680f31aec34a406d8cf22faa021d4d3008605840368079017257cc1f78335017a1e7c6788d7501ce024c0ed87d680f3023403680790022616c1594079808602341a483370186039c64b8d7502c2036c03690c107ce39cc6b580b90f3e457c67880ad0d8635dc33980bd06c60a640fd80df0fae066c03c823d1102217c4ac80b680f343043aa831f00f2546206fc673107a232c43f841504761574ac540c380da036c86080c3065e199a061c12717d2204c35b84b72f16388c38282210d1e29fa05bc3bb00bd0236036812701b6076440795152a26602c5f496c12d4642c419a8510810f157402f406d81be1d2406d960d1a5a036c0218c9701be08bc6b880bd019a072408b80b9010e33c403688392a2a229c6bb8d71069202dc127825b282a3532036c04301b634b464b80df045e35c406680bd0392045c0438cf1017235dc1ce80c311ea01b46ba82f9069204dcb648393099602349f9927480db030c47a804301b634b464b80df045e35c406680bd0392045c0438cf1017201b46bb81610ac635ac0c4951506925b2426587350a660004be940c3817a325c06680431a5a045c43f80db01be08bc0e48d71010e33c40b080c3091a4bf405f8d6b011a1b0c25b8d750ce651cc14c40c381b6010c0b081891ad6158c0618d74810f0e740b0809301c202fc24694cb069204dc1bc8393111e228404340e1907a20e4450888d010d02de09b8d2d073a010c478831d2776025420b945f1ad501b608b80430392036c117839d02c203c4097884d109e214c446889f25c249940438cf101c201b405b810b03360d24619816281c3010c0e480f1025e213447880db045e35c46bb810b021a041c1a48c3312da04dc4cd96c927760c746a684cb082e025413083711ad5037e0dd805e81b702f42af8d7280f7025403d40c78b624bec484891925c2241c4538913096a1fec1cd89cd252204d4bf9877925ba01bc3d386f10226036c18e809100a102e61c880598e5e1a8c02c8a831cc90166a7380b900fa1cbc40287c127fe19741978277071a078402c40b980161cbc06391b70171031e0058bd30173120c00340b5866a5922012c377004901ae141806a815f168c06340a9811259aa009c013088d029e00a81fe812f00dc2a04087853e0c12042c4a9043d01ee249820480ef0cd410a40698eba0d0a033c69b178100fe1c28324804f4dd4013401d8d820072016d1bd0a890096afc92e9032d003610582768017002c00697cd043900360168025001a05b4b3a400d80d2019c01297cd001a00b4005832f301e558c01f4069804a5f34005806880cf0094be6800b00ce01a61be81e880cf00b43b0802500fa00341979675071e0b94a4a87250e6a0b64232808904de0e5c900825f17c6358c14c8a3d036a428c85689bd028d009601680691cfa003403b9755285a0094402919d234a097c1b74025af9a002c18a807700160034be68067004a1644034802d065e5b1c138864d01b2119412f82b524025264a508481014e02bc5c5898b00d501de0348067001a00b403d849500ed01ee0a5827080ef00b4005800d2f9a019c01282ff0a6601dc03d8085012e01a40438270812f15dc2df81f91445021e00597cd005a01dc12e800d00ce009417f8533010a01a421a8096810b1d8c361937d144631a412f825b306101ee016876300d2019c00684f91a7615d486a86c326fa288c634825b0f1d01de034967a804b14d4012406980d20044001802c80d300b4b63832f00ce5f34006800b06c60a94402872f21322354351956b149e1df41788069032203849af4067805a00840334069a402197ca4c90da80cf0b8402ac38b04ed0036016832f005a0f54005807b001a1794a62806700aa37241e2405580ce002c006802d00f601a4be6848106025b1c9b8967b2cea02bc1388315014e015412792dd1941019e006864900ce0e5c00587e5005a17943ad87610ec601ec3758601275e602cbef81a304625c749b8967b1e0e09c4387824f0a320bfc03b8551010d019e005802d001a1924abf806680ef01dc2404067801600b4006807b245a5e0c2f294c50ec60f5414c81a70dd637241e2916e801b) (q (ReplayFast.packedGroup 6 0x32640328ca1017254546528bf90eee01ec021406583b2029464c81b7012a128400587ff00ca027c5fc406583b206dc0528c9916f2002c35581c907020192052c00b03b2325c0528ca1014e2fe41c081f51949029e0db81d900161ba2052c1b703b2325c256827f017254546528bf9052a1a6c3e9825b0776517c20b8461296e4eea04fc1030085019664b8a41194900a60568145017a029c091806501960bf404f8029014a2f5c1b197c2814f02e40ad9625014b02f40a2869b014a027c0148065019602c41b580af27ae057c053815c814b027c014806501961694056409f813e12340528601013e05141038122814b02e40ad8065019602940af80b1251222d448c88b3111a22ec42f88b711420dac06c81450ff204943568109034a24441bb8a733006093c08d82b90512066c0ce80bd0d3616e43d581650f521c4407887cb05e60c7c18141098172056c03280cb014a057c0589289116a24641b5814516ce02f204fc1450172056c052812500ca032c08481232c4a02c41b5809f26c5042605280b902b604240a2806501960a8401181a506ea1e340a6835f049e49e4483888d14e6046cbeb8145024a1ab4095800b03fa0a1a011d279121224649708907114e16c43bc83692522008c98f82b901e21c441c182f08213019406580b102be1422052c0a5015b02e40ad40a58212019406580bd0b72051434d80ad014a048c3fc9843049e04c411785bf02420a6c9be815d008e0db2098c06501960da42dc81452d6e253446c87f90d36610c12781d726b2118a084c0c1034902b603280cb028a02f40de869b0b72029e36180ad028a1fe403280cb26fa4f741279843034902960a2820700ca0a8406580c116b20692032c06500fa056a032d059017a019409185ad028a1a6c254838f01620824484891913b2069405381d702161cd40528e770112057a052c31f2b9501961c780bd028a02e40ad869b2c32203ca8a81d7026216cc05280a70e920694b608779184a00a44a6894500ca04e445888a709960d2c9e78be902fe093c20b825502120b3a098c54f0241029e11480a5028a04940af86ad014e02f42d9813100521294980413186fa170c8b640a7828a0494356815f02460c0452080bc814b02c41b381a5028a02f405281f481130504a5c87e524ba0b2c12d92f721a2022485940a5ad8e057a032c1450ff202c410a80cb0eee3ae40ca8131027215ac2c681a502be05b418f825b00ca4bdc1be80a72862084405282670662572a10ac36b026e3ae2104c14502460c045374207895202f2102c6570179031e06380f312c503de0698fd4818f4bec48492e103a2031c07b8022820701d408141ef806e256a0c3c0371a89004e00985392ce9055e2ab8d88820b0cec1c7826f00fa090cb3a860906aa047a05bc0b7067602dc03e838f048659d4126826f0c1207bc08f40e5806e0f5c7e740b7901e5864082807d02ae081400d8ba90e96081c05b8bc302b620043398651039e039441f8fdb17362f6c0b8818726fa1b0c12d8488840f01f4b0c8157040a006ca8a8327040d0816a8a807d0409055ea8a807d02ae0816661855d1711055e18f9619020a01f40ab80b71786056c4008673097a19440e78f1117b659345cd415780fa5454b0c8157040a081e2ae8d8282af15740ab4205aa2a04147ee831f03fe12342ae809b00be0c6c01b9486836300dc54a4105ac3201f40c881b1040a001408284970fba1b0c02393c2840b0e3c407833b00da572cb89826683ff3f5420981ff2e063f54204833b037507feb8181f9806e0c820f7c1ef06a907d634d8fdc802f005c16841e9802e0a8a0f2c0170711076e00b827a8137005c04d400f802e003a0ecc017090104ce00b8132838f005c1b041c3802e14aa0dec017068106ee00b9218836b005c1d0403f802e00fa0d9c017062d06c600b8314835f005ca7b41a9802e580a0d3c01705a5068e00b82c28323005c15f4189802e1dba0c3c017036505c600b934c82db005c1184169802e200a0b3c017042d057e00b8206829f005c0fa414b802e07920a3c0170d01051600b81c68287005c0d8413f802e33ea09ec017173104be00b8d1c824f005c0a240cf802e033a08ac017186d044e00b8d8e8223005c6ba410d802e362a062c017018902ce00b80b2820f005c67640fd802e347a077c017182d039e00b8ce081c7005c50940e1802e283a06fc0171781037600b8d86808f005c02340d3802e0372061c0171a1102de00b8bf08123005c6c9408d802e348a01bcfdd006e023404880991ea5024622a8fd5089202447e980d31fa102462058090813355b400340919fb602360008fd508aa4dc47a94037806e00047ea845508a24dc483f4037811a00dc7f78006811b02347a940078ed6005c01b800707c2233c05b80030c2618541a885cd214613f40ec92af0a620c4c0de813d0fba04fc1f9821a811b3f7422e845522fe463c7ea80d3081645ea033c017000d013600b80671785005e06f804d002e299c04c80912a42030c40987a30d6a1acc04640c38a7a024606f804d002e299c06180010121030e00b80df009a030a06fc04d002e1b1c0b08fdd1fa63e2c3429679294d030e53380998016256a048c00b0879013604c809114ce03bc005804d084652b40009582809b030c026409981860244533978b013208dc4ed916e8133) (ReplayFast.packedGroup 6 0x28e19d80b48073006404d82bd07ae407c01c95730676572a04ec04d010a195c25682af039e1a6c05c80190136027405182bd013e04741dd866f18160c8c91e40a3810a027402686570aba2d8a04ec04d095a0abc0e780190136545415e827506ce023c19d8141284e4ba411691bb011a153c5ca408d8aba0af2042c3a90172013404281830322348468581cf275612cc45d8841295602dc60c408586c601646908d0b06c601645cd80b706c601640c1804d0966006404d8c1900ea0d9418d808f1bee02aa037c5ad0a91013602680b90119013602680ef00de545415e855d027901be09e80fd00de0134077879100f60df400c80ad0135013609e80b3010a039c191809d01fa01340c9409d827a006404d85570aba04bc53282bc810b028c04e80fd010a0dac0a8813d0ffa02cc0e7801901360eec15e85b701f237dc1fa808f0ef204d4afe921705722a5a051c019065a026a04ec7910032026c6fb807a810b4a2445d836b0166030c25384c680f701ec2af8b9a80f7023c053807b01660384071809c80f70294b2c808f010a028c4fa89f9181e0da403d8b8e81471de41b397c1014502160529659011e1de410c8084814f023c3bc80a5014e02cc0b9806506ce02160428180814f029404780a7027e0d9c05882bd018612ac54f831f016b0e3c1d340b189e20064082809a814f023c05280a7057a16a4058855b171d02c61b3929a814f074404787790be2029400c809b014e036c0428363015b0cec1d340a786ce0abc5498546814b0064beb809a814702141a4409d81de0134357408f811e33ac2af8b8c811f02e46779625011e3034a8a82bd0aba2e32047cce5020e071432b8ce680df156c15e404d895612d40614019844a0064b12804c80cb07440e680288033026c005800f013a073c026801902a202dc3fe81ff091a019406180bd0ce60c9c1f4835b1fb648f418d81fb011e00042ae8699127647f2032c04d0032002c01b8fcf1fba0f5c22b82bd0b9a3f6200cc0b9013a003c005801900ca023200cc09b001619cc7ed8001001e02740e784b30136002c05c80a31a160d249448a0113fa19cc1b5801900de22dc43f809f1f9e0c9c11f40a38136027425980b9001e002c7ee869b183201d418d83271735027e5cd820516c50196061803701de4a241b580750b7222ec03292d6813b002c0c080b3017207d40c1406f8ce612cc0e7880125120dac34c86970b6e22ec45a865925ae217c42089190f9a1aa40378073008a02fc3d3819b0e26027c0b2409b817231cc0ec800b03ea31aa048c00f08f203340758a8b1751020e6ad811e80ff356c13740659fba11347e7404b819e050c062985d024d00fe94488bb1162217c1b585b70eee135442285031285000601f80010ec2012a000c065007e563c1ea807f26e2000492180912b9607740a583c503d6020c04d801a8107000403f958f007e0bbc04883d502960f14179837701061f6cab1809d0a86090c0dd409d848645ba04dc2f50c4a559419481ad1ba6228c09d928c810701fc01f86490105024603f91f70786563c177880f24d61c1c711949681070d5c121817080ff4dcc19d958f26e209dc16a800b248613c42f1406586720c62026c00b00cd012e121800b03f100fe01f804b040606bc330958f009a47dc58f806517d24a1489484332b36047c000814b28d10196026958f035e0bbc076870d2d3a19240d7804d007e080c5448811163e0624106806702be157c0a7404d807e080cbd98649031206bc2e48175250a1c0c28f81ed2d460dec4ee403f800219240c4803f035e19846db8ba304e100fe0d791f72b1e0bbc3248189007e221405a830903ca54640a5403f835e47dc330804d218a00fa026d58f035e192400d82f305de062411287bd251a0ddc0f9956310ee21247bd8d292085010e05c83bb03222d640a74041834e3f72007c041001e010c2ac809a8087010c0078041017202c42ac8d82808301fc007804103a202e40b4800b00ca010c0d18b5b0be6243448d808301be0134ba040838abe003a03fc00f008202e400580650086068cc2b855f0b5a07440ea873501be0134520941d2a861f345c7866f269e030472d97550bbe0cbc27095f50216028a020c0b9008601040588126801f002c048806500fe044c00786730172029c6c8400f812230d403e8d91177e02742ae800f071e1cd40698082813f03d499440918122019433980910086129404f800b01720f5c05680bb014a05f4a558bc31b06115c2208839108223c44988565125e36341178156817702e40208043012202c634d800b1fb902b604f804307ae02b40a9951501d102b604f804307ae024400580b900ca02b4a8a81b51fb902b602184a507aa02e461c869b2e824a3c8f48931008e21042398a4d0175029e02180a5894a1a6c0be409f812a002c01b8042812b002c7e740918122025404d40918122043411780dd0aae037a048c0950136049c09980df0016155c06e9515022a04dc05c80910b4a049c08884a700ea52ac41c883b11e24b84b6481630e6a132c07897d32816000429940958aba037a032c1b703b2002c64b84ad01ee076405c8ca5036e01946448c9707622fe4a8a892a80f704d43fc84b50b62031a032c0650cba3292032c065125a32849558bf903b206dc03d87d3008501ee0608065993e24ac0db81d9014a))) (q (ReplayFast.packedGroup 6 0xedc43a8917001a002cb8580259fba3f342c28fde801b0cec004c0090046003400ac03100220bcc3048470801b0024366824d00460bcc32382430cc20024267800d002a0d4c137400d86220c3c0f882c9010209ca004c0090046003401640098012008c01882f28013002416f824d048619843818647032e008c13b808304dd002612682430cc20094111800900460152012c02305e6090c109802c802b088c01280152ec9008e16d82dd004500c600888eb2b5a00a632381468047008c0018023006209ac1bb8383071e00a4112803908e21994ac1402981f621d448b8645002201041eb81e10416010c01484a7008a034c023937d02be04a2022c243008a0792021c3d701b2489c025848d008e4df40d981e9038e010c0b3404ba3d211340f5404188de18b2018c03f006207cc43a88a30082012c011826b0706057ca78937d008e25fa025c01b025a3dd2022c20d29e25a74aec817a80470b54011403f9f9e00e6119801a804700ec0118039044a11c400591f72b0617841639200804700fc896803103ee21dc43a8849114601040b08c7b1eb63dd424a802280830044121922722ca43248bc893d0652560c8b982f509d500fe1128094807300c489681f710ee231c24a862d02ee2d940198249251e22544b7403381924b1a011c12d07ba00a200fcd67029e06440d9898b03d1005e112800f04660aa4155967504ee0ddcb3d804a80270ebc34f801680230044b12800b052203da008c023001e072c009800b00660044a8a801f007201340434039801e0d8c00980112a2a00cc00581d9100202e401184b300721574bc791930126022400c40398016007c0ec81f50046003c191831f002202e463c93510642079c4e080a903bd007e00980b7002300cc0058023001e072c05c81d900724eac45d8011181200fc659401183b200cc259800f0046072c00580330072013402e8057069200cc01c800b03b2003c01181cb275622ec96b807313ce279445988a71082007c13c88010172010400880450336234c1bb80f300a2535202bc00f0046072c0058033007201341a48013017225f42d2805f00ae32b202ec00f0046072c0058033007201341a481d9275622ec45880130172154c12c8cad12fa017c02bc22f099901360ec827f095a08e201cc01f0066002c011800f039602e40ec83631852096c01c804d06d60d245fa84ad0d360c8c08b86892dc22a043e888b717fa2284b27404d86c602e4614801f04b600e4019800f03b230246598ba900ea12b418d401f8066002c0ec800f100202e40118019012601346148057181232cc03a84ad10aa4acc5d48839111a007a02bc00b001e0dac61483630126076435688010966066436d846b17ea0c7c30f404d83b2008c00580330032024c00781cb275622ec420804189661f5a01fc1d904fe12b453a40338046004c01995150aba0562019c00b001e02e40ec8285037200cc00c81ff091a069c9b140338046003c05c81190372072c005803302b2055401f8135008100ce011800f002602e408c81b90016013401980af037d013611785570381010601980c10355007e1bb801f00730b144e081ad06b1004e8ae80390522008c00781cb03b202e413f8a8d120e2234005939b06c6004c614828504de007e127825b26060062009c2910046003c0e5803904fe02e4026800b2736076402082a700320d8c191831f003e004c048401f84fe0764a1381410796096cb67925d190e289c3b887d90d360e6400f866f0e220172020c0b900160102026c1d904fe2a3448988bd001e002cb704039817207640d4806b1fb9008e02681d9005200e45c284b500ca0f4c5c4805716c249e40118b7728324c1c00c4057a0b2013602b836300b205b4026405782da003c0ec802900722e1425a939b04fe02f2026c1c31fb900e605c8b8903b200a4259800b2c4a003c01c836b16c2545405e80e516fd00e60149625001e073c00581d90f22070c05e827f04b100660528039009a006404d80630aba0af4b06874900ad018e01c8b8e80af155c67a404d80c6013402b837700f5018e0268039014a05cc09f87ff00ae0d8c03e837f181e023c09a920501b5015e00c809b03c600e44cb404d8072029467c403980c6006404d80a300ae17c4069804d095e018c01c854680c7015c036865d00c601e4026808500de3062042c05700da19740318079009a5f042d78d0a80f3060c2d8818c80c7015c036865d009a12bc00c809b00f2018c0c1818d031e064c18f814d06ee4ba4a31822d0499018e02b81d3009a12bcbdf8913117a01b400c809b136237dc0318c0b06462d8a031c06d0032026c6fb804d00ae1974be0806280f3015c0e9804d095e5efc036865d06ee015c48492e100f2156415e40798032026c19d8057009a1cd417980f100f2157c5cd97c116c501e60c196e3031901b602b80b900f5015e04e8d07013a035c02b95150119015e04e8d07014e0134042809d069203fc45988a706d6203c00c809b067602e42b3819f00da065c02b9415011e0ddc6fb826319ba454c191809e80af006404d833b00da067c0cb809d014e0134042836b12ee33fc07f88bb1162093c02b93bb1a0a0dec2128078814f060404ec09d02de006404d833b014e0af439a83bb023a2c7c0c5800100520ccc1919270814f02742ae8028813b0134157809d00cd) (q (ReplayFast.packedGroup 5 0xc00080050013008c121400580b201dc3a582ed0035000e1268001003e00141218019000617b41994005871e00040ee824300320014ac2801309a100161218011071e09ac0078009001a00141588e4e801b00341218679000200ec00a833c803f0934000801f04860084011d7d90005008600080210666000a010c35d163d007e1c783770172006e0a58067003609e400f401985f6006200ec01d0031006e13c81da802f09f400c4015886e0062001c00328c9004e9be80188023083c00c400f851e0062006c25f0031002612e8018800f3e2c001c0090022000c00680010012001c01c8471007e3f7400d80fb002a110417582ef10de0e3c441800f04d6082c1498251278e45347aa804f0055003e7ee845b1ea50036001800900621dac001c31f000e022c0108003001a0524178400d801a022c0b08007046a00f427a8ff11d4a18fc01780d5253221dc424800304ee09bc178800f08ca55f40bc400f86a22a646f64003801a000c1c18271049e005a006cfdd0c7e001c045800d04ee0bc43b08fc91eda00bc06a929910ee2124b7483510132054404b8100801b022c7ee863f00420c7c004836300060e441718377071e0e0cb3c8271001e4a64127801310de21d445980d1122e229c0118001001a07bc0c381b12ab652a42fb86a107c9008e0038eb11f925ba4378803706923db4a06850f0e3900860048010803719840144015a6ea562a006c4952b163f3a004c33b04860024003800d00460ba2006c33b049a00041218009000e0e3c1c1826b00a60034173829304a2009402d81a1008e47dc245400d8676093400082430cc2006c00382ef0eba1d5c1338cbb07f60684006812d00290026010833b2f2e090c0008009004a00cc88b8b6480435e5c000833b12fe090c023802104ca1c841384021af2e0004100833b12fe011c013800705d60bbc012807102ee2d940c285f708ee560c9478975124e008422d810f205213c44f1402582c20092013c0d312fd00961128026804700d403040158676090c1268661008e0024132958300d2491c0af400d800e0bbc23f8009800e080c94985c8800f00340118009002a0034000800b000d008e16c8030802b003400480011e0e23ac008400d80120004bcb400980460024006801505b20b5c24a912d076e21d448b82250016009200ac22511d611c400a91bd04ee09bc48a825105e50036008833b001a00240118243042200b438186472e26065a016c02305e6008c0048243041e00b2006c01100125b1c12682d705b200240b5956320a618dc1db8875122e1934123802304de0284376965724164a8c2de40098012008c16c82d7225a) (ReplayFast.packedGroup 1 0x4005800680030cecbeb8001049a000c00e80170cf209bc6db824300220122000c24d000619f433c8001000a159c0cb80090e9601fca8c4005849a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36206 : (runProg 6 (evenMask 217) (s36206,get4 s36206 0) p36206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h4 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h118 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36206 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3273 63),(R (R Z6823 u4 4) u68 68),(R u1 Z5 1)⟩,⟨Z935,(R Z4335 u102 102),Z7741,Z935⟩,⟨Z1817,Z5067,Z1817,Z1817⟩,⟨(R Z2505 u108 108),(R (R (R Z5963 u4 4) u68 68) u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u86 Z281 86),Z3514,(R (R Z6957 u88 88) u118 118),(R u86 Z281 86)⟩,⟨Z1136,Z4638,Z1136,Z1136⟩,⟨Z2019,Z5242,Z2019,Z2019⟩,⟨(R Z2696 u100 100),Z6158,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z484 u26 26),Z3746,(R (R Z7202 u82 82) u88 88),(R Z484 u26 26)⟩,⟨Z1362,Z4805,Z1362,Z1362⟩,⟨Z2145,(R Z5474 u102 102),Z2145,Z2145⟩,⟨(R u113 Z2946 113),Z6543,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z714,Z4030,(R (R Z7544 u88 88) u118 118),Z714⟩,⟨Z1536,(R Z4931 u76 76),Z1536,Z1536⟩,⟨Z2338,Z5735,Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R (R Z6745 u4 4) u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R (R Z6842 u4 4) u68 68),(R u65 Z31 65)⟩,⟨Z967,Z4440,Z7770,Z967⟩,⟨Z1894,Z5124,Z1894,Z1894⟩,⟨(R u113 Z2533 113),(R (R Z5999 u4 4) u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3575,Z7009,(R u79 Z334 79)⟩,⟨Z1189,Z4692,Z1189,Z1189⟩,⟨Z2040,Z5264,Z2040,Z2040⟩,⟨(R Z2777 u22 22),Z6315,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z551 79),Z3810,(R Z7234 u82 82),(R u79 Z551 79)⟩,⟨Z1399,(R Z4850 u102 102),Z1399,Z1399⟩,⟨Z2171,Z5505,Z2171,Z2171⟩,⟨(R u124 Z2992 124),Z6604,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4085 u76 76) u102 102),Z7589,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4984 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2356,(R Z5797 u102 102),Z2356,Z2356⟩,⟨Z3197,(R (R (R Z6763 u4 4) u68 68) u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3397,(R (R Z6862 u4 4) u68 68),(R Z113 u4 4)⟩,⟨Z1005,Z4502,Z1005,Z1005⟩,⟨Z1930,(R Z5160 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2549 49),(R (R Z6028 u4 4) u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z379 u4 4),Z3632,(R Z7050 u82 82),(R Z379 u4 4)⟩,⟨(R Z1259 u26 26),(R Z4743 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5295,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),(R Z6387 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3866,(R Z7308 u88 88),(R u79 Z647 79)⟩,⟨Z1452,Z4878,Z1452,Z1452⟩,⟨Z2235,Z5634,Z2235,Z2235⟩,⟨(R u63 Z3036 63),(R Z6694 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4140,Z7627,(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),(R Z5009 u76 76),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2377,Z5823,Z2377,Z2377⟩,⟨(R Z3228 u118 118),(R (R Z6786 u4 4) u68 68),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3458,(R Z6884 u82 82),(R u65 Z227 65)⟩,⟨(R u86 Z1057 86),(R Z4593 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1948,Z5187,Z1948,Z1948⟩,⟨(R u113 Z2624 113),(R Z6114 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3686,Z7114,(R u65 Z440 65)⟩,⟨(R u90 Z1326 90),Z4769,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2116,Z5440,Z2116,Z2116⟩,⟨(R Z2906 u118 118),Z6454,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z692,Z3980,(R Z7494 u88 88),Z692⟩,⟨Z1499,(R Z4904 u76 76),Z1499,Z1499⟩,⟨(R (R u44 Z2265 44) u60 60),Z5690,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u124 Z3112 124),(R (R Z6724 u4 4) u68 68),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z810 u76 76),Z4210,Z7669,(R Z810 u76 76)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5041 u76 76),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5857,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6806 u4 4) u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R (R Z6828 u4 4) u68 68),(R u65 Z19 65)⟩,⟨Z939,Z4348,Z7747,Z939⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5072,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2514 49),(R (R Z5978 u4 4) u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3524,Z6972,(R u86 Z290 86)⟩,⟨Z1153,Z4652,Z1153,Z1153⟩,⟨Z2028,Z5247,Z2028,Z2028⟩,⟨(R u49 Z2719 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3759,(R (R Z7208 u82 82) u88 88),(R u90 Z502 90)⟩,⟨Z1371,Z4809,Z1371,Z1371⟩,⟨(R u44 Z2149 44),(R Z5478 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2955 113),Z6555,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z718,Z4038,(R (R Z7550 u88 88) u118 118),Z718⟩,⟨(R u86 Z1540 86),(R Z4936 u76 76),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2343,Z5742,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R (R (R Z6749 u4 4) u68 68) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,(R (R Z6847 u4 4) u68 68),(R u1 Z40 1)⟩,⟨Z972,Z4456,Z7799,Z972⟩,⟨Z1913,Z5134,Z1913,Z1913⟩,⟨(R u113 Z2537 113),(R (R Z6007 u4 4) u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3591,Z7015,(R u79 Z343 79)⟩,⟨Z1199,Z4710,Z1199,Z1199⟩,⟨Z2044,(R Z5278 u102 102),Z2044,Z2044⟩,⟨(R u63 Z2811 63),(R Z6342 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z562 u76 76),Z3823,(R Z7254 u82 82),(R Z562 u76 76)⟩,⟨(R (R Z1418 u26 26) u60 60),Z4855,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2181,Z5591,Z2181,Z2181⟩,⟨(R u90 Z3001 90),(R Z6622 u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4092 u76 76),Z7599,(R u79 Z745 79)⟩,⟨Z1606,(R Z4990 u76 76),Z1606,Z1606⟩,⟨Z2360,(R Z5802 u102 102),Z2360,Z2360⟩,⟨Z3201,(R (R Z6769 u4 4) u68 68),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,(R (R (R Z6867 u4 4) u68 68) u118 118),(R u65 Z129 65)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4520 u102 102),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1934,Z5166,Z1934,Z1934⟩,⟨(R u113 Z2570 113),Z6050,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3641,(R Z7085 u88 88),(R Z401 u68 68)⟩,⟨(R u90 Z1265 90),(R Z4747 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5300,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2863,Z6410,Z2863,Z2863⟩⟩,⟨⟨(R u79 Z658 79),Z3875,(R Z7341 u118 118),(R u79 Z658 79)⟩,⟨Z1470,Z4884,Z1470,Z1470⟩,⟨(R Z2240 u108 108),Z5647,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6706,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4158,Z7643,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5023 u76 76) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2384,Z5832,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R (R (R Z6793 u4 4) u68 68) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3464,Z6898,(R u65 Z239 65)⟩,⟨Z1075,(R Z4600 u102 102),Z1075,Z1075⟩,⟨Z1989,Z5211,Z1989,Z1989⟩,⟨(R u113 Z2635 113),Z6126,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3703,(R Z7135 u118 118),(R u65 Z449 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4775 u102 102),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2131,Z5447,Z2131,Z2131⟩,⟨(R Z2910 u88 88),Z6482,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z696,Z3998,(R Z7508 u88 88),Z696⟩,⟨Z1510,(R (R Z4912 u76 76) u102 102),Z1510,Z1510⟩,⟨Z2304,Z5706,Z2304,Z2304⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z6730 u4 4) u68 68),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4224,Z7677,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1770 36),(R Z5047 u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5865,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z6810 u4 4) u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u124 Z3297 124) 127),(R (R Z6832 u4 4) u68 68),(R u65 Z23 65)⟩,⟨Z950,Z4358,Z7753,Z950⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5093 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2525 113),(R (R Z5987 u4 4) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3542,(R Z6980 u118 118),(R u15 Z305 15)⟩,⟨Z1168,Z4662,Z1168,Z1168⟩,⟨Z2032,Z5254,Z2032,Z2032⟩,⟨(R u113 Z2744 113),(R Z6219 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z512,Z3763,(R Z7217 u82 82),Z512⟩,⟨Z1382,(R Z4829 u102 102),Z1382,Z1382⟩,⟨Z2153,Z5488,Z2153,Z2153⟩,⟨Z2965,(R Z6563 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z722,(R Z4052 u76 76),(R (R Z7562 u88 88) u118 118),Z722⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z4957 u76 76) u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2348,Z5749,Z2348,Z2348⟩,⟨Z3177,(R (R (R Z6753 u4 4) u68 68) u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R (R Z6853 u4 4) u68 68),(R u1 Z44 1)⟩,⟨Z979,(R Z4480 u102 102),(R Z7813 u118 118),Z979⟩,⟨(R Z1920 u102 102),Z5142,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2541,(R (R Z6018 u4 4) u68 68),Z2541,Z2541⟩⟩,⟨⟨Z353,Z3613,(R Z7032 u118 118),Z353⟩,⟨(R Z1203 u22 22),Z4728,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u36 Z2048 36),(R Z5282 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2826 63),(R Z6362 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z618,Z3831,(R (R Z7270 u82 82) u118 118),Z618⟩,⟨Z1425,(R Z4869 u102 102),Z1425,Z1425⟩,⟨(R Z2185 u108 108),Z5604,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3005 124),Z6631,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4104 u76 76),Z7606,(R u79 Z749 79)⟩,⟨Z1628,(R Z4999 u76 76),Z1628,Z1628⟩,⟨Z2364,(R Z5807 u102 102),Z2364,Z2364⟩,⟨Z3213,(R (R Z6775 u4 4) u68 68),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3434,(R (R (R Z6872 u4 4) u68 68) u118 118),(R u1 Z200 1)⟩,⟨Z1037,Z4532,Z1037,Z1037⟩,⟨Z1938,Z5175,Z1938,Z1938⟩,⟨(R u49 Z2597 49),Z6070,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3670,Z7097,(R (R Z405 u68 68) u88 88)⟩,⟨Z1277,Z4753,Z1277,Z1277⟩,⟨Z2105,Z5306,Z2105,Z2105⟩,⟨Z2880,Z6418,Z2880,Z2880⟩⟩,⟨⟨Z671,Z3880,(R Z7410 u88 88),Z671⟩,⟨Z1483,Z4889,Z1483,Z1483⟩,⟨(R u44 Z2246 44),Z5657,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3061 127),(R (R Z6715 u4 4) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4172,Z7648,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5028 u76 76) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2393,Z5844,Z2393,Z2393⟩,⟨(R u63 Z3241 63),(R (R (R Z6797 u4 4) u68 68) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z256,Z3489,(R Z6909 u82 82),Z256⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4610 u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2002,Z5219,Z2002,Z2002⟩,⟨(R u36 Z2653 36),Z6135,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z459,Z3733,Z7155,Z459⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4779,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2136,(R Z5455 u102 102),Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6499,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z705,Z4006,(R Z7524 u88 88),Z705⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4918 u76 76),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2318,(R Z5720 u102 102),Z2318,Z2318⟩,⟨Z3124,(R (R Z6736 u4 4) u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4318,Z7693,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R Z5055 u76 76),Z1808,Z1808⟩,⟨Z2454,Z5895,Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R (R Z6815 u4 4) u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R (R Z6838 u4 4) u68 68),(R u65 Z27 65)⟩,⟨Z961,Z4424,(R Z7764 u118 118),Z961⟩,⟨Z1873,Z5101,Z1873,Z1873⟩,⟨(R u113 Z2529 113),(R (R Z5994 u4 4) u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3557,Z6997,(R u15 Z317 15)⟩,⟨(R Z1180 u88 88),Z4678,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2036 36),Z5260,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2764,Z6298,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z519 15),Z3771,(R Z7224 u82 82),(R u15 Z519 15)⟩,⟨Z1390,(R Z4840 u102 102),Z1390,Z1390⟩,⟨Z2167,Z5493,Z2167,Z2167⟩,⟨(R (R Z2988 u26 26) u60 60),Z6579,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4072 u76 76),Z7568,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4963 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2352,(R Z5791 u102 102),Z2352,Z2352⟩,⟨Z3192,(R (R (R Z6757 u4 4) u68 68) u82 82),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3392,(R (R Z6857 u4 4) u68 68),(R u65 Z70 65)⟩,⟨Z988,Z4492,(R Z7832 u118 118),Z988⟩,⟨Z1926,Z5147,Z1926,Z1926⟩,⟨(R u49 Z2545 49),(R (R (R Z6023 u4 4) u68 68) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3617,(R Z7043 u82 82),(R Z375 u4 4)⟩,⟨Z1235,(R Z4738 u76 76),Z1235,Z1235⟩,⟨Z2065,Z5289,Z2065,Z2065⟩,⟨(R u127 Z2841 127),(R Z6375 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3848,(R Z7277 u82 82),(R u15 Z634 15)⟩,⟨(R u124 (R u90 Z1433 90) 124),(R Z4873 u102 102),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u44 Z2191 44),(R Z5620 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3010 90),Z6659,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4120 u76 76),Z7614,(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),(R Z5005 u76 76),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2368,(R Z5813 u102 102),Z2368,Z2368⟩,⟨(R Z3224 u118 118),(R (R (R Z6779 u4 4) u68 68) u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z218,Z3451,(R (R Z6880 u4 4) u68 68),Z218⟩,⟨(R Z1048 u22 22),Z4542,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1942,Z5180,Z1942,Z1942⟩,⟨(R u49 Z2610 49),(R Z6096 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3677,Z7101,(R u1 Z423 1)⟩,⟨(R u90 Z1318 90),(R Z4759 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2110,Z5431,Z2110,Z2110⟩,⟨Z2884,Z6438,Z2884,Z2884⟩⟩,⟨⟨Z683,Z3915,Z7427,Z683⟩,⟨Z1494,Z4894,Z1494,Z1494⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5676 u102 102),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u124 Z3101 124),(R (R Z6720 u4 4) u68 68),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z788 79),Z4188,Z7657,(R u79 Z788 79)⟩,⟨(R u36 Z1725 36),(R Z5033 u76 76),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R Z2398 u102 102),Z5851,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3248 127),(R (R (R Z6802 u4 4) u68 68) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3496,(R Z6951 u88 88),(R Z270 u22 22)⟩,⟨Z1129,Z4628,Z1129,Z1129⟩,⟨Z2009,(R Z5238 u102 102),Z2009,Z2009⟩,⟨(R u124 Z2682 124),Z6146,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z472,Z3739,(R Z7170 u118 118),Z472⟩,⟨Z1344,Z4800,Z1344,Z1344⟩,⟨(R u44 Z2140 44),Z5460,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2930 49),Z6530,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z710,Z4020,(R Z7530 u88 88),Z710⟩,⟨(R u90 Z1532 90),(R Z4926 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2328,Z5728,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R Z6740 u4 4) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z4327,Z7714,(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1812 u100 100),Z5062,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2501 u108 108),(R (R Z5955 u4 4) u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3266 63),(R (R Z6819 u4 4) u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3274 63),(R (R Z6825 u4 4) u68 68),(R u1 Z8 1)⟩,⟨Z936,Z4338,Z7742,Z936⟩,⟨(R u36 Z1819 36),Z5068,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2509 49),(R (R Z5966 u4 4) u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z284,Z3517,Z6961,Z284⟩,⟨Z1141,Z4640,Z1141,Z1141⟩,⟨Z2024,Z5243,Z2024,Z2024⟩,⟨Z2700,(R Z6162 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R Z485 u26 26),Z3749,(R (R Z7203 u82 82) u88 88),(R Z485 u26 26)⟩,⟨Z1364,Z4806,Z1364,Z1364⟩,⟨Z2146,(R Z5475 u102 102),Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z6546,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z715,Z4032,(R Z7545 u88 88),Z715⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z4932 u76 76),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2339,Z5737,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R (R Z6746 u4 4) u68 68) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R (R Z6844 u4 4) u68 68),(R u65 Z32 65)⟩,⟨Z969,Z4444,(R Z7774 u118 118),Z969⟩,⟨Z1896,Z5126,Z1896,Z1896⟩,⟨(R u113 Z2534 113),(R (R Z6003 u4 4) u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3585,Z7010,(R u79 Z335 79)⟩,⟨Z1190,Z4694,Z1190,Z1190⟩,⟨(R u36 Z2041 36),Z5265,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2778 u22 22),Z6318,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z555 79),Z3813,(R Z7241 u82 82),(R u79 Z555 79)⟩,⟨Z1400,Z4851,Z1400,Z1400⟩,⟨Z2172,Z5507,Z2172,Z2172⟩,⟨(R u124 Z2994 124),Z6607,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4086 u76 76) u102 102),Z7591,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4985 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2357,(R Z5798 u102 102),Z2357,Z2357⟩,⟨Z3198,(R (R (R Z6765 u4 4) u68 68) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R (R Z6863 u4 4) u68 68),(R u65 Z126 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4504,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1931,(R Z5161 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2550 49),Z6030,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z383,Z3635,(R (R Z7051 u82 82) u118 118),Z383⟩,⟨(R Z1260 u26 26),(R Z4744 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5297,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2852 127),(R Z6390 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3868,(R Z7313 u88 88),(R u79 Z648 79)⟩,⟨Z1464,Z4879,Z1464,Z1464⟩,⟨(R Z2236 u108 108),Z5635,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6695 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4148,Z7631,(R u15 Z760 15)⟩,⟨Z1659,(R Z5011 u76 76),Z1659,Z1659⟩,⟨Z2378,Z5824,Z2378,Z2378⟩,⟨(R Z3229 u118 118),(R (R Z6787 u4 4) u68 68),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3460,(R Z6887 u88 88),(R u65 Z233 65)⟩,⟨(R u86 Z1058 86),(R Z4594 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1950,Z5189,Z1950,Z1950⟩,⟨(R u113 Z2632 113),(R Z6115 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3688,Z7129,(R u65 Z441 65)⟩,⟨(R u90 Z1327 90),Z4771,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2121,Z5442,Z2121,Z2121⟩,⟨(R (R Z2907 u88 88) u118 118),Z6455,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z693,Z3982,(R Z7501 u88 88),Z693⟩,⟨Z1500,(R Z4906 u76 76),Z1500,Z1500⟩,⟨Z2295,Z5692,Z2295,Z2295⟩,⟨(R u124 Z3115 124),(R (R Z6727 u4 4) u68 68),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z811,Z4212,(R Z7671 u118 118),Z811⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5043 u76 76),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5859,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z6807 u4 4) u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3294 127),(R (R Z6829 u4 4) u68 68),(R u65 Z20 65)⟩,⟨Z940,Z4350,Z7750,Z940⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5089,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2515 49),(R (R Z5982 u4 4) u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3525,Z6974,(R Z295 u102 102)⟩,⟨Z1154,Z4656,Z1154,Z1154⟩,⟨Z2029,(R Z5249 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2738 113),(R Z6195 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3760,(R (R Z7211 u82 82) u88 88),(R u90 Z504 90)⟩,⟨Z1375,Z4810,Z1375,Z1375⟩,⟨(R u44 Z2150 44),(R Z5480 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2956 113),Z6558,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z719,Z4040,(R Z7551 u88 88),Z719⟩,⟨(R u86 Z1541 86),(R Z4953 u76 76),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2344,Z5744,Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R (R (R (R Z6750 u4 4) u68 68) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3342,(R (R Z6848 u4 4) u68 68),(R u1 Z41 1)⟩,⟨Z974,Z4458,(R Z7801 u118 118),Z974⟩,⟨Z1917,Z5135,Z1917,Z1917⟩,⟨(R u113 Z2538 113),(R (R Z6014 u4 4) u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3595,Z7018,(R u79 Z344 79)⟩,⟨Z1200,Z4712,Z1200,Z1200⟩,⟨Z2045,(R Z5279 u102 102),Z2045,Z2045⟩,⟨(R u63 Z2814 63),Z6346,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u44 Z569 44),Z3827,(R (R Z7255 u82 82) u118 118),(R u44 Z569 44)⟩,⟨(R u90 Z1421 90),Z4856,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2182,Z5595,Z2182,Z2182⟩,⟨(R u124 Z3002 124),(R Z6623 u118 118),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4096 u76 76),Z7601,(R u79 Z746 79)⟩,⟨Z1617,(R Z4991 u76 76),Z1617,Z1617⟩,⟨Z2361,(R Z5803 u102 102),Z2361,Z2361⟩,⟨Z3202,(R (R Z6770 u4 4) u68 68),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3420,(R (R Z6868 u4 4) u68 68),(R u65 Z130 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4524,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1935,Z5168,Z1935,Z1935⟩,⟨(R u113 Z2575 113),Z6054,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3654,(R Z7088 u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1267 90),(R Z4748 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2083,Z5302,Z2083,Z2083⟩,⟨Z2872,Z6411,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z659 79),Z3877,Z7346,(R u79 Z659 79)⟩,⟨Z1471,Z4885,Z1471,Z1471⟩,⟨Z2241,Z5651,Z2241,Z2241⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6710 u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4160,Z7644,(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5024 u76 76) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2386,Z5839,Z2386,Z2386⟩,⟨(R u63 Z3237 63),(R (R (R Z6794 u4 4) u68 68) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z244,Z3465,(R Z6899 u118 118),Z244⟩,⟨(R u86 Z1110 86),(R Z4602 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1998,(R Z5213 u102 102),Z1998,Z1998⟩,⟨(R u113 Z2636 113),Z6130,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3704,Z7136,(R u65 Z450 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4776,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2133,Z5450,Z2133,Z2133⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6486 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z697,Z4000,(R Z7512 u88 88),Z697⟩,⟨Z1516,(R Z4914 u76 76),Z1516,Z1516⟩,⟨Z2312,(R Z5717 u102 102),Z2312,Z2312⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R (R Z6731 u4 4) u68 68) u82 82),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4238,(R Z7683 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1773 36),(R Z5050 u76 76),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z6811 u4 4) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3298 127),(R (R Z6835 u4 4) u68 68),(R u65 Z24 65)⟩,⟨Z951,Z4359,Z7755,Z951⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5095,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2526 113),(R (R Z5990 u4 4) u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3547,Z6993,(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z4664,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2033,Z5255,Z2033,Z2033⟩,⟨(R u113 Z2745 113),(R Z6222 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3764,(R Z7218 u82 82),(R u15 Z513 15)⟩,⟨Z1387,Z4831,Z1387,Z1387⟩,⟨Z2154,Z5489,Z2154,Z2154⟩,⟨Z2971,(R Z6564 u118 118),Z2971,Z2971⟩⟩,⟨⟨Z723,(R Z4054 u76 76),(R Z7563 u88 88),Z723⟩,⟨(R u90 Z1545 90),(R Z4959 u76 76),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2349,Z5751,Z2349,Z2349⟩,⟨Z3185,(R (R (R Z6754 u4 4) u68 68) u82 82),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3376,(R (R (R Z6854 u4 4) u68 68) u118 118),(R u1 Z45 1)⟩,⟨Z981,Z4482,(R Z7817 u118 118),Z981⟩,⟨(R Z1922 u102 102),Z5143,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2542 49),(R (R Z6019 u4 4) u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z356,Z3614,(R Z7036 u118 118),Z356⟩,⟨(R Z1204 u22 22),(R Z4733 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u36 Z2049 36),(R Z5284 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2834 127),(R Z6363 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z619 15),Z3832,(R Z7272 u82 82),(R u15 Z619 15)⟩,⟨(R u124 Z1427 124),(R Z4870 u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2186 u108 108),Z5605,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R u90 Z3006 90) 124),Z6639,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4106 u76 76),Z7608,(R u79 Z750 79)⟩,⟨Z1629,(R Z5001 u76 76),Z1629,Z1629⟩,⟨Z2365,(R Z5808 u102 102),Z2365,Z2365⟩,⟨Z3215,(R (R Z6776 u4 4) u68 68),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3436,(R (R Z6873 u4 4) u68 68),(R u1 Z201 1)⟩,⟨(R Z1044 u22 22),Z4536,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1939,Z5177,Z1939,Z1939⟩,⟨(R u49 Z2598 49),Z6072,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z406,Z3671,Z7098,Z406⟩,⟨Z1287,Z4755,Z1287,Z1287⟩,⟨Z2107,Z5307,Z2107,Z2107⟩,⟨Z2881,Z6422,Z2881,Z2881⟩⟩,⟨⟨Z676,Z3881,Z7423,Z676⟩,⟨Z1490,Z4890,Z1490,Z1490⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5659,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3062 127),(R (R (R Z6717 u4 4) u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4174,Z7649,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5029 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2395 u102 102),Z5846,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3242 63),(R (R (R Z6798 u4 4) u68 68) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z258,Z3491,(R Z6910 u82 82),Z258⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4612 u102 102),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2004,Z5221,Z2004,Z2004⟩,⟨(R u36 Z2666 36),Z6138,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z460,Z3735,(R Z7156 u118 118),Z460⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4780,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u44 Z2137 44),Z5457,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2926 49),Z6518,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z706,Z4008,(R Z7525 u88 88),Z706⟩,⟨(R u90 Z1527 90),(R Z4920 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2319,(R Z5721 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3125 63),(R (R Z6737 u4 4) u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4322,(R Z7695 u118 118),(R (R Z885 u22 22) u26 26)⟩,⟨Z1809,Z5058,Z1809,Z1809⟩,⟨Z2478,Z5915,Z2478,Z2478⟩,⟨(R u127 Z3261 127),(R (R (R Z6816 u4 4) u68 68) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,(R (R Z6839 u4 4) u68 68),(R u65 Z28 65)⟩,⟨Z964,Z4428,Z7765,Z964⟩,⟨Z1881,Z5116,Z1881,Z1881⟩,⟨(R u113 Z2530 113),(R (R Z5995 u4 4) u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3559,(R Z6999 u118 118),(R u15 Z320 15)⟩,⟨Z1181,Z4680,Z1181,Z1181⟩,⟨(R u36 Z2037 36),Z5261,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2767,Z6302,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z530 15),Z3773,(R Z7227 u82 82),(R u15 Z530 15)⟩,⟨Z1392,Z4843,Z1392,Z1392⟩,⟨Z2168,Z5495,Z2168,Z2168⟩,⟨(R (R Z2989 u26 26) u60 60),Z6587,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4076 u76 76),Z7569,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4965 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2353,(R Z5792 u102 102),Z2353,Z2353⟩,⟨Z3194,(R (R (R Z6760 u4 4) u68 68) u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3393,(R (R Z6859 u4 4) u68 68),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z993 u4 4),Z4496,(R Z7838 u118 118),(R Z993 u4 4)⟩,⟨Z1927,(R Z5157 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2546 49),(R (R Z6025 u4 4) u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z376 u4 4),Z3618,(R Z7045 u82 82),(R Z376 u4 4)⟩,⟨Z1247,(R Z4739 u76 76),Z1247,Z1247⟩,⟨Z2066,Z5292,Z2066,Z2066⟩,⟨(R u127 Z2846 127),(R Z6378 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z643,Z3849,(R Z7282 u82 82),Z643⟩,⟨(R u124 (R u90 Z1435 90) 124),(R Z4875 u102 102),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u44 Z2193 44),(R Z5621 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z3011 90),Z6663,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z755 79),Z4122,Z7617,(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),(R Z5006 u76 76),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2369,(R Z5815 u102 102),Z2369,Z2369⟩,⟨(R Z3225 u118 118),(R (R Z6781 u4 4) u68 68),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3452,(R (R (R Z6881 u4 4) u68 68) u118 118),(R u65 Z221 65)⟩,⟨(R u86 Z1051 86),Z4544,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1943,Z5182,Z1943,Z1943⟩,⟨(R u113 Z2621 113),Z6098,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3680,Z7108,(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z4762,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2112,Z5432,Z2112,Z2112⟩,⟨Z2885,(R Z6442 u118 118),Z2885,Z2885⟩⟩,⟨⟨Z688,(R Z3938 u102 102),Z7437,Z688⟩,⟨Z1495,Z4895,Z1495,Z1495⟩,⟨(R u44 Z2255 44),(R Z5677 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3106 124),(R (R Z6721 u4 4) u68 68),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z792 79),Z4194,Z7663,(R u79 Z792 79)⟩,⟨Z1737,(R Z5035 u76 76),Z1737,Z1737⟩,⟨(R Z2399 u102 102),Z5853,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3249 127),(R (R (R Z6803 u4 4) u68 68) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3498,(R Z6952 u88 88),(R Z272 u22 22)⟩,⟨Z1130,Z4630,Z1130,Z1130⟩,⟨Z2010,Z5239,Z2010,Z2010⟩,⟨(R u124 Z2684 124),Z6147,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R Z480 u26 26),Z3741,Z7171,(R Z480 u26 26)⟩,⟨Z1345,Z4801,Z1345,Z1345⟩,⟨Z2141,Z5461,Z2141,Z2141⟩,⟨(R u49 Z2932 49),Z6535,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z711,Z4022,(R Z7535 u88 88),Z711⟩,⟨(R u90 Z1533 90),(R (R Z4928 u76 76) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2329,Z5729,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z6741 u4 4) u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z917,Z4328,(R Z7728 u118 118),Z917⟩,⟨(R Z1813 u100 100),(R Z5064 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2502 u108 108),(R (R Z5958 u4 4) u68 68),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3267 63),(R (R Z6820 u4 4) u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u124 Z3291 124) 127),(R (R Z6826 u4 4) u68 68),(R u1 Z12 1)⟩,⟨Z937,Z4342,Z7744,Z937⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5069,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2510 49),(R (R (R Z5974 u4 4) u68 68) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3521,Z6962,(R u86 Z285 86)⟩,⟨Z1142,Z4646,Z1142,Z1142⟩,⟨Z2025,Z5244,Z2025,Z2025⟩,⟨(R u49 Z2706 49),Z6166,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3756,(R (R Z7204 u82 82) u88 88),(R u90 Z491 90)⟩,⟨Z1366,Z4807,Z1366,Z1366⟩,⟨(R u44 Z2147 44),(R Z5476 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u113 Z2952 113),Z6547,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z716,Z4034,(R Z7546 u88 88),Z716⟩,⟨(R u90 Z1538 90),(R Z4933 u76 76),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2340,Z5739,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R (R Z6747 u4 4) u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R (R Z6845 u4 4) u68 68),(R u65 Z34 65)⟩,⟨Z970,Z4448,Z7778,Z970⟩,⟨Z1911,(R Z5129 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2535 113),(R (R Z6004 u4 4) u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3586,Z7012,(R u79 Z340 79)⟩,⟨Z1191,Z4696,Z1191,Z1191⟩,⟨(R u36 Z2042 36),Z5267,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2779 u22 22),Z6334,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z556 79),Z3814,(R Z7249 u82 82),(R u79 Z556 79)⟩,⟨Z1402,Z4852,Z1402,Z1402⟩,⟨Z2179,Z5587,Z2179,Z2179⟩,⟨(R u124 (R u90 Z2995 90) 124),Z6614,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4087 u76 76) u102 102),Z7596,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4987 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2358,(R Z5799 u102 102),Z2358,Z2358⟩,⟨Z3199,(R (R Z6767 u4 4) u68 68),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R (R Z6865 u4 4) u68 68),(R u65 Z127 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4512,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1932,(R Z5162 u102 102),Z1932,Z1932⟩,⟨(R u49 Z2551 49),Z6042,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z394,Z3637,(R Z7052 u82 82),Z394⟩,⟨(R u90 Z1262 90),(R Z4745 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2080 u102 102),Z5298,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2855,(R (R Z6394 u88 88) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z656 79),Z3873,Z7333,(R u79 Z656 79)⟩,⟨Z1465,Z4880,Z1465,Z1465⟩,⟨(R Z2237 u108 108),Z5637,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6698,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4154 u102 102),Z7640,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5021 u76 76) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2380,Z5828,Z2380,Z2380⟩,⟨(R u63 Z3232 63),(R (R Z6790 u4 4) u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3462,Z6891,(R u65 Z237 65)⟩,⟨(R u86 Z1059 86),(R Z4596 u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1977,Z5191,Z1977,Z1977⟩,⟨(R u113 Z2633 113),Z6118,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3697,Z7131,(R u65 Z446 65)⟩,⟨(R u90 Z1330 90),Z4772,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2122,Z5443,Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u118 118),Z6470,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z694,Z3990,(R Z7502 u88 88),Z694⟩,⟨Z1503,(R Z4909 u76 76),Z1503,Z1503⟩,⟨Z2300,Z5702,Z2300,Z2300⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z6728 u4 4) u68 68),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4217 u102 102),Z7672,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5044 u76 76),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5861,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z6808 u4 4) u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u124 Z3295 124) 127),(R (R Z6830 u4 4) u68 68),(R u65 Z21 65)⟩,⟨Z948,Z4354,Z7751,Z948⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5090,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2518 49),(R (R Z5983 u4 4) u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z300,Z3536,Z6975,Z300⟩,⟨Z1155,Z4658,Z1155,Z1155⟩,⟨Z2030,Z5251,Z2030,Z2030⟩,⟨(R u113 Z2739 113),(R Z6203 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3761,(R (R (R Z7213 u82 82) u88 88) u118 118),(R u90 Z505 90)⟩,⟨Z1376,Z4812,Z1376,Z1376⟩,⟨(R u44 Z2151 44),Z5481,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2958 113),Z6559,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z720,Z4046,(R Z7556 u88 88),Z720⟩,⟨Z1542,(R Z4954 u76 76),Z1542,Z1542⟩,⟨Z2345,Z5746,Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R (R (R Z6751 u4 4) u68 68) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3366,(R (R Z6849 u4 4) u68 68),(R u1 Z42 1)⟩,⟨Z975,Z4468,(R Z7806 u118 118),Z975⟩,⟨(R Z1918 u102 102),(R Z5139 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2539 113),(R (R Z6015 u4 4) u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3596,(R Z7020 u118 118),(R u79 Z346 79)⟩,⟨Z1201,Z4718,Z1201,Z1201⟩,⟨Z2046,(R Z5280 u102 102),Z2046,Z2046⟩,⟨(R u63 Z2815 63),(R Z6350 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u44 Z581 44),Z3829,(R Z7256 u82 82),(R u44 Z581 44)⟩,⟨(R u90 Z1422 90),Z4858,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2183 u108 108),(R Z5599 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3003 124),(R Z6624 u118 118),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4098 u76 76),Z7604,(R u79 Z747 79)⟩,⟨Z1624,(R (R Z4993 u76 76) u102 102),Z1624,Z1624⟩,⟨Z2362,(R Z5804 u102 102),Z2362,Z2362⟩,⟨Z3203,(R (R Z6772 u4 4) u68 68),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3432,(R (R Z6870 u4 4) u68 68),(R Z139 u68 68)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4526,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1936,Z5173,Z1936,Z1936⟩,⟨(R (R Z2593 u82 82) u118 118),Z6062,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3661,(R Z7091 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1268 90),(R Z4750 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2084,Z5303,Z2084,Z2084⟩,⟨Z2875,Z6414,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z660 79),Z3878,(R Z7403 u88 88),(R u79 Z660 79)⟩,⟨Z1478,Z4886,Z1478,Z1478⟩,⟨(R u44 Z2243 44),(R Z5654 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3056 127),(R (R Z6713 u4 4) u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4164,Z7645,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5025 u76 76) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2387,Z5840,Z2387,Z2387⟩,⟨(R u63 Z3238 63),(R (R (R Z6795 u4 4) u68 68) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z247,Z3467,(R Z6905 u82 82),Z247⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4606 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1999,Z5215,Z1999,Z1999⟩,⟨Z2645,Z6131,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z452 65),Z3706,(R Z7150 u118 118),(R u65 Z452 65)⟩,⟨(R u90 Z1337 90),Z4777,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2134,Z5451,Z2134,Z2134⟩,⟨Z2912,Z6494,Z2912,Z2912⟩⟩,⟨⟨Z702,Z4002,(R Z7518 u88 88),Z702⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4915 u76 76),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2313,(R Z5718 u102 102),Z2313,Z2313⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4240,Z7684,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1774 36),(R Z5051 u76 76),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5879,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z6812 u4 4) u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3299 127),(R (R Z6836 u4 4) u68 68),(R u65 Z25 65)⟩,⟨Z952,Z4360,(R Z7757 u118 118),Z952⟩,⟨(R u36 (R Z1841 u4 4) 36),Z5098,(R u36 (R Z1841 u4 4) 36),(R u36 (R Z1841 u4 4) 36)⟩,⟨(R u113 Z2527 113),(R (R Z5991 u4 4) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3553,Z6994,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z4672,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2034,Z5257,Z2034,Z2034⟩,⟨(R Z2750 u118 118),Z6255,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z517 15),Z3765,(R Z7219 u82 82),(R u15 Z517 15)⟩,⟨Z1388,Z4837,Z1388,Z1388⟩,⟨Z2155,Z5490,Z2155,Z2155⟩,⟨(R Z2986 u60 60),Z6566,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4062 u76 76),(R (R Z7564 u88 88) u118 118),(R u15 Z726 15)⟩,⟨(R u86 Z1546 86),(R Z4960 u76 76),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2350,(R Z5789 u102 102),Z2350,Z2350⟩,⟨Z3186,(R (R (R Z6755 u4 4) u68 68) u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R (R Z6855 u4 4) u68 68),(R u65 Z66 65)⟩,⟨Z983,Z4484,(R Z7828 u118 118),Z983⟩,⟨Z1923,Z5144,Z1923,Z1923⟩,⟨(R u49 Z2543 49),(R (R Z6020 u4 4) u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z369,Z3615,(R (R Z7039 u82 82) u88 88),Z369⟩,⟨(R Z1205 u22 22),(R Z4734 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2050,Z5285,Z2050,Z2050⟩,⟨(R u127 Z2837 127),(R Z6370 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3842,(R Z7274 u82 82),(R u15 Z621 15)⟩,⟨(R u124 Z1429 124),(R Z4871 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2188 u108 108),Z5607,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R u90 Z3007 90) 124),(R Z6647 u118 118),(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4108 u76 76),Z7611,(R u79 Z751 79)⟩,⟨Z1630,(R (R Z5003 u76 76) u102 102),Z1630,Z1630⟩,⟨Z2366,(R Z5810 u102 102),Z2366,Z2366⟩,⟨Z3219,(R (R (R Z6777 u4 4) u68 68) u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3437,(R (R Z6878 u4 4) u68 68),(R u1 Z211 1)⟩,⟨(R Z1045 u22 22),Z4538,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1940,Z5178,Z1940,Z1940⟩,⟨(R u49 Z2607 49),Z6090,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3672,Z7099,(R u1 Z414 1)⟩,⟨(R u90 Z1315 90),Z4756,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2108,Z5309,Z2108,Z2108⟩,⟨Z2882,Z6426,Z2882,Z2882⟩⟩,⟨⟨Z677,Z3885,Z7424,Z677⟩,⟨Z1491,Z4891,Z1491,Z1491⟩,⟨(R u44 Z2249 44),Z5660,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3063 127),(R (R Z6718 u4 4) u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4176,(R Z7650 u118 118),(R u79 Z786 79)⟩,⟨Z1712,(R Z5030 u76 76),Z1712,Z1712⟩,⟨(R Z2396 u102 102),Z5847,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3244 63),(R (R (R Z6799 u4 4) u68 68) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z262,Z3493,(R (R Z6915 u82 82) u118 118),Z262⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4620 u102 102),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2006,Z5235,Z2006,Z2006⟩,⟨(R Z2669 u60 60),Z6139,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z466,Z3737,Z7159,Z466⟩,⟨Z1341,Z4781,Z1341,Z1341⟩,⟨(R u44 Z2138 44),Z5458,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2927 49),Z6522,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z707,(R Z4016 u102 102),(R Z7527 u88 88),Z707⟩,⟨(R u86 Z1528 86),(R Z4922 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2326,(R Z5722 u102 102),Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R (R Z6738 u4 4) u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4325,Z7708,(R (R Z886 u22 22) u26 26)⟩,⟨Z1810,Z5060,Z1810,Z1810⟩,⟨Z2494,Z5943,Z2494,Z2494⟩,⟨(R u127 Z3263 127),(R (R Z6817 u4 4) u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3323,(R (R Z6840 u4 4) u68 68),(R u65 Z29 65)⟩,⟨Z965,(R Z4436 u102 102),(R Z7766 u118 118),Z965⟩,⟨Z1892,(R Z5118 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2531 113),(R (R Z5996 u4 4) u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3561,Z7000,(R u79 Z328 79)⟩,⟨Z1187,Z4682,Z1187,Z1187⟩,⟨Z2038,Z5262,Z2038,Z2038⟩,⟨(R Z2775 u22 22),Z6310,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z531 15),Z3774,(R Z7230 u82 82),(R u15 Z531 15)⟩,⟨Z1393,Z4846,Z1393,Z1393⟩,⟨Z2169,Z5496,Z2169,Z2169⟩,⟨(R Z2990 u26 26),(R Z6595 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4078 u76 76),Z7581,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4979 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2354,(R Z5793 u102 102),Z2354,Z2354⟩,⟨Z3195,(R (R (R Z6761 u4 4) u68 68) u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3394,(R (R Z6860 u4 4) u68 68),Z88⟩,⟨(R Z995 u4 4),Z4498,Z7839,(R Z995 u4 4)⟩,⟨Z1928,(R Z5158 u102 102),Z1928,Z1928⟩,⟨(R u49 Z2547 49),(R (R Z6026 u4 4) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z377,Z3619,(R Z7046 u82 82),Z377⟩,⟨Z1248,(R Z4740 u76 76),Z1248,Z1248⟩,⟨Z2076,Z5293,Z2076,Z2076⟩,⟨(R u127 Z2847 127),(R Z6379 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3854,(R (R Z7290 u82 82) u118 118),(R u79 Z645 79)⟩,⟨(R u124 Z1438 124),Z4876,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2229,(R Z5622 u102 102),Z2229,Z2229⟩,⟨Z3018,Z6670,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z757 79),Z4124,Z7620,(R u79 Z757 79)⟩,⟨Z1655,(R Z5007 u76 76),Z1655,Z1655⟩,⟨Z2370,Z5819,Z2370,Z2370⟩,⟨Z3226,(R (R Z6783 u4 4) u68 68),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3455,(R (R Z6882 u4 4) u68 68),(R u65 Z225 65)⟩,⟨(R u86 Z1052 86),Z4552,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1944,Z5183,Z1944,Z1944⟩,⟨(R u113 Z2622 113),(R Z6103 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,Z7111,(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),Z4765,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2113,(R Z5434 u102 102),Z2113,Z2113⟩,⟨Z2891,Z6446,Z2891,Z2891⟩⟩,⟨⟨Z689,(R Z3976 u76 76),Z7470,Z689⟩,⟨Z1496,Z4898,Z1496,Z1496⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5679 u102 102),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u124 Z3108 124),(R (R Z6722 u4 4) u68 68),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z793 79),Z4202,(R Z7665 u118 118),(R u79 Z793 79)⟩,⟨Z1758,(R Z5038 u76 76),Z1758,Z1758⟩,⟨(R Z2400 u102 102),Z5854,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3250 127),(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z275,Z3500,(R Z6953 u88 88),Z275⟩,⟨Z1132,Z4634,Z1132,Z1132⟩,⟨Z2015,Z5240,Z2015,Z2015⟩,⟨(R u124 Z2688 124),Z6154,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R Z482 u26 26),Z3742,(R Z7181 u82 82),(R Z482 u26 26)⟩,⟨Z1355,Z4802,Z1355,Z1355⟩,⟨Z2143,Z5463,Z2143,Z2143⟩,⟨(R u113 Z2940 113),Z6539,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z712,Z4024,(R Z7539 u88 88),Z712⟩,⟨(R u86 Z1534 86),(R Z4929 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2330,Z5732,Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R (R Z6742 u4 4) u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z922,(R Z4333 u102 102),Z7733,Z922⟩,⟨(R Z1814 u100 100),Z5065,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2503 u108 108),(R (R Z5959 u4 4) u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),(R (R Z6821 u4 4) u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3292 127),(R (R (R Z6827 u4 4) u68 68) u118 118),(R u1 Z18 1)⟩,⟨Z938,Z4344,(R Z7746 u118 118),Z938⟩,⟨(R u36 Z1821 36),Z5070,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2511 49),(R (R (R Z5975 u4 4) u68 68) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3522,Z6965,(R u86 Z287 86)⟩,⟨Z1151,Z4648,Z1151,Z1151⟩,⟨Z2027,Z5246,Z2027,Z2027⟩,⟨(R u49 Z2707 49),(R Z6175 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3758,(R (R Z7205 u82 82) u88 88),(R u90 Z495 90)⟩,⟨Z1369,Z4808,Z1369,Z1369⟩,⟨(R u44 Z2148 44),(R Z5477 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2953 113),Z6554,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z717,Z4036,(R Z7548 u88 88),Z717⟩,⟨(R u90 Z1539 90),(R Z4934 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2342,Z5740,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R (R (R Z6748 u4 4) u68 68) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,Z3335,(R (R (R Z6846 u4 4) u68 68) u118 118),Z35⟩,⟨Z971,Z4454,(R Z7792 u118 118),Z971⟩,⟨Z1912,Z5131,Z1912,Z1912⟩,⟨(R u113 Z2536 113),(R (R Z6006 u4 4) u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3589,(R Z7014 u118 118),(R u79 Z341 79)⟩,⟨Z1192,Z4698,Z1192,Z1192⟩,⟨(R u36 Z2043 36),(R Z5277 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2806,Z6335,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z557 79),Z3817,(R Z7250 u82 82),(R u79 Z557 79)⟩,⟨Z1411,Z4853,Z1411,Z1411⟩,⟨Z2180,(R Z5589 u102 102),Z2180,Z2180⟩,⟨(R u90 Z2998 90),Z6615,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4088 u76 76) u102 102),Z7597,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4988 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2359,(R Z5801 u102 102),Z2359,Z2359⟩,⟨Z3200,(R (R Z6768 u4 4) u68 68),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R (R Z6866 u4 4) u68 68),(R u65 Z128 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4518 u102 102),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1933,(R Z5164 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2569 113),(R Z6046 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3639,(R Z7083 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1264 90),(R Z4746 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2081 u100 100),Z5299,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2859,(R Z6398 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z657 79),Z3874,Z7336,(R u79 Z657 79)⟩,⟨Z1469,Z4883,Z1469,Z1469⟩,⟨(R Z2238 u108 108),Z5639,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6702 u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4156 u102 102),(R Z7641 u118 118),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5022 u76 76) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2381,Z5829,Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R (R Z6792 u4 4) u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3463,Z6893,(R u65 Z238 65)⟩,⟨Z1065,(R Z4597 u102 102),Z1065,Z1065⟩,⟨Z1978,Z5210,Z1978,Z1978⟩,⟨(R u113 Z2634 113),Z6122,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3701,Z7133,(R u65 Z447 65)⟩,⟨(R u90 Z1333 90),Z4773,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2130,(R Z5445 u102 102),Z2130,Z2130⟩,⟨(R (R Z2909 u88 88) u118 118),Z6478,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z695,Z3992,(R Z7506 u88 88),Z695⟩,⟨Z1504,(R Z4910 u76 76),Z1504,Z1504⟩,⟨Z2303,Z5704,Z2303,Z2303⟩,⟨(R u124 Z3119 124),(R (R (R Z6729 u4 4) u68 68) u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4219 u102 102),Z7674,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5046 u76 76),Z1765,Z1765⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5863,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z6809 u4 4) u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u124 Z3296 124) 127),(R (R Z6831 u4 4) u68 68),(R u65 Z22 65)⟩,⟨Z949,Z4357,(R Z7752 u118 118),Z949⟩,⟨(R u36 Z1830 36),Z5091,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2524 49),(R (R Z5986 u4 4) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3540,Z6978,(R u15 Z302 15)⟩,⟨Z1167,Z4660,Z1167,Z1167⟩,⟨(R u36 Z2031 36),Z5253,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2743 113),(R Z6207 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3762,(R (R Z7214 u82 82) u88 88),(R Z507 u76 76)⟩,⟨Z1381,Z4826,Z1381,Z1381⟩,⟨(R u44 Z2152 44),Z5485,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2961,(R Z6562 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z721,Z4048,(R Z7561 u88 88),Z721⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z4955 u76 76),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2347,Z5747,Z2347,Z2347⟩,⟨Z3175,(R (R (R Z6752 u4 4) u68 68) u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R (R Z6850 u4 4) u68 68),(R u1 Z43 1)⟩,⟨Z977,Z4472,Z7807,Z977⟩,⟨(R Z1919 u102 102),Z5141,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2540 113),(R (R Z6016 u4 4) u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z349,Z3602,Z7026,Z349⟩,⟨Z1202,Z4720,Z1202,Z1202⟩,⟨(R u36 Z2047 36),(R Z5281 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2824 63),(R Z6354 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z586 u4 4),Z3830,(R Z7265 u82 82),(R Z586 u4 4)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R Z4868 u102 102),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2184 u108 108),Z5601,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R u90 Z3004 90) 124),Z6626,(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4100 u76 76),Z7605,(R u79 Z748 79)⟩,⟨Z1627,(R Z4995 u76 76),Z1627,Z1627⟩,⟨Z2363,(R Z5806 u102 102),Z2363,Z2363⟩,⟨Z3209,(R (R Z6773 u4 4) u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z194,Z3433,(R (R Z6871 u4 4) u68 68),Z194⟩,⟨Z1023,Z4528,Z1023,Z1023⟩,⟨Z1937,Z5174,Z1937,Z1937⟩,⟨Z2594,Z6064,Z2594,Z2594⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3668,(R Z7094 u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1271 90),Z4751,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2104,Z5304,Z2104,Z2104⟩,⟨Z2878,Z6415,Z2878,Z2878⟩⟩,⟨⟨Z669,Z3879,(R Z7404 u88 88),Z669⟩,⟨Z1482,Z4888,Z1482,Z1482⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5656,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3057 127),(R (R (R Z6714 u4 4) u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4168,Z7646,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5026 u76 76) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2390,Z5843,Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R (R (R Z6796 u4 4) u68 68) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z249,Z3488,(R Z6907 u82 82),Z249⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4608 u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2001,Z5218,Z2001,Z2001⟩,⟨Z2647,Z6134,Z2647,Z2647⟩⟩,⟨⟨Z455,Z3730,Z7154,Z455⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4778,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2135,Z5453,Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6495,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z704,Z4004,(R Z7523 u88 88),Z704⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4917 u76 76),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2317,(R Z5719 u102 102),Z2317,Z2317⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z6735 u4 4) u68 68),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4242,Z7689,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1785,(R Z5053 u76 76),Z1785,Z1785⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5883,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z6814 u4 4) u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3300 127),(R (R (R Z6837 u4 4) u68 68) u118 118),(R u65 Z26 65)⟩,⟨Z960,Z4366,Z7758,Z960⟩,⟨Z1871,Z5099,Z1871,Z1871⟩,⟨(R u113 Z2528 113),(R (R Z5992 u4 4) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3555,Z6995,(R u15 Z314 15)⟩,⟨(R Z1179 u88 88),Z4676,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2035 36),(R Z5259 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2755,Z6279,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z518 15),Z3769,(R Z7220 u82 82),(R u15 Z518 15)⟩,⟨Z1389,Z4838,Z1389,Z1389⟩,⟨Z2156,Z5491,Z2156,Z2156⟩,⟨(R (R Z2987 u26 26) u60 60),Z6571,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4064 u76 76),(R (R Z7566 u88 88) u118 118),(R u15 Z728 15)⟩,⟨Z1553,(R Z4962 u76 76),Z1553,Z1553⟩,⟨Z2351,(R Z5790 u102 102),Z2351,Z2351⟩,⟨Z3188,(R (R (R Z6756 u4 4) u68 68) u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,(R (R Z6856 u4 4) u68 68),(R u65 Z68 65)⟩,⟨Z985,Z4488,Z7829,Z985⟩,⟨Z1925,Z5145,Z1925,Z1925⟩,⟨(R u49 Z2544 49),(R (R (R Z6022 u4 4) u68 68) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z374 u4 4),Z3616,(R Z7040 u82 82),(R Z374 u4 4)⟩,⟨(R Z1208 u22 22),(R Z4736 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2064,Z5288,Z2064,Z2064⟩,⟨(R u127 Z2840 127),(R Z6371 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3847,(R (R Z7276 u82 82) u118 118),(R u15 Z622 15)⟩,⟨(R u90 Z1431 90),(R Z4872 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2189,(R Z5618 u102 102),Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R Z6648 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4112 u76 76),Z7612,(R u79 Z752 79)⟩,⟨Z1631,(R Z5004 u76 76),Z1631,Z1631⟩,⟨Z2367,(R Z5811 u102 102),Z2367,Z2367⟩,⟨Z3222,(R (R Z6778 u4 4) u68 68),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3446,(R (R (R Z6879 u4 4) u68 68) u118 118),(R u1 Z213 1)⟩,⟨(R Z1046 u22 22),Z4540,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1941,Z5179,Z1941,Z1941⟩,⟨(R u49 Z2609 49),(R Z6094 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3675,Z7100,(R u1 Z415 1)⟩,⟨(R u90 Z1317 90),Z4757,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2109,Z5311,Z2109,Z2109⟩,⟨Z2883,Z6434,Z2883,Z2883⟩⟩,⟨⟨Z682,Z3886,Z7426,Z682⟩,⟨Z1493,Z4893,Z1493,Z1493⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5673 u102 102),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u124 Z3099 124),(R (R Z6719 u4 4) u68 68),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z787 79),Z4180,Z7651,(R u79 Z787 79)⟩,⟨(R u36 Z1723 36),(R Z5032 u76 76),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2397,Z5849,Z2397,Z2397⟩,⟨(R u63 Z3247 63),(R (R (R Z6800 u4 4) u68 68) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3495,(R Z6949 u88 88),(R Z268 u22 22)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z4624,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2007,Z5236,Z2007,Z2007⟩,⟨(R u124 Z2678 124),Z6142,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z470,Z3738,Z7169,Z470⟩,⟨Z1343,Z4783,Z1343,Z1343⟩,⟨(R u44 Z2139 44),Z5459,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2929 49),(R Z6526 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z708,Z4018,(R (R Z7529 u88 88) u118 118),Z708⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4925 u76 76),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2327,(R Z5724 u102 102),Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R Z6739 u4 4) u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z887 u22 22),Z4326,(R Z7710 u118 118),(R Z887 u22 22)⟩,⟨Z1811,Z5061,Z1811,Z1811⟩,⟨Z2495,(R (R Z5954 u4 4) u68 68),Z2495,Z2495⟩,⟨Z3264,(R (R Z6818 u4 4) u68 68),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3324,(R (R Z6841 u4 4) u68 68),(R u65 Z30 65)⟩,⟨Z966,Z4438,(R Z7768 u118 118),Z966⟩,⟨Z1893,Z5120,Z1893,Z1893⟩,⟨(R u113 Z2532 113),(R (R Z5998 u4 4) u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3572,Z7001,(R u79 Z331 79)⟩,⟨Z1188,Z4684,Z1188,Z1188⟩,⟨Z2039,Z5263,Z2039,Z2039⟩,⟨(R Z2776 u22 22),Z6311,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z550 79),Z3794,(R Z7231 u82 82),(R u79 Z550 79)⟩,⟨Z1394,Z4848,Z1394,Z1394⟩,⟨Z2170,Z5503,Z2170,Z2170⟩,⟨(R (R Z2991 u26 26) u60 60),Z6603,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4080 u76 76),Z7588,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4982 u76 76) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2355,(R Z5796 u102 102),Z2355,Z2355⟩,⟨Z3196,(R (R (R (R Z6762 u4 4) u68 68) u82 82) u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,(R (R (R Z6861 u4 4) u68 68) u118 118),(R u1 Z102 1)⟩,⟨(R Z996 u4 4),Z4500,(R Z7842 u118 118),(R Z996 u4 4)⟩,⟨Z1929,(R Z5159 u102 102),Z1929,Z1929⟩,⟨(R u49 Z2548 49),(R (R Z6027 u4 4) u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z378 u4 4),Z3620,(R Z7047 u82 82),(R Z378 u4 4)⟩,⟨(R Z1256 u26 26),(R (R Z4742 u76 76) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5294,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),(R Z6386 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3861,(R (R Z7292 u82 82) u118 118),(R u79 Z646 79)⟩,⟨Z1447,Z4877,Z1447,Z1447⟩,⟨Z2230,(R Z5624 u102 102),Z2230,Z2230⟩,⟨(R u63 Z3031 63),Z6691,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z758,Z4130,Z7622,Z758⟩,⟨(R Z1656 u88 88),(R Z5008 u76 76),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2375,Z5820,Z2375,Z2375⟩,⟨(R Z3227 u118 118),(R (R Z6784 u4 4) u68 68),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3456,(R (R (R Z6883 u4 4) u68 68) u118 118),(R u65 Z226 65)⟩,⟨(R u86 Z1053 86),(R Z4592 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1946,Z5186,Z1946,Z1946⟩,⟨(R u113 Z2623 113),Z6110,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3684,Z7112,(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),Z4767,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2115,Z5436,Z2115,Z2115⟩,⟨Z2902,Z6451,Z2902,Z2902⟩⟩,⟨⟨Z690,Z3978,(R Z7491 u88 88),Z690⟩,⟨Z1497,Z4902,Z1497,Z1497⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5689,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u124 Z3110 124),(R (R Z6723 u4 4) u68 68),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z794 79),Z4208,Z7667,(R u79 Z794 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5039 u76 76),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2401,Z5856,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R (R (R Z6805 u4 4) u68 68) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u86 Z276 86),Z3510,(R Z6955 u88 88),(R u86 Z276 86)⟩,⟨Z1135,Z4636,Z1135,Z1135⟩,⟨Z2016,Z5241,Z2016,Z2016⟩,⟨(R u124 Z2691 124),Z6155,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R Z483 u26 26),Z3745,(R Z7195 u82 82),(R Z483 u26 26)⟩,⟨Z1356,(R Z4804 u102 102),Z1356,Z1356⟩,⟨Z2144,(R Z5473 u102 102),Z2144,Z2144⟩,⟨(R u113 Z2943 113),Z6540,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z713,Z4028,(R Z7542 u88 88),Z713⟩,⟨(R u86 Z1535 86),(R Z4930 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2331,Z5734,Z2331,Z2331⟩,⟨(R u127 Z3152 127),(R (R Z6744 u4 4) u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z934,(R Z4334 u102 102),(R Z7739 u118 118),Z934⟩,⟨(R Z1815 u100 100),Z5066,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2504,(R (R (R Z5962 u4 4) u68 68) u82 82),Z2504,Z2504⟩,⟨(R u63 Z3272 63),(R (R Z6822 u4 4) u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36206 ok36206)
