import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32581 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211569) (lf 1098981670956531748) (lf 155653)) (node (lf 127555698237606) (lf 131952335061104) (lf 8707809066472044118084) (lf 127555698237606)) (node (lf 7315628107) (lf 1135009369001230394) (lf 7315628107) (lf 7315628107)) (node (lf 66528037642281) (lf 990900776048754758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10537246853) (lf 3260777) (lf 8707854085975643488294) (lf 10537246853)) (node (lf 31339638579221) (lf 105561169854488) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241820755) (lf 860280996711710732) (lf 6241820755) (lf 6241820755)) (node (lf 132507192074449) (lf 846753699786424332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410069) (lf 89620667072540) (lf 945870276460675120) (lf 3825410069)) (node (lf 105565532897448) (lf 9298113862040845713436) (lf 105565532897448) (lf 105565532897448)) (node (lf 991257) (lf 122608834625572) (lf 991257) (lf 991257)) (node (lf 8121032761) (lf 747678904554389524) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237135) (lf 981884785264377910) (lf 7748515317645549535288) (lf 1237135)) (node (lf 141300197728441) (lf 1008901982096457774) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474257) (lf 882810542271004722) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023663) (lf 8560199058696801173524) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1044949469739221028) (lf 1597587)) (node (lf 15906349227) (lf 1134992876326060056) (lf 9003056051943247773766) (lf 15906349227)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 1062960575552520266) (lf 16040960235) (lf 16040960235))) (node (node (lf 1712271) (lf 3252619) (lf 8117414162626811232298) (lf 1712271)) (node (lf 64325524299797) (lf 117655797940248) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 990868890211549196) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896947) (lf 936825693676109836) (lf 7986896947) (lf 7986896947))) (node (node (lf 14698373275) (lf 1135014318951071772) (lf 8117396152626348228658) (lf 14698373275)) (node (lf 102816351084699) (lf 819747494782468136) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 1004403883113906214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 8707610881700160389140) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1843361) (lf 1135009371618508858) (lf 8707800052675719594040) (lf 1843361)) (node (lf 696389) (lf 102262634922036) (lf 696389) (lf 696389)) (node (lf 1990885) (lf 882806688410271800) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 9003056024455457079316) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1171591) (lf 3342663) (lf 6936777503711955402790) (lf 1171591)) (node (lf 96218744414351) (lf 1008901980485435416) (lf 8707854109065387671632) (lf 96218744414351)) (node (lf 6510223439) (lf 1008922872817385556) (lf 6510223439) (lf 6510223439)) (node (lf 16175177957) (lf 1044950575089516626) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 3359103) (lf 1098976173398310960) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 7084333436405832597532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 828743701672427540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528305913909) (lf 8560117989505461846028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 121506572230805) (lf 954858789453594670) (lf 7748524321546269409330) (lf 121506572230805)) (node (lf 68723839311901) (lf 9298023796645367906344) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369941) (lf 1004411579963850794) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 7305712375291212873748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 30239724199943) (lf 963883583041880142) (lf 8707746011679214305340) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 1008923970718318644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 990896933999181884) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 107756703318052) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033517067) (lf 3473755) (lf 8117414160427787976742) (lf 5033517067)) (node (lf 32439284441139) (lf 981884780365135896) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 1080983765390327898) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 1099008064269221996) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771907383428) (lf 113262784528408) (lf 1062952873400696880) (lf 85771907383428)) (node (lf 35737953542185) (lf 9297978754052024352796) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839167513) (lf 990873288258060308) (lf 5839167513) (lf 5839167513)) (node (lf 2023543) (lf 9002902897670079692812) (lf 2023543) (lf 2023543))) (node (node (lf 778273) (lf 107215269134388) (lf 9002956961756329164850) (lf 778273)) (node (lf 532543) (lf 864786790262145070) (lf 532543) (lf 532543)) (node (lf 1008927827197329564) (lf 122609103093808) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056863) (lf 7453331363877431509012) (lf 1056863) (lf 1056863))) (node (node (lf 8486322024707295297670) (lf 1080981569252753494) (lf 8707908141265799938108) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 9298023804341949300790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274535) (lf 990899676537126980) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 1098976173398310948) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 1044942872669356068) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 138549404860536) (lf 8707908145663846449220) (lf 10994736881380318601250)) (node (lf 7315529797) (lf 954868682172563520) (lf 7315529797) (lf 7315529797)) (node (lf 132506789404841) (lf 1044957722384859206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3154239499) (lf 3375473) (lf 936842186350526506) (lf 3154239499)) (node (lf 64325524299827) (lf 1008919572671741976) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 860290892316508172) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419314385) (lf 1044912086343516172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959660571) (lf 837759151358033948) (lf 1098992666072973360) (lf 3959660571)) (node (lf 32439015923739) (lf 981870488727535644) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 115461539381284) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615675) (lf 828743699055018004) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826959) (lf 100066497855542) (lf 7674737348549831868472) (lf 1826959)) (node (lf 1153027620231151776) (lf 864791188308672564) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1153045214564941984) (lf 909832140035276850) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 8117504222524730900500) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 1044956066809085988) (lf 4630618117)) (node (lf 15839232170) (lf 864783491727163416) (lf 8707800062571324244042) (lf 15839232170)) (node (lf 114912858300559) (lf 8855419053356566134862) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 1098989367538212938) (lf 16040943819) (lf 16040943819))) (node (node (lf 114359947870348) (lf 3449251) (lf 7748569353144496685098) (lf 114359947870348)) (node (lf 1499191) (lf 1135026961187029016) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 1044957718492545036) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846332147) (lf 1098955282677366796) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537319477269) (lf 864783498371137576) (lf 7231970451485188653106) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 1080956277062271016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321755) (lf 1004413778718703654) (lf 6510321755) (lf 6510321755)) (node (lf 68727329235005) (lf 801722100888240148) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 352291) (lf 954870336271843392) (lf 8707809059874974351416) (lf 352291)) (node (lf 125357547602052) (lf 1080969471201902644) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990887) (lf 945860937456959544) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 846767993437601828) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 8707664934791293583398) (lf 11208351879)) (node (lf 1071961176664260774) (lf 102258474123288) (lf 9003074071839315427408) (lf 1071961176664260774)) (node (lf 62128917192783) (lf 1135023662652391508) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1098993770618060882) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496403) (lf 3506559) (lf 909828284765110320) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 9297942725255005323292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1004410478975811604) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582258228) (lf 7748479264659274694668) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 121506572181645) (lf 981891932828155950) (lf 7674755359649806499890) (lf 121506572181645)) (node (lf 12953559227) (lf 927833890268758056) (lf 12953559227) (lf 12953559227)) (node (lf 105181121531399715726983196) (lf 1044940128319766570) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139104664527037) (lf 8560090972305744085012) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88859811120682653817520134) (lf 1135020366734786638) (lf 8707755018878469062716) (lf 88859811120682653817520134)) (node (lf 663623) (lf 1080983764853276724) (lf 663623) (lf 663623)) (node (lf 7852564549) (lf 891820491177246788) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 127550328537124) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624254603) (lf 3318163) (lf 8560172046994641551398) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 1135007169977434136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211795902611) (lf 1135030259722158176) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856946225) (lf 6936642381429482881036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954848892909928580) (lf 119859854393368) (lf 936856480001851440) (lf 954848892909928580)) (node (lf 66524279119913) (lf 837755300651417628) (lf 66524279119913) (lf 66524279119913)) (node (lf 991319) (lf 1062930883168428052) (lf 991319) (lf 991319)) (node (lf 7986798647) (lf 8707773006888699510796) (lf 7986798647) (lf 7986798647))) (node (node (lf 188431) (lf 123158389325876) (lf 9003056040948131495986) (lf 188431)) (node (lf 1581247) (lf 1135002771930906670) (lf 1581247) (lf 1581247)) (node (lf 1135030266232471708) (lf 120959097602096) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 974959) (lf 8707709960891962720276) (lf 974959) (lf 974959))) (node (node (lf 57727112241189) (lf 1135024766928781398) (lf 8560181070686570725444) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 1008906380142968886) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257863) (lf 1062957277017636932) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 909828284765110308) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 990900775847247908) (lf 1335429)) (node (lf 11745452171) (lf 819740897712504856) (lf 8707773038774536716358) (lf 11745452171)) (node (lf 7315529741) (lf 8265123235300205346880) (lf 7315529741) (lf 7315529741)) (node (lf 1080992019110461608) (lf 1099000917913403462) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171595) (lf 3506545) (lf 7674647268860702900266) (lf 1171595)) (node (lf 33538930286629) (lf 981901273039798296) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241820741) (lf 891789698409218060) (lf 6241820741) (lf 6241820741)) (node (lf 1153054011731837136) (lf 7231871351402665394188) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537361555) (lf 954870333855924252) (lf 1099005860212703280) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 9298167905236374257692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 127556167467044) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599027) (lf 936830091722522644) (lf 16980599027) (lf 16980599027))) (node (node (lf 6509830173) (lf 864793393975787578) (lf 7674755362948341383224) (lf 6509830173)) (node (lf 581699) (lf 1080963973643681844) (lf 581699) (lf 581699)) (node (lf 876645) (lf 990896933328093234) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 8117513229723985657876) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1155205) (lf 3440961) (lf 1099008059235991588) (lf 1155205)) (node (lf 15839232140) (lf 1008898681950502936) (lf 8707854105766852788298) (lf 15839232140)) (node (lf 113813078204559) (lf 1008919574282502222) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 990906273606893648) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3219847) (lf 9002947950159027896362) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 131949449314328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 1098955282677751820) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 8560090967907697573900) (lf 16577880243) (lf 16577880243))) (node (node (lf 51131384569869) (lf 1134999476013858856) (lf 7305793456577180106802) (lf 51131384569869)) (node (lf 35738222026805) (lf 8855256902879259574312) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369947) (lf 1004423674323501094) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 909808493555744788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1466531) (lf 1008911880586788928) (lf 9003056044246666379320) (lf 1466531)) (node (lf 56630687948871) (lf 981897974504865844) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 1098983324787834936) (lf 1925315) (lf 1925315)) (node (lf 1157563658807279808) (lf 1044926379994693668) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 7305739406784581795878) (lf 13356032135)) (node (lf 35737416622121) (lf 117653515960344) (lf 9003074078436385194076) (lf 35737416622121)) (node (lf 7584096337) (lf 8855446079352376918102) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801155093) (lf 95668450738200) (lf 1062950674377408560) (lf 46732801155093)) (node (lf 31339772813337) (lf 954848888547082268) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 909808494965243924) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664576213) (lf 7674728317161321299980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117288054694580748428) (lf 95668451344430) (lf 8707773027779420438578) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 8855401018067335692328) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766869) (lf 105015708942384) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 7305739396888977145876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100616656707719) (lf 1008922875703066708) (lf 9002920938456868274236) (lf 100616656707719)) (node (lf 7047094341) (lf 1135030259721961524) (lf 7047094341) (lf 7047094341)) (node (lf 16443580645) (lf 909834883244310596) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 846774590507466788) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624369291) (lf 3490145) (lf 8560199068592405823526) (lf 13624369291)) (node (lf 133603213598867) (lf 1080966172666970136) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 127556167467103) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129454063665) (lf 8117234002149041668108) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838675991) (lf 131954482479128) (lf 1098986069003108400) (lf 5838675991)) (node (lf 66524816023577) (lf 8855301932278463594524) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967253) (lf 122606686879780) (lf 8120967253) (lf 8120967253)) (node (lf 16577781975) (lf 8707800028486463782924) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319063) (lf 8053612596) (lf 7453331383668640809016) (lf 1319063)) (node (lf 1581121) (lf 864786794020339758) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 127558314950704) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 7748515297854340235284) (lf 2105591) (lf 2105591))) (node (node (lf 31339370061861) (lf 119859854639194) (lf 8117477227315245695044) (lf 31339370061861)) (node (lf 8634058124478159274122) (lf 864793391090106426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 1098986069003329604) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 1062950674377408548) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1044946171204288548) (lf 1335431)) (node (lf 15771984011) (lf 981870486713761816) (lf 9002947965552190685254) (lf 15771984011)) (node (lf 7315628045) (lf 1080969471739166784) (lf 7315628045) (lf 7315628045)) (node (lf 1925227) (lf 990902975072010314) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3228021) (lf 7674674290458467172394) (lf 11745222795)) (node (lf 64325255864357) (lf 1135023662652096536) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704818709) (lf 936825694683004940) (lf 5704818709) (lf 5704818709)) (node (lf 7986913395) (lf 846753699786522636) (lf 7986913395) (lf 7986913395))) (node (node (lf 12550627475) (lf 1080953531236483100) (lf 7305739413381651562546) (lf 12550627475)) (node (lf 138001394393267) (lf 783718697629237288) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 134153237332004) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 1098959680723779604) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319069) (lf 1008908582051905594) (lf 8707773031077955321912) (lf 1319069)) (node (lf 1630403) (lf 954865381221548084) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 1098983324385181746) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 8560280123490093989908) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 846767993437683750) (lf 13221601413)) (node (lf 25841409253391) (lf 864786790262095896) (lf 8560235120479169036368) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 8855401042256591503444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 1062963874087403600) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161191059) (lf 3441021) (lf 846774590507466800) (lf 14161191059)) (node (lf 101717107957911) (lf 7084306414808068325404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 860280997248581652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007157) (lf 7453313345080875483148) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 864786796906020910) (lf 8117450195821876772914) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 7896071247040891846696) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 860288695306485802) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 1098959680723877908) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414891845003001860) (lf 105564055994432) (lf 7674728343549600366652) (lf 88255274414891845003001860)) (node (lf 1035945575865442498) (lf 1008922871206674484) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8929278100447367282850) (lf 909832140706365500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 936842186350477348) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138699) (lf 3277145) (lf 7231970444888118886438) (lf 1138699)) (node (lf 1369129474381430824) (lf 8053489688) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16175079633) (lf 1135024762164019286) (lf 16175079633) (lf 16175079633)) (node (lf 16040943823) (lf 1062977070374420584) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980840616371454885892) (lf 107214597963800) (lf 909830483788398640) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 1134992876326256668) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 945860935041040404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908754132) (lf 9002893890470824935436) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 8117414157133615890572) (lf 100066497314868) (lf 8560226096787239862322) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 1008898683561574440) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890928797) (lf 122608700391472) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872510601273245884) (lf 8560117993903508357140) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6715398561535624495238) (lf 1135023667417153620) (lf 8707800054874742849596) (lf 6715398561535624495238)) (node (lf 6107553867) (lf 8043645207327418089526) (lf 6107553867) (lf 6107553867)) (node (lf 16443547845) (lf 945863686705791044) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 936846584397053988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1946263563) (lf 3260771) (lf 8560226090190170095654) (lf 1946263563)) (node (lf 1089973376418857106) (lf 963875879145439256) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929188018558074372242) (lf 105012755988492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991730552880) (lf 747674506507878412) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282159239) (lf 138549404860440) (lf 990902974870536240) (lf 12282159239)) (node (lf 105565532897448) (lf 927827293198991388) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120868889) (lf 105015977410596) (lf 8120868889) (lf 8120868889)) (node (lf 8658034805) (lf 8707854071681992327180) (lf 8658034805) (lf 8658034805))) (node (node (lf 1269911) (lf 837769597188259894) (lf 9002857885863061717048) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 9298113871936450363438) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827031) (lf 134153237332016) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 9002893894868871446548) (lf 2056439) (lf 2056439))) (node (node (lf 12416524455) (lf 123156242038880) (lf 8117504248913009967172) (lf 12416524455)) (node (lf 5436432397) (lf 981886981401952314) (lf 5436432397) (lf 5436432397)) (node (lf 7584161895) (lf 936857580520210502) (lf 7584161895) (lf 7584161895)) (node (lf 3326251) (lf 936852081955274788) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 891820483057057828) (lf 90119)) (node (lf 1400875) (lf 131954482544752) (lf 9002956971651933814852) (lf 1400875)) (node (lf 6241738765) (lf 8265069192104676802624) (lf 6241738765) (lf 6241738765)) (node (lf 7584161833) (lf 1004423676470984774) (lf 7584161833) (lf 7584161833))) (node (node (lf 1155205) (lf 3244397) (lf 8707908129171172032550) (lf 1155205)) (node (lf 64325255864371) (lf 954876376337989656) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704933445) (lf 76972189679628) (lf 5704933445) (lf 5704933445)) (node (lf 141303419347177) (lf 882782497342259212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330428900450345598996) (lf 107212853116956) (lf 990906273405468720) (lf 10330428900450345598996)) (node (lf 12886417576) (lf 8265105201110486532124) (lf 12886417576) (lf 12886417576)) (node (lf 12691900407449786155032) (lf 111063492804644) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 113643749955258445950943288) (lf 765693303332306964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1564823) (lf 1008906383028650038) (lf 8117450199120411656248) (lf 1564823)) (node (lf 869299194305118368) (lf 9298167915131978907694) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123709890896033) (lf 882803389875388466) (lf 123709890896033) (lf 123709890896033)) (node (lf 2023647) (lf 8707773011286746021908) (lf 2023647) (lf 2023647)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 1062963868517138468) (lf 7158066364012550996100)) (node (lf 15906201741) (lf 783718697226534936) (lf 9003074066341757288518) (lf 15906201741)) (node (lf 100949364644900102929432590) (lf 963883578008715342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 1062960569982378058) (lf 16846266603) (lf 16846266603))) (node (node (lf 1319053) (lf 3375481) (lf 9002857878166480322602) (lf 1319053)) (node (lf 64324987297813) (lf 1135024762163740696) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1044912086343737356) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332403) (lf 990868890009862156) (lf 8255332403) (lf 8255332403))) (node (node (lf 8043618171440365453450) (lf 783718705078321192) (lf 8560118010396182773810) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 864783491727261736) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 882796792805621798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 6936741465019331723284) (lf 2072701) (lf 2072701))) (node (node (lf 15101075617) (lf 1135014320964337722) (lf 9002947957855609290808) (lf 15101075617)) (node (lf 125908377182341) (lf 1135009369000722484) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 891817741928415288) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 9003074038853966594068) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1237127) (lf 3162443) (lf 7231925408891845099558) (lf 1237127)) (node (lf 131403384971431) (lf 1080959575597105176) (lf 9003002014245277368400) (lf 131403384971431)) (node (lf 7583965263) (lf 9298167936022699835476) (lf 7583965263) (lf 7583965263)) (node (lf 16980517101) (lf 1044950569250971730) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161436819) (lf 3383707) (lf 846777889042399280) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 860290892853379092) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329169461) (lf 8707691942095406694412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121508719730843) (lf 963865988708352046) (lf 8117459203021131530290) (lf 121508719730843)) (node (lf 68723570810909) (lf 7896134297435675148328) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820701) (lf 936842187357421610) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653501) (lf 7453286327881157722132) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 56628540203047) (lf 1008919579315667022) (lf 9002893916859104002108) (lf 56628540203047)) (node (lf 5436399685) (lf 1080981565829988404) (lf 5436399685) (lf 5436399685)) (node (lf 7047258149) (lf 990895278490615868) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 111055640854564) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3490139) (lf 8707709970787567370278) (lf 9597722763)) (node (lf 63225878470707) (lf 1008906378532012056) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020455122562727954) (lf 1135026961187274842) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 1099008059235991647) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848892909928580) (lf 116561319460888) (lf 1098981670956531760) (lf 954848892909928580)) (node (lf 35737953542169) (lf 7084387479601361141788) (lf 35737953542169) (lf 35737953542169)) (node (lf 794711) (lf 1044940126843371540) (lf 794711) (lf 794711)) (node (lf 8121147479) (lf 7674755338759085572108) (lf 8121147479) (lf 8121147479))) (node (node (lf 221207) (lf 116561319460916) (lf 8560280139982768406578) (lf 221207)) (node (lf 516155) (lf 954858784151732270) (lf 516155) (lf 516155)) (node (lf 9298167940976811344028) (lf 114362027737136) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007735) (lf 7674692292762348781588) (lf 1007735) (lf 1007735))) (node (node (lf 1384489) (lf 1080981571400237142) (lf 9003056046445689634876) (lf 1384489)) (node (lf 129207314800843) (lf 8265096208204882935862) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 1044942878508122180) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 846777889042399268) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1062957271447273508) (lf 1106053)) (node (lf 10994736874783047434250) (lf 138551552344184) (lf 9003056050843736145988) (lf 10994736874783047434250)) (node (lf 5436383245) (lf 9298113881832055013440) (lf 5436383245) (lf 5436383245)) (node (lf 132506789388457) (lf 1062958370959122502) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301723147) (lf 3408241) (lf 1044928579018031146) (lf 5301723147)) (node (lf 29140480991253) (lf 1080977167783411736) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 882810539720867852) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464107210014928) (lf 1062926485121433612) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6107144219) (lf 878304192388087836) (lf 1044950569250865200) (lf 6107144219)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 104575551798932480008470554) (lf 115455096930340) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255332411) (lf 846758097832935444) (lf 8255332411) (lf 8255332411))) (node (node (lf 8191210140627507527822) (lf 107214598504502) (lf 7748524324844804292664) (lf 8191210140627507527822)) (node (lf 1153027620231119008) (lf 954863182198259764) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005126304) (lf 936853737799548978) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1827007) (lf 8560226080294565445652) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1098999263142838308) (lf 2483200005)) (node (lf 15839084684) (lf 927833887449874456) (lf 9002947967751213940810) (lf 15839084684)) (node (lf 131405666967751) (lf 981897976518230094) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3473785) (lf 8117504234619358806058) (lf 1204243)) (node (lf 31339772796967) (lf 1080987063388209176) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 1062954524816015372) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 6789203536828359393292) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537050976269) (lf 981877088682983464) (lf 7453331380370105925682) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 92367030222888) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 945847187588923430) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 828743699055116308) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 417827) (lf 963875884313002048) (lf 8707854095871248138296) (lf 417827)) (node (lf 1026937276495052932) (lf 105561169854516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 945857083193573432) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 882796790993436708) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 9002812839971183280166) (lf 13355835527)) (node (lf 1071961176664260750) (lf 105557411659800) (lf 8707908153360427843666) (lf 1071961176664260750)) (node (lf 794705) (lf 8265123247394833252438) (lf 794705) (lf 794705)) (node (lf 7584211023) (lf 1044956072647655516) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944596496389) (lf 3539327) (lf 936849882931986480) (lf 15944596496389)) (node (lf 1515577) (lf 819740897712701468) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 891794096455729172) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 8560136003903971360780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 121508719730837) (lf 1008901984982138926) (lf 7748542335944778924082) (lf 121508719730837)) (node (lf 106115557187741) (lf 7896161319033439420456) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890978005) (lf 1062954526829281322) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 9002812830075578630164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 100617059377319) (lf 1135020368882270286) (lf 7674755365147364638780) (lf 100617059377319)) (node (lf 7047094343) (lf 119854821228596) (lf 7047094343) (lf 7047094343)) (node (lf 7852564517) (lf 891820484734795844) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 129749620228132) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11476787339) (lf 3375457) (lf 8707745999584586399782) (lf 11476787339)) (node (lf 102816619585683) (lf 954865381221548056) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361361107) (lf 1135039055815180400) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722695761) (lf 7231790286609372577804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116558702747780) (lf 123156241842200) (lf 990899676335603760) (lf 116558702747780)) (node (lf 66524279119897) (lf 9297996768450533867548) (lf 66524279119897) (lf 66524279119897)) (node (lf 712729) (lf 1062972117538930708) (lf 712729) (lf 712729)) (node (lf 7986667575) (lf 9002920912068589207564) (lf 7986667575) (lf 7986667575))) (node (node (lf 778263) (lf 131952334995508) (lf 9003074055346641010738) (lf 778263)) (node (lf 1564859) (lf 819750797746552878) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 120952655151152) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 9002857866071852417044) (lf 974943) (lf 974943))) (node (node (lf 31339370061863) (lf 1008926174237950042) (lf 8707755023276515573828) (lf 31339370061863)) (node (lf 981897982089117834) (lf 1080963974181027894) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257831) (lf 1062957271447494724) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 936849882931986468) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1044943972181000228) (lf 1597573)) (node (lf 15772016811) (lf 864776894657298456) (lf 8117504250012521594950) (lf 15772016811)) (node (lf 7315628101) (lf 8855446067257749012544) (lf 7315628101) (lf 7315628101)) (node (lf 128108541542568) (lf 936859785985917002) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1171591) (lf 3539313) (lf 8560090984400371990570) (lf 1171591)) (node (lf 33538930286613) (lf 1008922871206674456) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852499029) (lf 1004411577950584844) (lf 7852499029) (lf 7852499029)) (node (lf 1153054011731804368) (lf 8560036924712169029644) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537361547) (lf 963877533110681628) (lf 1099008059235991600) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 1080949680529866780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 127550328922148) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599019) (lf 990873288056274964) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362346521) (lf 878307492936286266) (lf 7748542339243313807416) (lf 4362346521)) (node (lf 614467) (lf 100063611633716) (lf 614467) (lf 614467)) (node (lf 942181) (lf 990889780932476978) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 8560235087493820203028) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1220741) (lf 3473729) (lf 7674611237864660615206) (lf 1220741)) (node (lf 1433647) (lf 1080956277062172696) (lf 8707908148962381332554) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1080977168320561230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 1044949475577888848) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3375485) (lf 8560235099588448108586) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1135039055815114776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 105013292859412) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315731) (lf 8707664920497642422284) (lf 16846315731) (lf 16846315731))) (node (node (lf 85835946946058649289785356) (lf 95668450787374) (lf 7453367409167124955186) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 819747499211669544) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869853) (lf 1098969576328912934) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792886373586534460) (lf 936830091722620948) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10773132748219717271556) (lf 1008913531800387648) (lf 9003074058645175894072) (lf 10773132748219717271556)) (node (lf 98531217821735768159698950) (lf 1080977167783411764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 882810542942093372) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 1062940778772611108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3277139) (lf 7674674288259443916838) (lf 1384583)) (node (lf 62125695688745) (lf 119852807651352) (lf 9003074085033454960744) (lf 62125695688745)) (node (lf 132506252353743) (lf 1008923972329013334) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 1098999268176199772) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 107214061027352) (lf 1098979471933243440) (lf 46732801187861)) (node (lf 66524279136309) (lf 1008892084880834588) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917328870719638) (lf 1004413777510744084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461525) (lf 8117450174931155845132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414157133615939732) (lf 107214061633582) (lf 9002920932959310135346) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 963862687287787560) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733455517) (lf 105015977410608) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 7453313349478921994260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875314855) (lf 1008922877850550356) (lf 7748569363040101335100) (lf 127005875314855)) (node (lf 860229) (lf 131949449314356) (lf 860229) (lf 860229)) (node (lf 15638241477) (lf 1004413780731969604) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 882803388063301668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624500363) (lf 3514795) (lf 8707773021182350671910) (lf 13624500363)) (node (lf 837769598262853778) (lf 102262634922008) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605092909203) (lf 134153237332063) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991999184976) (lf 8559955859918876213260) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838921751) (lf 10939727896) (lf 936857579513495600) (lf 5838921751)) (node (lf 66524279021593) (lf 864776898415689756) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510256153) (lf 105014769303588) (lf 6510256153) (lf 6510256153)) (node (lf 16577781943) (lf 9002947933666353479692) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319055) (lf 13087211572) (lf 7674692312553558081592) (lf 1319055)) (node (lf 35738222010417) (lf 9298023799943902789678) (lf 35738222010417) (lf 35738222010417)) (node (lf 778319) (lf 129755190755376) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 8117450179329202356244) (lf 2105583) (lf 2105583))) (node (node (lf 57727649128485) (lf 1135026965952036954) (lf 8560199085085080240196) (lf 57727649128485)) (node (lf 5436432453) (lf 9298023806540972556346) (lf 5436432453) (lf 5436432453)) (node (lf 16577781927) (lf 1099000917779185732) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 1098979471933243428) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 1062960569982205988) (lf 1204363)) (node (lf 102816082649227) (lf 1008892084880637976) (lf 8707854103567829532742) (lf 102816082649227)) (node (lf 12249124504285802479684) (lf 8043735292514105196622) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7315742795) (lf 1044946177043005514) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222791) (lf 3277173) (lf 7231970447087142141994) (lf 11745222791)) (node (lf 64325255864341) (lf 981902372551442456) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433429) (lf 945860934504169484) (lf 7852433429) (lf 7852433429)) (node (lf 8255348851) (lf 882782497342357516) (lf 8255348851) (lf 8255348851))) (node (node (lf 14698111123) (lf 89620667629596) (lf 7453313365971596410930) (lf 14698111123)) (node (lf 103916399583387) (lf 6715398561528040243240) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 134148203995172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 6936723450620822208532) (lf 16846315707) (lf 16846315707))) (node (node (lf 12953329821) (lf 1008913531397734458) (lf 9002920936257845018680) (lf 12953329821)) (node (lf 1663171) (lf 963872580610506804) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 860290895269298232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 8707854076080038838292) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 936839987327270950) (lf 13221666949)) (node (lf 61026049810471) (lf 927837185984806936) (lf 8707809073069113884752) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 963886876543598676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 1062963868517261392) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 3473789) (lf 882803388063301680) (lf 12013723795)) (node (lf 101717107859607) (lf 8855193845887406506012) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 105013292957716) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867123) (lf 7674674273965792755724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85837127663781805736230924) (lf 878307492130979886) (lf 8560172053591711318066) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 8265006128515753967656) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402717) (lf 860290894329774122) (lf 8389402717) (lf 8389402717)) (node (lf 139105067049149) (lf 6789203541226405904404) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10773348927598900822020) (lf 107215269593152) (lf 7748515319844572790844) (lf 10773348927598900822020)) (node (lf 963883583311200390) (lf 1080980466318344244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 936853738470637628) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 97859890708516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885787659) (lf 3359067) (lf 7305757421183091310630) (lf 2885787659)) (node (lf 1369155862660497448) (lf 138546787024920) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 131956429430990) (lf 8855446081551400173658) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943791) (lf 1099005865245966440) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371656237060) (lf 107214866432024) (lf 936852081955274800) (lf 83418980840616371656237060)) (node (lf 31339772715033) (lf 7084369465202851627036) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510272597) (lf 945837291984273428) (lf 6510272597) (lf 6510272597)) (node (lf 134706416615636) (lf 7453376395475658784780) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 270363) (lf 102265520603188) (lf 8707800049377184710706) (lf 270363)) (node (lf 16980091037) (lf 1080956277599633448) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218653) (lf 108858027065392) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 8707691946493453205524) (lf 1056891) (lf 1056891))) (node (node (lf 8486322024707362447522) (lf 981902379597906006) (lf 9002947960054632546364) (lf 8486322024707362447522)) (node (lf 7181295691) (lf 8265006136212335362102) (lf 7181295691) (lf 7181295691)) (node (lf 1099008067021611204) (lf 945863680263340100) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490079) (lf 945853783786012708) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1206980094170578948) (lf 3309923) (lf 8707800042780114944038) (lf 1206980094170578948)) (node (lf 8929061901273685835922) (lf 981890277923356696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206032956583854226) (lf 76972189581324) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279994892218925104) (lf 76969035464716) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429642887) (lf 138551552344088) (lf 1044946171204288560) (lf 14429642887)) (node (lf 105565532897448) (lf 8265096193911231774748) (lf 105565532897448) (lf 105565532897448)) (node (lf 991329) (lf 107764957872164) (lf 991329) (lf 991329)) (node (lf 8121131113) (lf 8707908114877520871436) (lf 8121131113) (lf 8121131113))) (node (node (lf 1269903) (lf 864791194952532022) (lf 7305793459875714990136) (lf 1269903)) (node (lf 96718788228421268288176160) (lf 8265105211006091182126) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1827023) (lf 134148203995184) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 7674737328758622568468) (lf 2056431) (lf 2056431))) (node (node (lf 128105521160359) (lf 123158389522528) (lf 8560226106682844512324) (lf 128105521160359)) (node (lf 6241738821) (lf 8855446063959214129210) (lf 6241738821) (lf 6241738821)) (node (lf 7584161893) (lf 1004417079401119814) (lf 7584161893) (lf 7584161893)) (node (lf 3359023) (lf 990895278289027108) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 909834881834975268) (lf 155655)) (node (lf 32438747488267) (lf 1135039058432458864) (lf 8707854102468317904964) (lf 32438747488267)) (node (lf 7315480589) (lf 8855365002464456196160) (lf 7315480589) (lf 7315480589)) (node (lf 8121032745) (lf 1044943978019749958) (lf 8121032745) (lf 8121032745))) (node (node (lf 1286285) (lf 3309933) (lf 9003056034351061729318) (lf 1286285)) (node (lf 33538661834789) (lf 963883575726948376) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852433491) (lf 860285394758287372) (lf 7852433491) (lf 7852433491)) (node (lf 132507057856721) (lf 909804095509135372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 819744752848519196) (lf 1044949469739221040) (lf 1269787)) (node (lf 1531963) (lf 963856090218020892) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 111057050353700) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 81367081975828) (lf 2056315) (lf 2056315))) (node (node (lf 1826967) (lf 1008913531129298998) (lf 8560172056890246201400) (lf 1826967)) (node (lf 1153027620231151800) (lf 1080959576134516782) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 1004410480989077554) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023615) (lf 9002920916466635718676) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1098992666072973348) (lf 1409392645)) (node (lf 15906349197) (lf 92362466721816) (lf 8117504252211544850506) (lf 15906349197)) (node (lf 114912858300615) (lf 9298122896727891165262) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726091) (lf 1062972121162809418) (lf 15906726091) (lf 15906726091))) (node (node (lf 1712269) (lf 3408249) (lf 7453367404769078444074) (lf 1712269)) (node (lf 93091568025198314593337380) (lf 1008926169741606936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785989) (lf 1044940126306500620) (lf 121510330785989) (lf 121510330785989)) (node (lf 7718199347) (lf 1044912086343614476) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 819747502097350696) (lf 8707691962986127622194) (lf 1286173)) (node (lf 7010609527555859234970) (lf 954855485616848936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 7674611227969055965204) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 303139) (lf 927847087293972544) (lf 8117513249515194957880) (lf 303139)) (node (lf 125358554259650) (lf 954868679756480564) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876131) (lf 1004411580903374904) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 91262686642212) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1368199) (lf 3260747) (lf 7674647266661679644710) (lf 1368199)) (node (lf 131403384971407) (lf 95665565057048) (lf 8707908152260916215888) (lf 131403384971407)) (node (lf 6510223439) (lf 1080980466855444564) (lf 6510223439) (lf 6510223439)) (node (lf 16980484325) (lf 1044957723190165586) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 882806686598234160) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 8855220867485170778140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 9002839847275296391180) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914654638229) (lf 963877534318641198) (lf 8560181060790966075442) (lf 103914654638229)) (node (lf 11658900736126696767540) (lf 8265069178910537269288) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725718556701) (lf 990896932791222314) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 7674647256766074994708) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88859811120685952419553314) (lf 1080977171206242382) (lf 7453376421863937851452) (lf 88859811120685952419553314)) (node (lf 581701) (lf 117655797940276) (lf 581701) (lf 581701)) (node (lf 7852630117) (lf 1062954528037240892) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 114354578391076) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3539291) (lf 9002857875967457067046) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 1080963973643681816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 120410953392339) (lf 1080987063925211232) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 666609713886167052) (lf 1974385) (lf 1974385))) (node (node (lf 116558702747794) (lf 117658683621400) (lf 891820483057057840) (lf 116558702747794)) (node (lf 66524816023605) (lf 8264979100320919928860) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967255) (lf 1044916484390510612) (lf 8120967255) (lf 8120967255)) (node (lf 8121147447) (lf 8117477196528920117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 221199) (lf 117660831105076) (lf 9003001997752602951730) (lf 221199)) (node (lf 516151) (lf 1008901980485484590) (lf 516151) (lf 516151)) (node (lf 1135030266232520860) (lf 114355585286192) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007727) (lf 8117414150532183326740) (lf 1007727) (lf 1007727))) (node (node (lf 26940786663461) (lf 117658683899990) (lf 9003074060844199149628) (lf 26940786663461)) (node (lf 120410416439435) (lf 8265105215404137693238) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040927463) (lf 1044942872669577284) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 882806686598234148) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1098986069003108388) (lf 1138821)) (node (lf 10994736881380117200906) (lf 783712100156669976) (lf 9003074065242245660740) (lf 10994736881380117200906)) (node (lf 7315628113) (lf 8265105220901695832128) (lf 7315628113) (lf 7315628113)) (node (lf 131957033582820) (lf 1062972120894373958) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5301723143) (lf 3457393) (lf 6936777505910978658346) (lf 5301723143)) (node (lf 64324987412517) (lf 113257751363608) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 882782499154460684) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 1098955282677268492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3959644179) (lf 864780749122306076) (lf 1062970465587003440) (lf 3959644179)) (node (lf 94902964506261946789871642) (lf 8855446047466539712540) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357895706) (lf 120959097602084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266875) (lf 882786895388770324) (lf 8255266875) (lf 8255266875))) (node (node (lf 2214830105) (lf 1135007172595253302) (lf 8560181064089500958776) (lf 2214830105)) (node (lf 1597507) (lf 981884780365135924) (lf 1597507) (lf 1597507)) (node (lf 1153045214564843680) (lf 936846585403932722) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445859000902036996286) (lf 8707800032884510294036) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 1062977062656868388) (lf 4630683653)) (node (lf 129754989936780) (lf 954855485616750616) (lf 8560235117180634153034) (lf 129754989936780)) (node (lf 131405666967695) (lf 9298140911126400680014) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250187) (lf 945870277333106768) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3539321) (lf 8560226092389193351210) (lf 3422724115)) (node (lf 30239992635415) (lf 123153356161048) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 1062926485121916940) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 6936777489418304241676) (lf 16443662515) (lf 16443662515))) (node (node (lf 51129237020685) (lf 1008898686447255592) (lf 8117414167024857743410) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 7084369471799921393704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 1004418176765280294) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 846758097833033748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1368227) (lf 981890282822516800) (lf 9003002001051137835064) (lf 1368227)) (node (lf 1026937276495052932) (lf 1135012667535654964) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 1044936275599810616) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 909818389160312868) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 6936804525309719674918) (lf 11208417415)) (node (lf 1071961176664227982) (lf 113254932578328) (lf 9003074072938827055186) (lf 1071961176664227982)) (node (lf 925777) (lf 8855419057754612645974) (lf 925777) (lf 925777)) (node (lf 7584210991) (lf 1044956066809110620) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004497941) (lf 89620666875928) (lf 990893079265738800) (lf 29139004497941)) (node (lf 35737953558581) (lf 837755296490618908) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 1004411578487455764) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676543674628493180980) (lf 9002857861673805905932) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121508719730829) (lf 1008913530592428078) (lf 8117477217419641045042) (lf 121508719730829)) (node (lf 139101174472891) (lf 8265096200508301541416) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218715) (lf 1098983323848310826) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 6936804515414115024916) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 96218610196615) (lf 963886881576763476) (lf 7748542341442337062972) (lf 96218610196615)) (node (lf 860231) (lf 1080987063388209204) (lf 860231) (lf 860231)) (node (lf 6778560549) (lf 1004411581708681284) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 134148203610148) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 7674737338654227218470) (lf 13624270987)) (node (lf 133603213631667) (lf 963872580610506776) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410819158163) (lf 105015977697340) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129722695729) (lf 7453151215494289850380) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 123158389325848) (lf 1044942872669356080) (lf 1237015)) (node (lf 35737953443865) (lf 7822284264148849655836) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120885273) (lf 1098983322371915796) (lf 8120885273) (lf 8120885273)) (node (lf 16577880279) (lf 8117504218126684389388) (lf 16577880279) (lf 16577880279))) (node (node (lf 86441664369572614215221262) (lf 8053489699) (lf 7231970454783723536440) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 7600923345159537033262) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 127556167467056) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 7453367392674450538516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 57727649128487) (lf 1008926176385433690) (lf 9002902928456405270596) (lf 57727649128487)) (node (lf 1053955576127045770) (lf 8265006138411358617658) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911047) (lf 1062972120760156228) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 990893079265738788) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1098987168514752548) (lf 1138823)) (node (lf 12550758539) (lf 954848888546885656) (lf 8560226107782356140102) (lf 12550758539)) (node (lf 6241689613) (lf 1008911877701107776) (lf 6241689613) (lf 6241689613)) (node (lf 131957033582760) (lf 936859779543466058) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1433743) (lf 3178869) (lf 9002812842170206535722) (lf 1433743)) (node (lf 64325524332597) (lf 1080980466318344216) (lf 64325524332597) (lf 64325524332597)) (node (lf 6241820693) (lf 909832137485139980) (lf 6241820693) (lf 6241820693)) (node (lf 1153054011597586640) (lf 8560054939110678544396) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12550643867) (lf 1008895937198424092) (lf 6936804531906789441586) (lf 12550643867)) (node (lf 103916399648939) (lf 9298239962830412316700) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 129755190755364) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599003) (lf 1044916484390027284) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509830169) (lf 954870335869190202) (lf 8117477220718175928376) (lf 6509830169)) (node (lf 680003) (lf 1135007169977434164) (lf 680003) (lf 680003)) (node (lf 876647) (lf 1044940128856637490) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 8707809040083765051412) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1613957) (lf 3506497) (lf 8707628905994274553894) (lf 1613957)) (node (lf 26941189349415) (lf 92367030124568) (lf 9003056054142271029322) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 1135020364117508174) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533805) (lf 1044949469739343952) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3391869) (lf 8707908131370195288106) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 138546787581976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206549) (lf 81370236092436) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315699) (lf 9002812825677532119052) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280084) (lf 819750800632234030) (lf 7674728338052042227762) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 7084387486198430908456) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605853) (lf 1099000915765919782) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 990873288056373268) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773348927599102173218) (lf 1080969474624847936) (lf 7305793462074738245692) (lf 10773348927599102173218)) (node (lf 127008023109831) (lf 113257751363636) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 882808887433527356) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 801734195516096548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384581) (lf 3293523) (lf 8560118003799113007142) (lf 1384581)) (node (lf 62126769446959) (lf 123151745187864) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206735) (lf 9298167937122211463254) (lf 15101206735) (lf 15101206735)) (node (lf 16175194319) (lf 1062977068226936936) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 13086654488) (lf 882808885621522480) (lf 83418980732527781374738436)) (node (lf 35737953558569) (lf 1080949679992504348) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 936853735786283028) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041812513980628) (lf 8560172032700990390284) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615939724) (lf 1135002774548742190) (lf 7748569357542543196210) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 8855419032465845207080) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766813) (lf 107764957872176) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 7674674278363839266836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100617059360903) (lf 1080980469741125716) (lf 8117504244514963456060) (lf 100617059360903)) (node (lf 860241) (lf 1135039055815114804) (lf 860241) (lf 860241)) (node (lf 16443613413) (lf 936856481008582724) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 891810587452260388) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7748569350945473429542) (lf 7453250302387237781643)) (node (lf 1089973376620322978) (lf 1135009369000722456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056162730178) (lf 860268902083624972) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225344864161882050265136) (lf 8707529812508821061644) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12282159251) (lf 8053612568) (lf 1044943972181000240) (lf 12282159251)) (node (lf 94300641436780481776877608) (lf 9298023790048298139676) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 991317) (lf 12818186276) (lf 991317) (lf 991317)) (node (lf 16577650871) (lf 8560235083095773691916) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564833) (lf 138549404860468) (lf 8560136028093227171896) (lf 1564833)) (node (lf 96716463925156082222497824) (lf 8855364992568851546158) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843423) (lf 129749620613168) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 8560172037099036901396) (lf 2105567) (lf 2105567))) (node (node (lf 57728185999397) (lf 1080987066810892384) (lf 8707773037675025088580) (lf 57728185999397)) (node (lf 6241787979) (lf 954865383637680186) (lf 6241787979) (lf 6241787979)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 882808885621522468) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335435) (lf 3277113) (lf 945870276460675108) (lf 1335435)) (node (lf 8633913991695749628042) (lf 1080949679992307736) (lf 9003002008747719229510) (lf 8633913991695749628042)) (node (lf 1695823) (lf 8855392031758801862734) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 1044946171204460618) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 3309941) (lf 7305757423382114566186) (lf 13892968591)) (node (lf 33538661720085) (lf 1008923970718318616) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672045637) (lf 945832893937762316) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679251) (lf 891789696731316236) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627467) (lf 107212853674012) (lf 7674674294856513683506) (lf 12550627467)) (node (lf 138001394393259) (lf 8264925063722461151272) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 1004400584578973734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 7674593213570546450452) (lf 16846250203) (lf 16846250203))) (node (node (lf 15100813469) (lf 1080966176089964602) (lf 8117504242315940200504) (lf 15100813469)) (node (lf 1728707) (lf 1008908577555300404) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1004406083345154104) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 9003001981259928535060) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3260743) (lf 990883183661023270) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 954858784151683096) (lf 9002956978249003581520) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 9298122900026426048596) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 1098992666073096272) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161207443) (lf 3506557) (lf 936846584397054000) (lf 14161207443)) (node (lf 135802102669479) (lf 756690507358601244) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 860285395295158292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867093) (lf 7748461250260765179916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86322065875085) (lf 927837191689322542) (lf 8707746006181656166450) (lf 86322065875085)) (node (lf 35738221977629) (lf 8855301938875533361192) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321693) (lf 882810541734133802) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 6936777493816350752788) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 1135012670153392192) (lf 8117450201319434911804) (lf 1368103)) (node (lf 1035941177349128326) (lf 116556286296116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726437) (lf 936852082962071612) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 101158828245028) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033271307) (lf 3391835) (lf 7453331373773036159014) (lf 5033271307)) (node (lf 1369155863667154984) (lf 864791188308672536) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 63228026216531) (lf 1008926171352268890) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 1099005860212703327) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108525670547) (lf 105564055535640) (lf 990895278289027120) (lf 117108525670547)) (node (lf 66524279136297) (lf 8855256896282189807644) (lf 66524279136297) (lf 66524279136297)) (node (lf 712789) (lf 1004418175557320724) (lf 712789) (lf 712789)) (node (lf 1135041812513980628) (lf 8560181039900245147660) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 270359) (lf 107214866432052) (lf 9002947954557074407474) (lf 270359)) (node (lf 1135012671898730652) (lf 819750793317351470) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053717661) (lf 122608834625584) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056887) (lf 9002839851673342902292) (lf 1056887) (lf 1056887))) (node (node (lf 8486285992611741450374) (lf 1008923975214694486) (lf 8560280145480326545468) (lf 8486285992611741450374)) (node (lf 7181393995) (lf 8855301946572114755638) (lf 7181393995) (lf 7181393995)) (node (lf 1892455) (lf 1004418178778546244) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 990889780730806308) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10537246859) (lf 3342691) (lf 9002947947960004640806) (lf 10537246859)) (node (lf 33538930286643) (lf 1008911876090232856) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 747674510333100044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 801717702841630732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429905047) (lf 756694358065217564) (lf 1062960569982206000) (lf 14429905047)) (node (lf 12886417590) (lf 8855392004271011168284) (lf 12886417590) (lf 12886417590)) (node (lf 794649) (lf 107758515421220) (lf 794649) (lf 794649)) (node (lf 66528306077753) (lf 9003056020057410568204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1564827) (lf 878307492667850806) (lf 7453367412465659838520) (lf 1564827)) (node (lf 96718788228421268019740704) (lf 963865985822670894) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1843297) (lf 860288695843356722) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 9002902902068126203924) (lf 2056415) (lf 2056415))) (node (node (lf 15637749927) (lf 1135030262339436640) (lf 8707800059272789360708) (lf 15637749927)) (node (lf 7315480645) (lf 1008908579166224442) (lf 7315480645) (lf 7315480645)) (node (lf 8121032805) (lf 945864779774967878) (lf 8121032805) (lf 8121032805)) (node (lf 3522863) (lf 1044938474622779428) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155659) (lf 3195187) (lf 936856480001851428) (lf 155659)) (node (lf 58827831894059) (lf 1135039060579942512) (lf 9003002007648207601732) (lf 58827831894059)) (node (lf 6241787973) (lf 927847084408291392) (lf 6241787973) (lf 6241787973)) (node (lf 108807751488355205487820840) (lf 1044943972181205062) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171471) (lf 3285391) (lf 846770192460939306) (lf 1171471)) (node (lf 33538661834773) (lf 981897974504865816) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704933397) (lf 860288693293219852) (lf 5704933397) (lf 5704933397)) (node (lf 141303419347153) (lf 936825693676011532) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1946378259) (lf 878301993364799516) (lf 1062963868517138480) (lf 1946378259)) (node (lf 33539064487979) (lf 8265123215508996046876) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 114355585286180) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 801722100888141844) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564815) (lf 1080963977066709046) (lf 8707746009480191049784) (lf 1564815)) (node (lf 9445602264933595545760) (lf 837769590141796404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1013431976714698912) (lf 1004411580500721714) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1958111) (lf 7748569341049868779540) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 1098993765584617508) (lf 2483134469)) (node (lf 12617859212) (lf 819747494782369816) (lf 8560226109981379395658) (lf 12617859212)) (node (lf 131405666967755) (lf 8265123242996786741326) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726059) (lf 1098989372571549770) (lf 15906726059) (lf 15906726059))) (node (node (lf 1712289) (lf 3424633) (lf 7674755355251759988778) (lf 1712289)) (node (lf 93091568025198314593337364) (lf 119854821228568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206611) (lf 1044912086343999500) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577896691) (lf 1062926485121531916) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537051025429) (lf 837761900606865448) (lf 9002839868166017318962) (lf 33537051025429)) (node (lf 9224227824150620029098) (lf 963862685005807656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817045) (lf 1004411579695415334) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 8560054943508725055508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 319523) (lf 927848738507571264) (lf 8560235107285029503032) (lf 319523)) (node (lf 116561454579844) (lf 1008911876090232884) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925351) (lf 936853738202202168) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 828753594659684388) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1630343) (lf 3457357) (lf 8560090982201348735014) (lf 1630343)) (node (lf 855780147877691534) (lf 100059182432280) (lf 9003056057440805912656) (lf 855780147877691534)) (node (lf 7583965263) (lf 9298239993616737894484) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399416036) (lf 1062964968028889170) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1220629) (lf 3441023) (lf 891813885987192880) (lf 1220629)) (node (lf 9076653869361651826838) (lf 783712105122873372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151175) (lf 882786897200971796) (lf 5839151175) (lf 5839151175)) (node (lf 112434676557187077582389300) (lf 7305757406889440149516) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 103914386137229) (lf 981880387217866798) (lf 9002902918560800620594) (lf 103914386137229)) (node (lf 11658900734477227950108) (lf 8855364989270316662824) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8389369885) (lf 990885382885965866) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 7748434233061047418900) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88859811084653856798556166) (lf 113262784872526) (lf 8560181066288524214332) (lf 88859811084653856798556166)) (node (lf 7047012421) (lf 1008926169741606964) (lf 7047012421) (lf 7047012421)) (node (lf 7315693605) (lf 1098983325056270396) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 120952453464100) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476770955) (lf 3293533) (lf 7674728331454972461094) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 100063611633688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605092925651) (lf 9298240000213807661152) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 6789068428839538032652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558232961156) (lf 117660831105048) (lf 909834881834975280) (lf 116558232961156)) (node (lf 31339638497305) (lf 8855274910680699322396) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510272537) (lf 1062954525352886292) (lf 6510272537) (lf 6510272537)) (node (lf 7986896951) (lf 8560199054298754662412) (lf 7986896951) (lf 7986896951))) (node (node (lf 778267) (lf 119857706909748) (lf 8707908135768241799218) (lf 778267)) (node (lf 516143) (lf 95665565106222) (lf 516143) (lf 516143)) (node (lf 1135028616763703452) (lf 115461539381296) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007711) (lf 8560136008302017871892) (lf 1007711) (lf 1007711))) (node (node (lf 31338833174565) (lf 117660831383638) (lf 7674737355146901635140) (lf 31338833174565)) (node (lf 129206509461643) (lf 8855446061760190873654) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577798375) (lf 1044957722250641476) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 891813885987192868) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 936857579513495588) (lf 1204357)) (node (lf 12550791339) (lf 85765396856856) (lf 7674755370644922777670) (lf 12550791339)) (node (lf 6241787917) (lf 963875881427320896) (lf 6241787917) (lf 6241787917)) (node (lf 1080992019110461608) (lf 1098987168514957382) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5301985295) (lf 3482023) (lf 7231925411090868355114) (lf 5301985295)) (node (lf 64324987412501) (lf 963886874261880856) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 891817738975625228) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085498367919587536) (lf 6789149493632830849036) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6107389979) (lf 878307490923020316) (lf 1062977062656868400) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 1008892086491807772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 120952655151140) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 891794094777729044) (lf 8255135803) (lf 8255135803))) (node (node (lf 4362346525) (lf 1135014320695902262) (lf 9002902921859335503928) (lf 4362346525)) (node (lf 565315) (lf 1008906378532012084) (lf 565315) (lf 565315)) (node (lf 843877) (lf 945860937054306354) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 9002947938064399990804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 1099005860212703268) (lf 4630814725)) (node (lf 129754989936780) (lf 963862685005709336) (lf 8560280153176907939914) (lf 129754989936780)) (node (lf 131405532717255) (lf 8855446074954330406990) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 990906280049344592) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3187075) (lf 8707800044979138199594) (lf 5570207763)) (node (lf 65424633258023) (lf 1135030259721961496) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 1098983321835044876) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880275) (lf 7674647252368028483596) (lf 16577880275) (lf 16577880275))) (node (node (lf 51131384569877) (lf 1080956280485314600) (lf 9002857882564526833714) (lf 51131384569877)) (node (lf 1548349) (lf 7600878305864728363048) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 990883183862710310) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 882786895388868628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1400995) (lf 981891934036115520) (lf 8707908139066776682552) (lf 1400995)) (node (lf 5839118407) (lf 954876376337989684) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 1044957721445335096) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 936839987327189028) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 7231952430489609371686) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 116553870114840) (lf 8707908158857985982556) (lf 8781505959233624260750)) (node (lf 7584096337) (lf 981902374564741206) (lf 7584096337) (lf 7584096337)) (node (lf 7449731119) (lf 1044957723861254236) (lf 7449731119) (lf 7449731119))) (node (node (lf 46731190542357) (lf 107212852920344) (lf 1044936275599491120) (lf 46731190542357)) (node (lf 31339772813353) (lf 864776894657495068) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 909832138022010900) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187076642734132) (lf 7453367388276404027404) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6936696433977169445004) (lf 1080959579020197934) (lf 8560199075189475590194) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 8265105207707556298792) (lf 12685107357) (lf 12685107357)) (node (lf 123709890977949) (lf 105015306240048) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 7231952420594004721684) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005338443943) (lf 981901280086278228) (lf 8117477222917199183932) (lf 127005338443943)) (node (lf 663621) (lf 123153356161076) (lf 663621) (lf 663621)) (node (lf 15906709733) (lf 909834889686761540) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 828760191729549348) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11476885643) (lf 3473761) (lf 8117477210822571278374) (lf 11476885643)) (node (lf 133602945163411) (lf 1008908577555300376) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361377491) (lf 107764958093380) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722499121) (lf 7674512144379207122956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691192343) (lf 131952334995480) (lf 1062957271447273520) (lf 3691192343)) (node (lf 66524816023593) (lf 8265006121918684200988) (lf 66524816023593) (lf 66524816023593)) (node (lf 794709) (lf 1099000914557960212) (lf 794709) (lf 794709)) (node (lf 16577880247) (lf 8560226075896518934540) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319067) (lf 10939727924) (lf 7305757431078695960632) (lf 1319067)) (node (lf 1564847) (lf 8265006131814288850990) (lf 1564847) (lf 1564847)) (node (lf 778331) (lf 127550328922160) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 7674728321559367811092) (lf 2105595) (lf 2105595))) (node (node (lf 57728185999399) (lf 1080983768276009050) (lf 7674755369545411149892) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 8855301948771138011194) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911015) (lf 1098986074036666436) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 1044936275599491108) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 936859778536783908) (lf 1204359)) (node (lf 15772115115) (lf 963856087935844376) (lf 8707800060372300988486) (lf 15772115115)) (node (lf 7315431437) (lf 9298167925027583557696) (lf 7315431437) (lf 7315431437)) (node (lf 131957033566376) (lf 945866978798223434) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1695887) (lf 3195253) (lf 6936804527508742930474) (lf 1695887)) (node (lf 31339638464533) (lf 116556286296088) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433477) (lf 909804096918732812) (lf 7852433477) (lf 7852433477)) (node (lf 1990771) (lf 828739301008605196) (lf 1990771) (lf 1990771))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 7231952437086679138354) (lf 14698127515)) (node (lf 103916399648923) (lf 1134992876326813724) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 129749620613156) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980598971) (lf 1062930883167944724) (lf 16980598971) (lf 16980598971))) (node (node (lf 6510092321) (lf 963877535123947578) (lf 8560199078488010473528) (lf 6510092321)) (node (lf 1614019) (lf 864793387331960884) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1062954527366152242) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 9002956945263654748180) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 828753594659766310) (lf 10000375941)) (node (lf 61026184060971) (lf 95661001654296) (lf 9003074068540780544074) (lf 61026184060971)) (node (lf 8781650092566125297806) (lf 8265105231896812109908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501029) (lf 1044957723055947856) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 3416479) (lf 828760191729549360) (lf 12013707411)) (node (lf 101717107957927) (lf 6420223628153316507676) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 747678908379611156) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 7231952416195958210572) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280076) (lf 837765199141748782) (lf 7748515314347014651954) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 7600923341861002149928) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321749) (lf 860285396771553322) (lf 6510321749) (lf 6510321749)) (node (lf 139105067180253) (lf 1044916484390125588) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10773348921001831055364) (lf 1080971125838446656) (lf 7453367414664683094076) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 963886874261880884) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 1004411581171810364) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 846770192460890148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11275387012) (lf 3342675) (lf 8707691956389057855526) (lf 11275387012)) (node (lf 62126769446953) (lf 131948911951896) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174948559) (lf 1080981566367072342) (lf 16174948559) (lf 16174948559)) (node (lf 16175194287) (lf 1062977062656868447) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840614172431630340) (lf 100066497314840) (lf 891816085010481200) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 85769960456220) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 936830092729516052) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 138554908754148) (lf 8707745985290935238668) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 8117414155484147122316) (lf 1135014320159031342) (lf 8117504239017405317170) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 8855446054063609479208) (lf 16980123837) (lf 16980123837)) (node (lf 139103322218709) (lf 107758515421232) (lf 139103322218709) (lf 139103322218709)) (node (lf 9335178535360133824700) (lf 7748461254658811691028) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875364007) (lf 116561319755860) (lf 8560226102284798001212) (lf 127005875364007)) (node (lf 1663051) (lf 138546787582004) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 1004417079266902084) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 909824986230177828) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155085) (lf 3162467) (lf 8117504232420335550502) (lf 1155085)) (node (lf 1089971177395601554) (lf 954868679756480536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8043744303020015894674) (lf 666609717040283660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991998988336) (lf 9002677717688710758412) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14429642899) (lf 13087211544) (lf 936859778536783920) (lf 14429642899)) (node (lf 106115288719529) (lf 8855364982673246896156) (lf 106115288719529) (lf 106115288719529)) (node (lf 696345) (lf 105015708942372) (lf 696345) (lf 696345)) (node (lf 1112522164304265398) (lf 8560280119092047478796) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1826977) (lf 138551552344116) (lf 8707709980683172020280) (lf 1826977)) (node (lf 96718788228421268288241712) (lf 954858786567913518) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1827035) (lf 129757338239024) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 8707745989688981749780) (lf 2105535) (lf 2105535))) (node (node (lf 57728186064937) (lf 1080987068958376032) (lf 9002920942854914785348) (lf 57728186064937)) (node (lf 7315529803) (lf 8265105217603160948794) (lf 7315529803) (lf 7315529803)) (node (lf 1908841) (lf 936857586962661446) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 909830483788398628) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 990906273405468708) (lf 1335443)) (node (lf 12684976269) (lf 85769960259608) (lf 8707908146763358076998) (lf 12684976269)) (node (lf 44535523139655) (lf 8043744299713359953998) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 1044957722653294666) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171597) (lf 3342709) (lf 7748479281151949111338) (lf 1171597)) (node (lf 64325524299813) (lf 1080981565829988376) (lf 64325524299813) (lf 64325524299813)) (node (lf 51132995510293) (lf 990896930777956364) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679219) (lf 909804095509233676) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698111115) (lf 1134996726765027356) (lf 7748461271151486107698) (lf 14698111115)) (node (lf 138001394393243) (lf 783718702192640040) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 860288695038050342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 8560036929110215540756) (lf 16846119099) (lf 16846119099))) (node (node (lf 1581217) (lf 107214866939962) (lf 8560226100085774745656) (lf 1581217)) (node (lf 1613893) (lf 1080966172666970164) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 882810542673657912) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 8707908119275567382548) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 1044926379994775590) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 963865983540641816) (lf 8560280156475442823248) (lf 91277957943850287122137102)) (node (lf 663631) (lf 8265123246295321624660) (lf 663631) (lf 663631)) (node (lf 16980484331) (lf 990907373118521426) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013756563) (lf 3539325) (lf 1044932977064558640) (lf 12013756563)) (node (lf 100617327796375) (lf 783712100559470620) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 860288693830090772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867061) (lf 8117396131735627300876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 103914386186389) (lf 927848737299611694) (lf 9002893911361545863218) (lf 103914386186389)) (node (lf 68723839311925) (lf 864783495485456424) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 882798991828877354) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 7231925398996240449556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 30239724216359) (lf 1135014321366990912) (lf 8560172059089269456956) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1135023662652096564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 945860937725395004) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 103358119936036) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2885902347) (lf 3440987) (lf 7674692302657953431590) (lf 2885902347)) (node (lf 1466419) (lf 954863182198259736) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 9298167939321234718810) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 1099005867393450088) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 107215269134360) (lf 1044938474622779440) (lf 117108525670533)) (node (lf 66524279136281) (lf 819740902141902876) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120885333) (lf 990896931314827284) (lf 8120885333) (lf 8120885333)) (node (lf 138554908639444) (lf 8707754992490189996044) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 270351) (lf 105564055535668) (lf 8560235103986494619698) (lf 270351)) (node (lf 1564735) (lf 837765192095268910) (lf 1564735) (lf 1564735)) (node (lf 1135030266232520916) (lf 111057050353712) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056879) (lf 7231970434992514236436) (lf 1056879) (lf 1056879))) (node (node (lf 8486322021408760414342) (lf 1008923977362178134) (lf 9003002003250161090620) (lf 8486322021408760414342)) (node (lf 58829979639883) (lf 864791192066850870) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 990899682979577924) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 1044932977064558628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155211) (lf 3211625) (lf 8560235097389424853030) (lf 1155211)) (node (lf 31339638579237) (lf 1080969471201902616) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1004393985764278284) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 828739301008506892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 963870385950048390) (lf 783715955829489692) (lf 1098989367538040880) (lf 963870385950048390)) (node (lf 12416630952) (lf 954848890963263516) (lf 12416630952) (lf 12416630952)) (node (lf 8120967193) (lf 108858027065380) (lf 8120967193) (lf 8120967193)) (node (lf 8121131065) (lf 9003074034455920082956) (lf 8121131065) (lf 8121131065))) (node (node (lf 1826971) (lf 954870335600754742) (lf 7674728341350577111096) (lf 1826971)) (node (lf 106115557171361) (lf 8855446057362144362542) (lf 106115557171361) (lf 106115557171361)) (node (lf 106390194929471084095471648) (lf 860290894866645042) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056383) (lf 7748542319452104507412) (lf 2056383) (lf 2056383))) (node (node (lf 15637881001) (lf 1135030264486920288) (lf 9002947964452679057476) (lf 15637881001)) (node (lf 5033730061) (lf 1080966173204283450) (lf 5033730061) (lf 5033730061)) (node (lf 8121098345) (lf 1004418178912763974) (lf 8121098345) (lf 8121098345)) (node (lf 3178801) (lf 1062952873400696868) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p32581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11f223bc39d08ed07660d681d8877f0e641df44d98af2136226bc57909ad13562bc84d485830db416042c586da0b1213dc1b104f509d60d8827484f306c413c421d835e08721dec39907790ee61cc83b887770e641dd43ed87360fb21f7c39b07dd11ee1ce847a89a315e426844d38af2134a1c2c36907090e1e1b4838687070da41c145898aea1622291c5770a45147e2bb851e8a3b15dc28e45218aee1482933c39b24cd161e2ba85868b0b15d42c2458b8aea162a1e0c399078111d61ce8474a5d3066c97452a18af24a820acc1b102b14a9e1b692a6a69f00e49435293835a4a4a1d5c03b07554d361a48ba0a697174436b47cd91521f32125c1d903be17bc1255349817203a29a3c5a90dad205e4548816a68b01240c553438cae1a329a0c19b07114cfe2eb83aca67b047c07543c180a217d41e0533b8136026401150dd8aae162279acf3521ba04ac7515339890a126c24b8f70a66f1c542aa8752a66b0dbc04a9296a667063c199810902694cc608f932f8122062a996c5cf0c254cae0c88875026a1f5641c87d4a6531c5c1934a5d89f213c426f8a9c944f194c32885b8914f22a445342dd85ba297451482d9144d297617882df16590b7617982dd05de2972901c5eb0c1d3bae1fe84171dd50b6e7bc848724050b5616d82d4a64f0e741cb84bea64b2a041998a7297bf0e6c31885b886530dac1944b338c3a016c2cd820b10fa1fe641587f885b70b6c17682d716650b6e59f82db17bd0b565338a3505aa2a02991c0b908f5086e13d8023043604741955321808a077a23ac5770af211d298fc5f30bde1e3298ec20f064d099e0d58266a6372bfc5fa8333181111e61ce80b908f14c6638b8328a62f1ea41c35315873a11e20edc1ad0bd6076a195c36b06554c4e1b5871706554c4608a8154a61f1e4435f872ea61b066404280a8849b0dbc126530b86d2066c1c1530984924c1e32f865b0b714c160d4805b04190e2e3d7838a9df34c149838ed307fa3be2983d305260e0fec76b530788024c167748ee508263b3a981c40f08160fe48f85301a4e64c049818b8905e22e4a981c2d705be2eaa980d27314b2291c16c8a4aa5ff1e4c39752fd88060ffc90252fb8352018410652f98db21aac25d52f7815e00ac151848f25461f0e3e180d68f8b21a43e248538b9606944298851110e22bc3f2889503720bcc36552f58baa1d2436b47c790561f1a979c5a70b521c8293cc5f524f14bc60698134886f15d422a8097086d4bbe3d781a307114bb645a88b711154bae04a80a8a5d30d64973c7a907114b963cb8378a5c7067c1c452e18fe21f7a96fc3990af615e41e0458d8f5e163296ec0610415201645788048b1b15d40d1858ca5b7030c23e42b386ca0aca96cc02324fe09bc16252d780d20faa96ac5792502008c088818a8ff7230c3fd52d390da4b4645b87d08e271c4c38885b883bb06b40ee52cf80d20fb293cc1ad24f14b3688383fd21ed4b1696691fd258a47ba966d2cd07fe0ff477852cda452105c77152cb86d20e2a964c7150aaa1d52963c10b0a194b1620283fd1da14b0e32682530cf149b62bd809d24d94b0603483eea57f20d4438c87310e14af61ab8750a5771c3c0878310a57315d42ac8588a56f15dc1b5871f0f190ea601d83a882b31adc061827682af055c0b78158a56b0a3c25180ad01b14ace2e181b8a563195c34852af816e00dc0a380e0a55b07cc0db44a18e4a128436652ab834a009c0dd52a9834a0a7c0dd48839142220a953c6f501fa0b12952c6830cfa1e32951c5cb054606ea950c6f501fa135294fc0d90f871f9444387c2a53b00e41d4529b8caa1a4294cc17302e209343c082c6a52f195c12640eb8e2a147a072c0eb001e039294ac5750b194a461cd9290a52717ac0fd82bb009a077a34ad28f01c11a3e34787730d294a46318807307d94a3e05a80b303154a362e985d720594a2e1cb85d7075149b6330843690ff0dbc12547598af6198421d47578eae1dbc3ac4847836249b2421c57b086d20fe434883e907722bc42147b58f6a20ea404c88f108d0eae1cb83aa8fe322bc3f847bb8f76214a3dbc7b710fd201e3dd88088fdb1fb44588806a51322c43f643ab8bb20eaa943c3970ba60ea21d5c4b70755091e1b78246a50b0e5c1d452838fda22c43f947eb915e1faa940c0f701f6008a93fc0f901ea008a1c4c369071149f638a81170a3d49ee34885cf0d2549e602881dea4ef207c46188b286f70d841bd5275816e09da36fc05300aa008a36cc6df0b421b62939d27124e60bac1698a5ca4e749c45ef82d1150149c617282cd05c6299a26dc4f309e2136c550526f8ce219bc8d7526d816e1ab413b526b82e205e40aa5269a4d2460c1ff9194a4d3100c20a917ca4cf044c08b83eea4c7498c8cc841722f9498e20283ff230d497e15b82fc836f06940db50e1835a16a413681e084fb09f492f90e09d5b3ab4740828d1d99497e931900104fe44ba13ed25f052a09f41488fe0a3c3478414a82911f9949963bb876f022a0ca2931c28305323f42930cfbf051a42e2870d0e124bf497c144829f1f9d497e7f98285224d47867de829f21a543867f19115051a45e2335d0e10cde19ac86f50e1a1c219c48f0525d809201340c5525b8eea1dbc090851ea4b300e41d65257806e03a27c8c48309223e4292ac19706f1) (ReplayFast.packedGroup 6 0x4dd49ab938d86b62b5a9a6cbd3179e113c3c78bd70f6218d429d934d0afe06441aa8ad6a69b0cbc436889b269a1cc233acb2b17a61d7c3d387af1756095c5eb8635065e4e3430186752727224c41b938b2723064c52c538d889a2f4a961c82b11792f16067813491171e0426b475f97a62cac197888b26ea1d7c56b835917562f149c18bce8ebf2cac5e993750c061134197835717561e849c7882d1066207c44692c30cf22d9c3b286490c962ed41a8809d1742042433dc313040621fa33ac67b0ebe19d2445cb2b17a6180c226832f17ae1e4c31a938d0cf62244445889310e2226c41b939115ae4e4c5e7853b0afe1cc40cb870917560d2c5d0539396562f4c226860317ae4e3431a87930cf6222c44d8893106e4e4456b819d0f260cbc1a78ba10e124c74398539197a62f5c31a8793065e151c398870917424e3c1a48baaa71f063c9c5538d8c6a1e4c197825704a62eac5b3809506aa0d2456b8ba10a8e04243848731116622ec40f888d06264e343395357865e064429e937f26ad4e36101864910fd4e2e3d0837aa713025c0544bc5832e112c9bf84ef09c614a45de8bc517964e1e2bc846524f94e1604a887ea707156c9b853818f460dea9b3c09526cd4dfe3d1837b257f4afc2bf4fc794b23f1c9ad537da1d6102c751537b88123a6a9bcc83711253f1e7e3852526ef06842c44fc794b20684595850926e6162c22c8bd31f8e4dd612b9356a6e7155c9ac535786ae2eaa954c1a1252914262848bd725521424292935726e306742c4450994b24d6c5958a5926ae2f5c197937117560c0c3cb82ed032622dc41a882f1056226c284537186aa4d5a9b7c43d08b211545e98bb50c06192c33c536d8afe4d8e4388890a6af4d5c9b18b2b14b22eac1ae82ed1f7a4dae12b825117a62d9c9b4c095041e4d9e32b887ea6c729649b1935aa6cb198443f536387164d5e9ab8302a6c3095c22c8bd2a6bf17a4309535d90da226c968886b103e0cbc1a48ba102121c2418981370e62080c03b863304554d5e1bf9356a69b1c249a6535794b24d5c9adc4fd179d4d5e56b8bd70a8e2f5c1978a59252a16249ab935989ee2ef29abcb2b0a962f2c383843d08b211545e98bb50f26180c31a864b0ce64bb439853558e624cc644d886c87170da41c5531d8a4a1622284cbd7065e3fb40a6854f0296156473f8bcb1e121b645de87071fe61cc424784050a114c263fc87dca5fb045c5e552f78082010c0c552e5a4fe0b1296ec7bd0fb54b662e7860ea58f05b443e52b58caa10e2959c70711514ab632a8692a55314ec5e752a3904e21d294cc0c30d6e09e292ac89b0e65437639785c50e61086e0d8821a966706a459948cb86da4b62125c1ad049523261b7930890a70a6442942dba6720b6a250c5c50941231e2ba90dc918b15dc99848c3880a4bf216ec36f26390b5616e82d4916f0d8497248b5834a4bda458c61f25b922be3d68690915315bc96348a182ea4a62447c02b254521ce2e592a890d30694959402d805a4ad2431c5c3255909960d58264836706940d9437d86c20df211ec367047908260d48208841b06a4106420b8352082a1f0c39307c115fe2b6857e856b0d9415a41c9834e07220e2c1a70389071e0d381c6847f0d9c11f42b186ca0ac2187c363061d06e60d281b8836b06940da41bb834a06ea134c1ab04d120e61b0925486f30d841bc437786c20dda1bac36106e911861ca846087670e441d9445f872a117a285c56f0a1514362b7850c884315cc21045098ade14223ecc8390fb120de41c8836904f20e4413481b9072206a3fec8390ff905b6439816c8fa721cc3e9484d90e62132415c87310c5002641580088fd320ac3f447bd90d21ef2433c86910cd21564348854911b223c446484b911e212a408c8a91021226e45b88b490bb22dc42e4821916e2082407c8b7101d21e646188788f7f230c3df485b9186216a424c8c31091207e461881e9027230c4094887910e226a42cc88710b120a64438828903b221c40e48039142200a3e0c8a10f812006458880090ef22bc43b47b3915e1eca428c8af10a11db6465876c918323143b6487d91921db243dc8c70ed921e6460876c8b3721e42cd487790ee166a3eec87d0b351f6e43d859a82db1f6c0b647d98fba05b23ebc7d902d91efe3eb816c80131efc00447bd8f7a00223dcc7b900111ece3d980088fa306442b6857f10da22dc3e88109026a22d4384872f10d6230c40f828f06214d4e01d84b307590c361b1830c86230d8c188431386c60c4a211c5730845118e1ca84629f2312647c8533f872e4cfa99ec57726794ca61b5932881d715dc075531786d24c5a1c5c1a307154c860d69320a4b30e5c92c4bdf835e2f7a98cc36b26314c8e1ce9322a5f7187c97d5351833e4baa96bc39b25ad4b6e35b92daa5830e6c96052ab8b8e4aaa95cc19d25714aee1b192baa59f0e6c96743a9872e0ea294ec39725394a5e1b79296a4fb155493e424986de0922127c36f049d10ee2bd843a8a3715dc28d43a7872e0e9a1d6c39707590e961cb83a487e30e6c1f843eb87360faa1f4c39b07d149d60d89274886b15ec21a44338af610ca21cc57b08710b0e1b682c2858f0db416342c986da0b22196c36b06590c9e1b58326864b0dac19241df835a077a0f0c1ad03c109ce0d8827284ef06c413b447d873a)) (q (ReplayFast.packedGroup 6 0x4f822fdcbab0f42021c4b9896f279a0df4419888d27b219da11ecbd328262eac3d093c308aa2ed40d08087011e1ff411e8ad7010a501c9888ba10bf64bf45eb41138222044c36f47fd811e192c41a8833109a2234973423da78611545da808f17a6504c5d587a10c964e3c9f5833317ae2e847e3884f10921ff4444823ca8274f0c04392eea823083c989540f812a021c4b9896f00ee4fb4a06cba12772083c3bd82470656073408c93bea817080c33ac1090ce950260888113004508f633b8633010e08f410180a504594fa63cf853d0afe21b4437889b111a067c04392dd07122f5c3b986350cee1d94325864d0e622ed45b3833b012e4fa29ecc633046119d619d8674a5cf108c1e68678a5bb067c97345fb833a4f622fcc5f90bf64b72a03c64d0a9e156c5e58bd727f218d442488890ced501608880dd02a5500e1ec91cea7b31e9c2c453d397424f4c97ec7a1010e18d4384833527b2149429892fca803083c11353ff87fe43ba9fec64304614fee376878ca7f30f649fbc64f08411ac6358878ca7eb1eb41c453f38f6e1f829e7c115279d4fc65d592ef179d4f4e9e98bd6a5fb4bf40aa53ef8e2a15343aa53ed82120ccc09b53eb86821e5c1bd53e9a7662e829f3c53f0f2a15fa9f2c20f0ede1dcc195817b27654f863aa871517954f3e1079393a7661dec19546758e120c4a284c1590651021e04393930332142421e8675029a4f3c2258509810e06649c993e10a124d749e7cbcf26b71eac2c54509a7c2021c0cc8509029a02a402a8091012e29649ad8bb50a9e15645e583eb177a0e9c9e753e38bb20eb29f0d39327bf11649e153dd8f2e4f629edc7ad0d254f661bd873127a3226c417539397a6113404393d1033a15d45e98509065e25cc4b7939327b22eac3d0825516ce0d6c1a7808506de02545eb8ba10c6a1c2452c93cd032622dc418882f0f9a226c39885250a622f2c08b818b02a203b40638102a7b3021c9e887af14b206742c480870ab24d629c9c08727a206749c993d38f4e156c2c4539397a64f4c5d587a1065e2f5c31a93d9272619da9eccbd327a2021c3258bb527af11549eac09726194f465e98087179e11441ad8bd7179e2f4c29d93d127a70d5404353d19756065c3cf8509065e25cc4b7937f0afe095443a8b67106e4f3445b4fc78e2e3f1a9e3c039074d4e5e2c4931d821214942a6813717961f3c42d93729f8f10841eb83d9179615349cb4087810e142498e87a50c864f1c5e781a108b2162c347869100aa155c2a6860b0ca219541d68fc7177a2f2c1f48bb5279f0e841ec91eea78f021c98e86430f4a3f1c56b808706a20d5c5d5853d0f462e840c7832f0afe21b443a92d1106e4ccc41c810114b14e6e2a68588a6e71c3c1ec850ca63b4f1c5e780870f4e068498e858b26e6296298ed3c7179e021c3d381a1263a4e6a9e6c09527994e6e9e38bcf08aa2ed456b80870f4e06841ab8bab06a22e8452c939b0b114f3602a82cb2602072c123824d04221e049e5d27f058d4e6e08485570a9a2ef45e580cf07b21c3c999939b0a194f1e5e9845117a6021c1a88ba106ae2b5c29e93c6a793023c21153c797561e84084818f0a120cbc2bf937f10d621d412a881f106e2d9c41c809505964c040e58247049a080c3c0830d04be0b0a9e2c71f0a45021e04393c3a6ba2f3a9e0c6410b714efe041807f00454ef6291852108ca15a29aec4fd14b1021e043935d0a1225cc4b793bd06ba1eac0d08459277e18f43208221044a02a402980550122008c38d85b9144e1824349471b8e364f029dfc6910d1e1dec32886530caa182c2dc93bf00fe087c36f93c1823209c419653bf81520154048928507da4b129dec4590b19021e9ae8bd715ae0cbc5e987930c6a021c3b987af17560d749dd93b916cd4eee3268255276d4ee604a93b3841e21fa043cbd325522f5c56b935d010e2eac1ae86350f2615d4284832f034211545da864b17262f2c9db825527662d9a9dbd38f276b4de433b53b382421c7c1b58095041e21fc0c58247065a1e0432f804d0396056405d83bd09a203fa5c9c6350f26151c085870707b21cc4961850c810f18d43c985470a120cbc0d192cb06920bdc5d08a5917260d8c0848709031a03bc39888bd1166207c189820308aa2ed42b9816d010e023c5b381f9048d4e6e42d87cea72f0484290538d8e6222fe3ea88bea6bb11345e987ab1f8e06841128675887a02a404b86749f8f10f434886550ceb10fc5da45098a124e349cb86750a121e947e3939b179e2cac19781910a7a4d745d587a326fe15fc0f88875106e20e29aec3570a134e5c9cd8bcf26ba2eac0cb8bd70f2a19d4595832f0a7615fc9bf886d10ea094444d883716ce22dc9b58657012a07dc0f8835d174221fc28493ab010a1c2410882130d12115c39883ed2032101474453b189e629629d7c26b05814eb610e822aa75709445b393a9812a4c329cbd39b08962f3a9aec35527362f3c5eb939715ae06443ca853f26ba15fa9d3c04503b94e5e33a87ad272d4d569aa857ea74b11649d1539ba73619d49d1c7ab25514e861d383a121d14e7e2f581dca73b175c1d2539b88b219d29ccc19d0ab6162a9cbc43d087e2ed49cac655012e1a4c93d935f08714dd608b8520a6af192c210534d8bea0efa3afc7070a1919d63af8bd3165619d45e7844f269a) (ReplayFast.packedGroup 6 0xa8c7f552b180464cec9585467805606caa32c5d92539518e3d581a108b2162aa30c6d10da64c1aa2fc87f049a084c0e785b8a8bb11543b99294a8b705e429153f7811e4fdaa2cc7710f021a32a2bc871105615fc0ad850ca72314ac383879503224f9c1a19390a8ab048438f851e812702440498022a8a704243848310a8a31bcc164544f8f2a14ac2bf544d86aa0e22079c6eb01e60ad2a25c53f026d512640b8822a88f208446054458fd21f72a21cab525ce29caa20c53f25cd4cc69988732a5cf0cec973543f89ae315aa1ed28109ad185e0c88616a8770b7c07786e5056946bea1d91af0dfe494aa1dc6fb0e0246caa1cc4ed09f230daa1bc647046150d6a188aad286713a454e543189d61404629542f89f613bc54b542d89fa13ec50f542789fa509aa15c0fd09b150a62958a20a6ab1c1c9aa542789f650962718aa0a3e33be446191f1082e48c2a11c0c1017a062aa10c46d0ac92c2e29d853d0a522c2aa0fc03500ad507623284d0a83714ec29e8a20a83314ec29e85371601505e0c9833f0f2e0b8c1bc541586d604540c55413822a0caaa08c661013a10e29b7c0f326dd503e9cb827ca81b20844175381832e4e02a03c451088230ca9f8c11526314bf635686da8c2f0424387852d06264bf409b46158c2a167430b53ed822a50420eac09b03aa0932284c76f0a114fa623284d4a7cb1f5c3e68102a7c3175436b53df88da12ea9bfc66126fd4f4e3d78588a79f0d5497753cd819a063409a53c38322113c9f353b78e0e1cc23e5c8210f954ec697e8134a75714ec2a38b0ea7470d24977512381ea0b0288cc1cd039e07f41de9123079a44629d0c11101ba054295dc26125754e661308310a71b03cc9c65397816e09ca9c9c0fd09ad4e46998872ea71b15c41b186eb04c20acc9c4c81b0ed94d563ca9354a7070e741cd851ca6ff0274126536f8dd60aca9b5c01701c14d963ec884ea6c3046c0c5535d8ede1dcc9adc52126b305ec421531d8e121c1c5fc51dd85ee4b2c3b8877323b94c4645f8136a5fb1f4c41252e782121c249c68136a59b22fc39747d18a7e1f42958c21110fd496e0bd8520a3a7072c12482470f02474a8eec1cb049a474e0c082c68a130484284925a97a7119495045fb869217ea5e7c09d26c9041e11192b0810f041c5e9935d179e1eac0438fc7887a4aa25d5c19d26b52e8601c933e96cf4a3c0734b2b80664bdc0114a59806a0e9a4b9c5f1077d25be0d09388820f113404340cb8c861a42043c107010a032c5b3810717422eac9d58b2b0332021c4b9896f01520154029817b01222964011814f01ba4d625ebc1170a9e05525e5c19726fd2ef604880a896cf041c0cc80cb010e25cc4b78085261a05ec0488093029e00cc01180dd16cd2e860438107010a0664065930d02f6053c4b9896f01260244019802301ba2ef497793b1179d2d9e5de80cb27412b5e96690e8820f041c065935d179e1c2e0d087a7252918de2cf85af0db5041e56b8bd7010e041c1a0870b1755041e56b8bd701962d9c5e9810727462f3a083cad717ae2d9c5e9941317561e5c04380cb0a8e47548ee8fc712e625bc2be857f0ad21594436887508fe1414968889b106e0de45e58077026e04ec9f68105020e2e849b5871f16560cac11182171ff24764347802b0c6e182c30481bb0b721f7c34b846b10a2118c8e94bcb97561e5c043897312de4f6439887050e122e849b58b2b00aa014c980812106560ca42fcc2150bf12d9ea098bab0f2e47747e380cb010e25cc4b7863504ae09548ec8b2b16ce02545e593e7179e06849758223279a091c0fc917297972eac7e38875106e2f2c1bc51dd9f8e032c04390db06822eac977823d179e4fa45e94fc7810e06440c793f097972eac4b9896f04ae095459593cd16cd2ed642e886c92e30dec4b6c13711271f4c41a47fd8f4e4e623abc7ab25291c363d2864325611c2e97793c28bf74f94107838902de05cc9c940cba7be032a2fcc26b004508f63d692e28197504c5d593c317a6021c4b9896f047a4d8412a8b2b16ce17e456b818f019517e604a836f034215d40428227042205a636f8111251e053a065d41317562f4c11e825516ce02549e19361165611545da81a10aea021c4b9896f15ae032ca06807715ae2eac5e9825516ce02543d081a1066605a42fc8bd70f4e4e5a2fcc3330e12151c39888bf281d05a65e980870c6619b431a8bd70f4e4c743fe87550eae47743bd85d1049a073c30640cb975609545b3809506de1e84325808712e625bc4b8896d279a29642fd82270406083c1088ba10dbe0424199889301560de40b4808b011a20c441688330f9a207c4468103062619cc065870b0e1a17e2449c3610ae625cc4b7810906660de441a884d02da108407683d903162f2c08f811b0dbd17ee04393d8847b504c5d59391047a2d9c04a941317564f0c0d08bd3010e17ec56b8085279e4f4a444c7a7270517ee11e8b6717a6504c5d587a1278611545da80870bf62cac301936f112620dc9c593eb06662f5c5d093b9041e197c9898615024204745e583eb07b243ea2fdc23d16ce2f4ca098bab0f424f0c22a8bb50c96021c2fd88890cee4edc448833306821f4c5d08bd7281e083c299931302422f2a444cbab0f4225cc4b786330c6a2f5c3d387fd281e4b4441793cd06f91ff604385250a66))) (q (q (ReplayFast.packedGroup 6 0x2d2e28086ca90531f745a54205840a07023eec28d051633b2103c7dd040e1a841fd8cde840f0ff4103882883831734017838f034e06fc0e094cc905308946cb47dd90521734017838f1b121f746674829905208946738d97040f1734017828b040d2d2e2e6802f040f0e3c1034829905232f45a587df10a2104c66f814d0e96159c282850f19b20d1e058834696971734017836d06d206ec0db827f03c60bec65f48298b9a00bc1c786a10f661f7614582078376081c3ef47b388263642350c36b06d2053424fc74b06b90d1e352846280bf53643ed805f1b6632241a38dc507fa2d2c6dc4347805e17346bf8cc3051608243ef838f29da34ec103848d093e128c6df8dc119e6371a103cd1f034e0dac1b6836f17162e645b18263040d082668f81b903ca354a02fd4d90fb605d40be805f1916321463a814f005e173414281bb0fbe1fa41044345860e325464080ad071e0db41b78369025e0cec1998c9f07fa32ac3a38be116e6098c0e1cd1f034e0dac1b781c2841302b41c7888504120d14183826519010d161c78d1f034e0dac1b78b5f03821ecc02c8dc884cb347c0d3836b06de0da4131833316c2070e0e181c10fba1ecc30c80590439082624c8ad080bf53643ed8cb3198a1f6c6c082851a3e0dac1b7805f1a7a0c1ca778b5e80bf02b4015828529aa53b4a5c8dcf1bd218642cf85af0726171c0dd87df0fd22014104872300bd082668f81a706de1b746f7869f0e4e1f7413381c316d1017e015828518de171c0dd87df0fca1f8c3f888051052220c02f8d3d297218642d38d550c7219b4332860d1bc5017e0568d1f06be0c1c30e8209041a09a41a2834704ca18e411d823900be1a8435187a102520ab49634cbb846a32ea659c36b074233e465e828517320c1c6594cf98b9a00bc1b5817502fa0da414e8b99174a0ccc19a81bb15a22efc3f381530ab61f145dc84fd01b533ce2ea9494996732e463cd4d529da333c1fe8ce6969b18cc114488586d60db41b48b8717120ccc5654869838a165c13347db90d22d3463c94a71a1233ec1b5836d06de0da4139939704ea02ac00d8cb30b521a5c2d785a10d5a087468c8cf319f222141ae814d044a1f6c68687251a2922166848cfb19661c8c3edc2251a2a1874681838f1a3e069c44287db0c721784332860d1a21340e246885508c614141fe92c11a0533e61b585af06de08746798d191a1233ec659848d1a3e33e41509487046a33d2a43c36b06de0da45b18b5f16c2130419a833316d2157455f4e058f8a53aa66ac7eb038d2d364348b4d0b9233ea5a6c86906d60db4a4f8d1890d3097c43485cd0b9638125a5d4d5045121a6a4394f9005e53dc43494a729fa2d2c64d8c75169a531c6574b4b99aa00bca53836b06da02945a58da9169a527c6d84b4b805e529ca638b4b1c822d3472d4b4b83061ddc0ba878503fe135425f929516952d3615194ff03712d2e24c8b4b169a139c5164cd5814a0f3c66a54d18b9e5342a7ecd1f03ca078c1b6836905f23542a7cd4f7294e097c68f8dd9198a00aca7e94f929fe06e4a80c1e51aa953fe34e848f015e1f7c3f387e510a21f14443846101ae13b436554fd85463812a7dc4ed08c153e612f8e04a9ef0dac1b69396840f070c1038876a9eb06e40f281e71aa152e61b5836f297153ce37e86ca90d30f4c12f836b06da21a49cb8e0505463312434d4a71bb20e546458d1f0bc207a412f81a706d60db41b78273272e09d470280ab0036331434b85af0056123c10e88691a7a1f7c428887708c6187430f85051bd252d46e754f19a7a53be11a8d54a9db0dac1b78627297153ae08080d6992b3204a6a8c949b930dac1b794e89a3f347c6e4836d06de07f40ed54e98462089c313821ca9a31a14306407980f21eca6e4d4d11b92347a3ebc8170fad539e2d38646a9cb052c07154e38baa1b542d78646a9c3189496754938baa524aa6cc36d06d24c04a6c54df8dfa021aa6ec36d06d24c0417e8d9ea9b716bc36b54d985fa33da702c36b06da37bca4f8d809b9337247028de2a9af03a41ad86dca973019c10e4e05a9720f147024dc9a9720f4c1e68dc8a9ab0dac1b794d38c6201cc10e54d19a3e52041b7836d0b3a01140f054cf85fa35f2a66c7b30fbe06e2a65c5a707d9532627f8c4aa98f0dac1b6949ea98b2a9c2948aaca987139c62e54c18b960a340dc54bf8ae6023c0b654bd90aa1f9aa5dc77f02fa12ac258851ea9730db41b794b78bea01440f054b58c4a4b02a59c5d3075152c62129290a95f143c96054ad808e0efaa55c6fb09361b2a92cc5d924b11b1e3f288870d8d52a628084eb181d49662589258a94f0dac1b680c30d6e09eaa52c6250c8d528e2e99480a943173c942549f8d5a09d2a4ec3331745526e00d80e68f831f043f154998292495aa4bc7470db1525635594938e8e1b7256ccacf159a0cd456c54918df6021aa47c74d06b952362ca8606a9170da41b682fca9131a940588460a90f0db41b493009a3f0db41b482fd2602347aa42c1bb0d96520e44387e4a90300d4942547f8bb20e92a3ec69f0d9551ee1b6836905f151e602281d88eaf114c3ab52b588ae4ad2a3bc33f116d51d61b1870910f151ce409882ca8df16a41de946ea8e306bc0d68248a8df11cc26c46b18d6a1ac2a36c6e504c20b4c158546b8e121cc2a34cf552346) (ReplayFast.packedGroup 6 0x15d4625857b18fe308263cc5750af215dc64a8c791c9e32042978c4a990314dc7274c798aea15dc2af85610af205dc0bf85770af62a6c5428c8118f20f646548e591c3e105c1ad83e91bce053c2cf9352992b15e454746798cf215fa645cc8b1927175ca404c8b8f0e1dd43464c898aee15ec96b8b891952105c72c4c8586b61d5233cd3630cf129b62bc87870eea29b46448a9e94db15e46428a2f0aea2a742bd8a850f0e1dd4224879f1ae2094c12b8a3f14f24b8c9dc8a6c990b1e1c3ba8c8519131a3463cc57b0af22a142bb8a9b171231e2642cd710af215d454e857b150a1e1c0c4877502ee2a7c224879f03f2093451f825514f20e241a48a6d86aa2944197835714da285c3e88aa2990315ec2bc8a850aee2a6c63fd2d718f30f6470f4c75a7a21cba639c0b908f92f864438880973715e42bb8b9a88eb1aac23a4ba3829e15825cdc0b908ed2e661ce92da971b324c1e08c7e971315dc2bd8b878c4a0fa25afc5750aee1d342af4b5d808e0eea399c7950e652d2e38f812106551a8e7328f3107fe3cba134c6a30e1209a2566c1ad04012b2e028934c94332864a148a1a92e316fca5548698f8a2154a7d80d6904300fc0e348078df6181a3fac82106211fbe2f483bc8fdb4a7c955412b853a04ac94f81ba8fbb18941f647d98b4e07723d9c63107dd1a869f981b6893f523431c438f822e148a131c1a504c50d7e3f2888729550d1615b81de84cb11541de4263a97a223a106c6f5285508262cf859d084a0ef4103c01507d9081601781ba838b085408e8324838702c414282690383098c0dd414d80560c1c056820d0fea1fc440387df04d2164c0dd4129838e096c40187ee8193173401781b6811307940db405f86d60da40a5849e805b143c9914007a9b21f6c02f847f038600bc2e68007005a02246428c7519120a2c05681bb0fbe1f9c3f488050f8a03640978345193e09a425386a5193502260648089050a0a2c661408981120f3c0528dba8113032468f836d06d2022415582fd10d103262e6802f197a35fc14e81bb0fce1f1406441278a022c3a064c47f03060dac3c28369019204bc6c884a71b1e13540578127173613ac06b412786760ccc5d68557174e036e27d808681930db41b48b4b299d02261b5817502fa0db41b480c8805b1734017847f06d605d40be836d06d2081c0a6802d1afe36640dd87e70fca1f144438089019322145c38b8902a6157419a8b94811303246bf8cbd08fe0da4044812f06760ccc6c886cf175a155c27d8ba6811332f423f817502fa0da406d8089159e054c2ac84fd174d02261b683690111032665e847f06d605d40be8369172e049c06480db159a054c2ac84fd1739032665e836b01922922093c36d06d2035c044c2d7299d00b62e6802f071e11fc68f836b06be0dbc1b4802d19da371c63980ad03761f7c3f387e90f8a0364092812f0252049c4428e53055a07145cb8b5f068207045d180890aae1f645ce887508961e8c2bf41c5824a221418382651a9900b668f836b06de00b46618c7919720c1c65d8b5e805b1a7c2e6802f1a3e0db41b480ad005a08243ef880504ce0aac17e8d9a805b02b434f85cd005e00b40dd414d840e17340178c8518ea322465780ad03761a7c016c7df0fce1f9440287c5110e09a4016833b0d99001e0e1805f08fe53643ed948b000e05346428c750f6632ba0a6c007040e0cbc2e6802f08fe0dac1b489710fce1f1411281c50a4a05341ae87230aae154410286a119ce2f8473046a19a3e102435082ab197e2f846d846a19a3e0dac1b6836f06d22e1c5c48acb16ba2e3c5c68bcb046a185a102c5cd12e21f944438d991afa1bfc36741c58efe0dac3bb8369038a1d3c1ae812501b202b46c884131b2d001e2e6802f0fba001c35082250409001e00386a1044a0712003c02f12e21f9c3e287df0fe21fb46be821f1a6e11fc68f82251b2e353c30e82350416001ca754b4b88fe040406d49718b9a00bca7a8d1e8fdb02b4017847f1a3e1f7c3f388050f8a035c43482ab0fda099a434c3cf014a369a3f6c6a50eee05d41b687ed094e162427e8b8e8fdb04046d447dd88fe347c6428c75190e02b414581e7037238143f347b3851617340178be10375081e3ee8cbd05463662102c20519ce0a2c6cb4205838a0a2c3d941c599be104c67341c380be53643ed8c8b1b02347c66281c30556522c6cf41c39a3e5404056828b00561fb46f781c31b6606cc056847f0fbe1f9c40287c504ce0364352812f1bb2129c6ef41c380560a2c0568d1f040e071202fd4d900be070c10247ed8b961a7c0dc826704c720143ef41c584c61f7c0dc85930b1e099c3f681c484c71fac4028868840f087ca78420599161f6c6c08cc505160dbc1028b63043e34f4a778d1e840b331424d84951bde1a846ef41c380be53643ed820718ea12643ed8c85040a3204056828b0b9a00bc1c78d1f06d60db41b78b8b17322d8c13181bf03721f7c3f481c2840b02b414584991a3e0dac1b6836f17162e641028b62840f081c24882070932337c350849719d920a60c78970840f087c1038cb9043e34dc056828b0b9a00bc11281bb1a961f9c3f287c5110e035c2098d4510521a846a648298d3e2d2a103c829040e32f46cc82a31a9e347c1b7823516c520a6103882897c31a7c05687e70fca1f144438b7381ae)) (q (ReplayFast.packedGroup 6 0x37d41f980a51bf52ec60c283c11936340c1a28ce7005607d42e1880b83721f9c3e28783815e121ca7543db891e1b2a0c2ccc31a4e011406b8787031206143c181ab04be202c67382c503be07840f18d0110fe170c13f8c9f1bea0e4c5d88d09195202b401581b90fbe1f9c3e28cab1a061a941ed88768c3706ac30d4cab88ea11fca754ca99a02170c0f181ab01ae17dc3be8cd3171a2e6c68186a50c37327c6fa8393036a1f7c43b861b044638325d8d4df19cd202e6618d2719be34045d88d2703f201142bc85770b860a2c0158d5d03e606e43ef880510161a5c3528d0308fa003c02b4c8b96ae11145a34c4f83e635725d8cd270bee345466940d78bee17742f085df1986349c06b8cd317620f046548d1519cd2ec62fb85dd0bc2177c66180d719a60d146738c8b1762342425b8d1c868b330c1a240d78bc2177c06b85dd1a4e313c0e0c28b052e0f040e08ce69953035c13f8c4e878315e42bd83c09763035c2ef85e10bee1df46698b8d189e09fc1488d87176236da645c0d70532313a405c2a9056e361c056826687bb520c0dc43459a4e07060fc80450689035e2f085df01ae524468440d78bbe178406b8d0308ea12ac68e40d7991632a42ef85e10b1e165c2ee85750af217dc68e80d7189e070466984b71772139c5db41c1815e00ac6448d2719be0aa415b8d870382099a06bcd1d191632a42ef85e10b2e17742fb8c891a4e337c0fc8045068a0aa46c38c4f0162099c40587c507ba00ac06b4c8b8bbe178423f8c8b1a1211d46558d0309063462645c5df0bc217dc24284930936340c67d8c8b19a532ae23f85df0bc217dc23a8d03090e12043be8cfb24b22e32654c5df0bc217dc690877d171a32e46818ca90902120c2428cfb1a3249646844ca98bc2177c65c8d0319ce17dc6908c4f03ea334c3be8b8d0e02163c2cb85750aee0f4c68c8cc51a5232a46848ceb112a227c42887e903720004231850719f605246554ca9896e32a265cc5f71a42334c65c8d1d87a634621e0cd8707823472690c5df0bc2339c08087010aea2ab42bc94249a0715e42bd8d2d078237fa675c58f0b2e53ca673c5790af636941e08d20971b15e42bd8b8c99bf07e49904c4f8af215ec6274bb1816e051c92b4b9b895e2e6a1eec3ab19a50f6e2bb857b07ba0f6c5d84cdd8bae4a72669cd3114d90fc62bb857b00d20fc25f0c6cb17c2181a666c485187532f637d86c4995f14a46314c478e4a1b125d1c23516652d7e3608c46900f006c070477d8efa2e243be8c9f00ee08aa3beca6d1a062d7c66e8cbd19ce33ac4038e25199a1df43ba8caf0ea22e8c66f4ccd8aea15dc669480794da170c67787e10f6e07cc33684051a5233344038e2a99d712cc1e98dd3080a37b2673cd0316be337465e8d61080a35da65ecceb19ce32f2675ccbb14da170c25a8ceb0cca34dc0f98cef0fc21edc1e98d19100e37ca69bc3d31ab133ae65d83d319d533c605b80e099df009c4314ceb8aea15ec1ea845b1bad32f66458cbb1bba29b465e8df30df61214654cca9152d33765368c89079a3402669c14b0ac133362b184b5082e2e8c6e94cc98b8606da2b1c14b0aea15dc25a8562991712a45cd4c4f8bc2177c67883c11a012d7e6818cd3199a2d7c66483c714d92d7e03b8a6d191633bc2028ceb16be1bec2528c4f098e3372645c5750aee12c46458ba29a6b1d2c36e4d31879a33366448ccc9a07340c2018a6d079a32246fa4d298af215ec2f085df1a520f046fa4d25a6ca108268cc5790af617842ef8d250782373268ac03303f2343602280569a1315e42bd8d3507823842639c5790aee31ca681cd0314d9313e2bc85770af6313c1ec8c229a0732241e68e0299f715e42bd85e10bbe34c41e08e0299f30d6c0aa4cf38d5a33b605b827899cf0f4c5364cdf87fe37b266cc2b7108d08162e68204998b15dc2bd92d6997f1764a404ca9995215d42bc8c3b09ce3102654c5750af213fca1c4ba3a4b215d40bb817f0aee0eac5d14c8b8e96157a536ca6d197e379a536ca6d1c6e322c0528ca89917322c70f840519263962645c5770af60fa463fc59f290129b65368ca907f210446454a6d94da15e42bb857b25ae387c1fb83f51cb2393c5d084a5198a39141ec8c891c12131c63f8ccf89fe308a3dcc7bb0f71322e6458e1e998b29b42ba85790aee3314a618c4e998b15d42bc857709da5322661c04725bd32fe64483c51c1132f63a385750aee12d42af4cbb8bae4d4a5afc57502ee05fc2bb856116be053a65cc4ad1735302e39186d696f3302c623825516f132ce182835c995f15d42bb855e995712cc2b04c9f8aee15ec039863107e1158e3a5856299172e2472c4c898af215ec5ae4a6d8aea15ec5368e59193e38dc6448de71916116a644cc8907fa387a64fc7870eea15d421e868b193e11042218aaa993f15d42bd8a891903113c5454a6d9712387c53685750af632041ec8a8909ca2a32640c5750aee2a946408a6c993715e42bb8b98992b0b2417e4c8189ca2a9a63ccaaf14aa1afc5564a19943231e4552853f155131e62968535155d2a6e35686d694db1dd42ba857902ee15dc5368daf15362a7463c8e4f0a5a14ac50b8aa3154229441728a7906b20e1a63ccc791bce15ec2bc8a850aee2a6c1ec8c891c3d31e663c8a6d1b5e15e42588e5f0dfe2a8263fc5790aee) (q (ReplayFast.packedGroup 6 0x4d862ab84c2a6ab0bf4100534d81ee11ea988ca7d0a02305297ecc4f23fd4b860bc82c8a5bf03bc67352bf8a7a4afa96dc7a3257f4afc41c48a59136229278acb9b1e2938463cf87d097632ec470852d7955613ec55852b589f62a02601c44718050c86190818aa563115495452ab8342517294fc0bf031547ae1e691eaa4ab49544175263a4c63b0c75b83fd1d714a0e0e582fca4fb178c1d9526f846a41ea910c0fd058d335666a87de9dbf3bec76b83c71dbd20862f1882088472134211506d817e37ba80ac18f068222da809c10b26224eda805c7cf10b6351209cc13902b604ea7d8c02b036d3cc60b181349d670a347594f2f8a7e34b4969813a9e1f1afc0668f6a9cbf1e543e8409b877a026c1234e599bea01443308c9a9ca731945588e4f89ce315a722c4e3155938de08c86de83ef07dc0f58fb09c5749bc8d0866d233d2cc65198b3d05ae2cc2712c4e909ea2a3a70fca9f075e2a2a708d0151e1e0a3c7ea4e0d8a9612da704d299059138168058e8b07fe406a701c04309b12d465198b5b09da2d426ffc4fd146537ee090832c9beb01440ee4df3980a11146094dd3809a374a6cdc0991b3537363ce81931b992d7e35f8b5e9bdf0c5c13c4ded8a02295a6f4c4fd285d379e33691fc968b2d146204de38a02021a6efc00d002a015a6eec04500860b226ecd02505063f626ebc2ff0576062a0e3d283038d374e15d81de9b9f374c3378dce9ba740b433890229b9f19b48104dcda87651cc1bc4dc5878a404a6ddc7890f0e09dc13a83171b7302ec0c54db7829603926cdc067048d22ae6cd88aa9b67067c9654db1a84611f26d7c4272521369602387ee9b3f0254123486f90de366e44686729b330ffc9194d979b22365c17282e31561365e04382f114ad364660c8ba905d629fa6c4c2430cc5361e6c39005080a3a0a6c3c41707fa3a126c0d20d246e0ffc77f4d7d8332053a3f6c0470779070e35281c2850f009c3f6414d850e05326bbd471256135c6983945e919716d44654d618b7e53ca623c5c5188d04ae013812a8a5714ac9aa4d5d8322512a64fc7a127751f4619c87d0971b179464f4a5d817e2e3226dca5d09b5356601381b69aab0d9ca5f4d4b811e4fe26a2c10f26e535063d692ca83a303e40e84d3d8072528269dc33b28a534de1a893ec9a63063c9f54bd7833a2f5a696c19127cd34a63d388c6916306a4458488f834a223a41cc7a31071349e04b92b48aef15dc93e4d21a15a08d483c4d1d82de05ec0544d198bbe17848364d159a2a34644d08333123d346619a8341121134564c889bd06762432684c05b0c3a082a681c50f07dd340637a939299f717942f3878c99d7066ca264ce78dca0aca66cc20f1695334e3cf863526624f0a662c1170a3d330e0ce8586997316ac2d1860c995705e40b881509953005c07b946e993f18842e785b8993717b41de4c738096062a0e8c1d1058d313e62783c70786491a627d22107a248625e4c5e1038d2f0e5e1828b054645725e1cf8f051a3d125d8cbb1051a0a2c7be4bb19e820a8c8a34b9b973645a41518f4897370a341458fa0964b128c1478b24971b05fc0be8b898d6209e25aac57b012e062a473c1ad073217d438948e591ca239c2dc4b45a86250ca4f2c9e509ce27e2576c19703262ab2567ca1f01a22bfa3c5c78b159e2e940668a76959f034c0678a4a8f17284c56780d115d91df6198833315a5136e26d8aad09b6138462942a784c20a9a33dcf89203e0a8c921461b86ae4b722b1c6590b71141e3bd8842896f068c9e9447580e2145c1f7445d8ee61dec3a743f18aee4d821efc1a108b202a21e0c10502f619ea1c9c19102690d7e0c88136868b0b6416b8aac83830f3406b41b980564a7c0dc4189834a223c97088b0830b110c5a240d79912035c6fd81850b4e16742bb857b014a2e341f494811bea0ffc6e640d7991206246db8d5d0ce21dd421e85f70f0e1a4c69381c1030a169c06b8d010b860d140f98b8d07e237d41c98cd3053a0d7a1c9c393034a15e42bb857b1736340c1e08bb317862f240da83df08ba51121e0c28505220f0466c8ce6831332246ae86710eea10f42fb87870d26349c0e081850b4e15dc68081f303121df46698b8d1736158c1f88d031c0637d42838b551792074c0fc884719ce09fc1e041899912349c6808775087a17dc3c386931aba01140c285a90f1606241af828b052e0f0467382b703f209d418a824a86bf19c42ba857b176611145e64345838206142d485f70b861df41a2802b025611fc23a84871a050d162bc8577015602bc23e8d02838306142d58d09068a32240e043458af215dc34e869f1a064b6c1e041c19a02069469380451a1216fc0c285ad0b5616a42d380d70bee0d141af877d19a6313c5c6803318e607041f88d031bea0e5443b861f1a82019c01180b70c360f021afcd011a120a8c01585bf1aba07cc1af81b8868b16fc44a8345054652aa1a2c8950fbe349c2df81850b5216742fb8cd3189e00cc0e081b9005e373468a8ce70dfa1b2c23f83ac83830a3414c83c119ce0adc93a4185998634040c283c1068a339c6618d270bee2e240e0829919a6342425b83d31b992e260c283c1068a339c66185f7171237345d88cd3096e537c68444b78bb212dc97e4b899986326c5c683ff082e37d45c48e0c9937330c2bb857b25ae) (ReplayFast.packedGroup 6 0x3f42748a3e9c6f14046034a7989d229e2607c11d1c6d301e64a95392aae543ca5c80531936549c563953f2ab6558419783512abe03c60c687730f023cc45b88c0717e20d9c2b9808f02124f9407680f109ae303aab0c77b0ee61d443aa85570db5557e165955d845618aca83555b992a54e4aab805504620d74aacd4952a2a1e04115862b042a0c54aaa9506aaaf068404b8455015155560fc82fd24fe0b22798c18d2aa620c441a87cd0fa64ddc08185251e61554e3d08378aaa3547c53f833d14394b9610a831525c9553e162954b83f20b22a8ec06f2a75541ea8886630bde080264ac0a5192a552c03f80a52a3a541c04f80a3192a1b7c2c6954e995f32bc729554f8f121e1ca1181790f02553626a9426aa0f325405295072a971634aa4d5430a0213ec475554393f213f447955078f12027c3c380a30316015464a80a52a3a01fc940858d284d3256052951d00fe014ca83954302f2551464a8781058a54041004c9580fe0294a8e95432a8a05e43c081f9192955160d880bf0dbd550e05287732552550a500ca01137209544a8554380aa01fc052951d2a0e1e2404f87870146062caa19544aa8f16b42d98662aa8b2b34100927f0099550e3c4809f0f0e028c0c582fd2a8303f4a134db9845236e40d786deaa0f02943b995112552541aa96c79d06f154761cc952caa0f196432e809f014a028c03f80530f121e1c3c094731972169436f94232a0e0fc4960843509aa0efaa83c0f7284d36e63c4877b0f0e08a46dc953aa98730546348bfd161e394c3cb92e69ca74eac6344cafa75632ba6f9ce531be6530c5554e4f8a8e23026f9c4ff09da3142606cdf31c9e3034a61951c9c9f37cca838e4f2a4d37ce6f98c0d2a3a139453c8255147d303627f84ed181937cea83952709ce37ca8ecd1d90cda475a7bbc3ff1eed54fe0439527019a2b1aa9ec255170514ae31a852aaa43548429155338bf254cca9d552d873652545f7c09708692b5656a8ba917de0cdc57855218a4211b42b44d919b225484a96404d809a5402712c7890f0e1a5261dce2509d6140427b8c3a9c4b389454b84dd154154ee315821caa7354e427e84fb2a4d54e6a8385012a392b0e5618aeeaa6f3404a13553589a2509aa99c01b04f154c69bb845aaa5f17b41dc552d810e0b8ca93d5271561543e2ce950eaa57302412a8b76aa5345e47a6828f22292b1e5638af2aa4f2a0412a8a44aa3f547c5254aa994d229d495d8aa8aa4b063c0c98a1d04aa2832a91c6c1284a2a62a90c2f105ca547e52b8255146d54765558a7d04aa2902a8dd43d284d07460e888caa87b5174a1e5519887e269a137c1b10b7209bc9df4aeb86620cf419f8aeaaa2f08ac118834f043950d626b9427a84e50d25a2c4db1bd22d12a7cc6ad29f154560d7822a9be72df412a8c0e981b30345bd413b867a4bf4449813a980737cc2278c02aa27173ca394ac7958e09545894ac395862c32a88c7890ef61e1c3b98cfb28e6543e2cf8662958709545614bf9821604245fc550da09a08d484b550b831e0cf497e8893026525b60c7833d12da4bf25cfc33d06622ba256ad50b15aa0ccc5cf550b867a0cc457354958b565252a80c7890ef61e1c3b99500aa1318a41f6550798ca305412a8b80981b314412a8c0caa0b0194031818aaa0702fc18b82728097012c1de536f84c24dba5accb5909c62d4aa80d31f03c13cbe0c88f2ea9ff139447254fd8b6e11ea51dc43f147553ee25d84c30d561b5aa7cd44d097d1c6e010801f0e36289aa7ac4fd161d53ce4d98441134d53c632986550fda1e045138ca909ae024c0b880a8a9df194432986550f02014c3f694eb040252fc0f054eb85fa07e410680fd289a0b22a67c2eb164552860b894a0a99b49dca354b6d88922db2528c4e914a1532695c9372a987139454f545f8aa6517a4bec8df05be25f2260c525098152fe3c081d1254e03f464d944d09b152f600c83bca5fb063c19e8378989f313c97e54b98b5216bc331485d8ae63514387885ca9571b5c13e54a1830202a2a4fc46709a94fe62a293f891571e6435f863511561c0aa4ac5b10cc54bc6084833725e152360d681b105852306a3a8709067622cc397485d90ba2302a43c5e50c1d4ec669d833b02124ec2a39c5e50c1951be17b8db28ac719742b14423884620d27cacf9509063ddaa2fc46b198903ee26a84d101f60ef2a2ec39d07321342a29c0fd05924a84a26c1b1073a1adc2dc48a183962282a25c03100ad51160d781ad1b3d50e63a586d8a867119c26852bf832e0cf495f543189ea2ab2a17c2e3010d4d3626b934d09a150ae2808c68a853148c0bc84d8957f13dc27e85011881034606880cf157d509635e86bf149d4fe639788bf917e04d29f9c6c3010d4fb62808b58a7d7205c15953e7a33e46241e3917e989f313c90583cb23d94dd69ba902103ca41e29e9c8010fc14dd60f981ed1f5d15562aa9374a7a303f41644f2f86863cba9ddd24703e64092998c79b0d7e4cc29c4c4fb14814cc629f8d2d06864cc257ed38915fa2b529c4c0cd019e2eea57ec0d115f94cae995857e9e2b072c1004b9b89fe2bea375cb9b1e2a1bac8174bc397864094788828f1fb11bae14782a31fbd03ce1b286eb271203ca567c0cd159d4e4e0b7851ea6e7140427b8c44a6cb13f49b1c50118c936e608c8db90651))))) (q (q (q (ReplayFast.packedGroup 6 0xd2427d8a1b14c62a2463c8aaf14de1b942b987911c9d1f46052867f04551c6e078816d00a6540438d88eb11da4d54029865500aa1e04340860b144e509c65493bf29e11c6e078816d09f60d8632a8773155a287c546844506c24b8c30d8349010e2ad472f8a7286c3111454087a3257e021a0b6c0f10ee60d84321816d25c60d2428094f5010e063406684fd17d231a47298bfd084709849d8416d81e20d8402980550a02190433f94f502da1c6c27e89f908451c6e0c6822309fa01dc32086430c6627e4a61871b277d0d8602980f10caa199402a81e30ef61dcc1b0837125c6067c6d9861b069209740ff88010d1e1f8405280a104563894948953b2a3a28ec00d80ff04e64ef428087d093130f1c5d847d18aca021ca7a8caf019a313c7cd8e711e2616f46ac43618a020d84078479d93760b5c4c5452193720b5c4c4436182da0d84029950126aa545402a86810c16108ea78942686c3014c32a8c9b00aa01fc0b6942706c213f44fc4361a502222a0b6c4fd13f503c60788085033205b43108361292a543caa381130a421f421b0c77301e233ac04295572a7103c6078816d2a26188402a80530ee619241b081a1190a51bca9392ab29725254a8795470cc617bc50c8bf12a3e0b2c67c9451294203f421e8c95143a290c5458a7f1c3e023c3ce842325f93256a8f85ff192933e60d08773057254cc1138ac70142024c2c5826b291d32562f781a10c421dcca2881811c4a191c375874726ed32160b68361190a555ca878ee11c220d82642c0532a02544c64a43618ee60d84a37953886c303c41b092d696cf1dcc16588339b664c021b0c0f106c23644a5c80532a0205b4a8980550ee654e4971819f0c360d2411092f5190a20cc9c48b6719f136462288d21888e2a2267cc5ff1a412d9e0508c070bfe38943754833955a501c419436181e24b5c04b80f102da544c31080550ee654e4971819f0c360d241128e250c8e321405485d5087a20cc5b38c0681e305b43108361034203c40429557292a543caa381130a43191c2ad8cf881e3014c0b683611b221dcca378bf1059607e407892ab19365254aa381a1143214043c0852097e318849559506958f1e243c387810592062c2fe8dee81e314043b98d9128de0d840b695130c4201545638a012a7e03c4a8381a1012e11547128f3081e31dcca3780532556326ca5c949517e20cbca8786210c8e0d440784bf1834207e450c80531936021c3b9946f00aa1e0411395332aaa07145f84a1980aa01fc04f927f143104a601f81289e633d643388f549b230d840b6951300a6540464a95572a1e18846c88ee18c4238de30d86469c2305b4a8980532a023254aab86211b230bf4a834bf181e20cdc19e8bf0992b08949779354990b09d413994b9012e17f250cc7890f0e1e04164954503150d863b983611b6654e21b0c2cb06c21f463b98ceb2a710d863b98501010e54e4971946f0692186c27e812717d22ff4634818d019a03bc13083611a751f262ea86468bfb1e243c380bb253d05b602a805303c61dcc3248c9502da0dc49718ceb033e36cca37861b069207fc115820314765474a69953b0302528400d8e25087a09cc07f87c90fa2555c64d94b92a1e520436b8a1904ba2ac452b8ab310021bac5d886bf0fc217f250cca190f322d9c5078a4714b6292452683650dca19d43848573288d28660438a67156a29cc3758bb104c218d41e3913c8fa31dcc97183490c3633ac50c8a1d1562295c5598a7115561e443e84a198ee64b8c1a4861b19d61dec4198c070bfe4ef42b28a19189f3e64814828b22c5301e27d8a549067021c5568a1f156a384453947c98ee64b8c1a4861b0f92555c64d94b92a1e1b5c41945fd8bfa0f1c8068d591db120ce115953b003609cc280883296cf17fc3754833810e1f2e37583cd17611f263b992e3069208ac0cf8a3b01da080c6d982cb0c3633ac280808709fa2c3c5fe8c69031a033433a83618f96040a0b6cc952a2a015402987890f0e05b40cc83611b221f24478951f2a4e044ca9c95571066544464d94b92a1e520455986d70d7e313c050818b16ce0d3c5388c0701fa387c77091ed082e488a603c2fd14ca36ec13091268f930d840b68c070f91306605092a8980f1dcca644b6783021e243c3926b029e15645b347c9a6ca0d8664a95392aae0d843e49527265e095479847c98a021f221b0cc9506c254e2419c77b0ee6156c64247c982da54e43b984f7257254aa0b6c8331b2220cc64a95392aae014c64d805502da0d86aab81a100aa08ac1189559147505b63e49557292a545432480ed02f20604a50843d0a0229fc50e8a432aa22a2c1b095252a5a15cc047883502da213408493f7279229c41eb8e1f25022e1610a80748f931e04a938521958e54fc60c8b850a4213aca1f4521810e0cf41b095571866023c2b9818d0ef603b40bc94a102064f9421e87c90f9a042c424883118c213dc9fb88b7188a0f5c63585570a4120ce64a95392aae557caad9539192a555ca5c950f2ac20d4460381a1106638dc1158a3b265f557417e80fd14f128ee3c487872a7654749974833aa723254aab94b92a1e556cab0832f2902301c3cc94952a22545402a80530c921e04a92952d04aa20cc4468e37147617fc339956303f20bf411595331e620b22ab1cec1082e4612798d55d05fa) (ReplayFast.packedGroup 6 0x17ac0ef55398f221c2433a92770e5d54ce384867524ee4c3a41cc6a90d4e1e321efc2cd04c220e4a06830e820f4d9c3d58459020e0f7aa97c5cf0c1931e631f8c78aa4f155c2c254c9803a0fba81bc4cb009e0efa7d2c2cd27190f7e04a83de83df40dca6481f503de3e92a92c5f10f19548667d860caa3f51c4011933b008a0932a89c5ff165141560f281f120a92296452872ca97b16b4a5e55118b52012a81bd0cf206e3ef2a87d10b21da123479b550780760e9a63ac33f0f2e31d4a0b47f58c5a0fa20aec15d02b61fd20b1c831105a205c40f8163056553fe3bd876f0d19382607e8d01254237d4704422d80ee08b2a7ac1bf20714ed633590da8383070453643778f424ed41bb54f1806a3432308c5e90c2119e63cf81910cf153be1ec864b0f2618d429887070ce62244415884d0a1a2ae60b28420956f2adc55d825515714b9605780ad226d04c609681311e594b162eb864696830e649624b3595722d0419d8b3496db094c5b64b6f96de4b92a75d0ed1d4a0ffc87d53e7a2fe0f4c8cf5127a7ce449c8c283c32319362658f8255167d18ae3158d88806f052401b549f8dda527a96fc2df25bd4f2632793c899531bb4654545f8b8e35629f8c71928bd155638a8554a4431bd49104df58bea37d21a9c35327e144660fc91189a4b15cc6924869815e21a2a66d0cf218a0f1c8634e03808e380aa64d03f03ce3f2272cc5ef1cb1530e2158c9a8bcb19f42f2503783d240da962c5ed0b713b5e9628ed7081210441fb8ecea97f52fca61840908223adaa61cebb082e45faa5fd1a1230e102c761549587ee45f2a47c415080e3aeaa37c6ff0e024442a28c0a50d1d511e007801700ad2796a2389e511e5511ea2388eb09da2772a23c4ff29fd50fe20383f521cd50c628981229dd302941184ed79dae0fe420591f49daf3b5c1f98ee8a3cf50c48f383cd23f550c61e983c524294de69ba9378a853004400c8056a80f011c64d5339878a0f4c1e7921485b70b6c99c849927db120c7cb53e587e643529d8c1b529061b3a617c44d089610fc61753898bda10bc3f6532f808a4cba7fbc1790a3d3b8e1fd8ee29d033fdc7405027a04e3c62748ce911d0607a476a536da6da437a645c40f082a43a20c2cc8b089e06129bccfc5220a07a481d536d9f7e07a481c4b7f84a22dd25b7cb6f04a2095c5bf53098c3e4c2445846778f3e4db433b52e5a5ca2cea95fca3314520954511437da57e0df2437c79f10de15fa6c4c5ef1b11198e2f6842b0cc54d269c592bfa6f24afa7fbcff507fe3fda99ed33d0fb94d160d782288b931724817532f8bde077298ed02307fa405a813c48d204d1b3634f86cc806f00dc2549348a5eb1a7436645e58bca4b625b7cc1304a62dba972cb5704aa2c725acc44b089a27d25a7cb5909d213ec5a74a31946213ec27e8a3494634fb45184bf197e24834242920097e3120c24b924c8f0f06c43c346b78d6e2fc2961c7c10365439687290f5078a43b2872c3cd07a6439295ec3f70812439a94fd29f257a43b41e190f4a53f43a487983c7220946f622691bc95ef113421f8af6a24f4f9c1e883cb22f5284694f82f1142103ee3c085ed01f654ba3cec19311d50d161a2912705e2298a1b0c3610f3937a66f48abf28622a4a4bec9851386245c4cd89ed0dca14cc42e437d8f420df21b0c36105e225f295fc7a10ced4af61e583d121c9473e5f382d7155546f62258c128a43148447948d785e20b6446b51b7a37a101c1fa91b6a37b473c1f991bca573084403f822aa557083c08a834f06553cc62988f30917f1c2408488bea54701dc1134bf9a63a2fe445fc8bf0e614a7e56f82d7143d49f60c9818f143d49ae05292a8a4ab116c9d451f1873a004c1cb802123db038425d51779a5a4a8c33a513da7d21592893c34517d140a608d95208253178c094479d8f3a23da770c33f1dc24bf254dc5d51535209e1ff9190903718a421383e88feb1fd4673436386c61b9416982610eda206c4138ef999ce058e0b1831091873be48f888c3083210548fa4f998a9e4dc2798c797066a3514961946a9e27340461d4ee18a8e4952738c1af044d394e94c820c839300fc0e44bc58a8a2f12727c81f28151fd63fa88149c3f18d4a354e11a99a19d26f7c33706722bd26dcd16d22ee0ff48b8413b819a04ea6c8c067045133e614e8f8e995f0634211c0cd084532568cf86fb234532163108c798c8a16e23c3c5fd004501363c48787009a4d140f04c4f8f464afa5f8c0c308f52dee01f927c96cf1dec3b992bc831308d40c44a898cfa544a521cbc3010d222e25f84c308ca159238dc6531702139c5be465389fe13b45bd416d817212e2078c0f1274a05b4042877319d6014c07886551936509c329950111161dcc675868126a9194e02986551936194432980fd0e36290a445d4a1111505b607893a502d91f463bd878128511c6e50c80a70cfe028405287890f0e062c3e88231063654720b6c0f102da1dcca3780530caa326c32886530e362864a138a438f0253aca5f4a198c161904347471b8ee651bc38d868129de509a38dc67f014a545405380a100aa1e042d1871b0fa228649729541147528662d081f92a822b1a0b6cb6702d9284650982d914211c6e118807f0146027c6dc436192fa0b6446c416d81e205b41b086550ee6192438d92e30c36)) (q (ReplayFast.packedGroup 6 0x22763c0945d0cb211fc1db934d113a17641d68011168122761db889d0f8e158a35ec24f076e15ac21e8843087235d41da83b708fe51fc35e843d255218cc2b7856d087a113494d8c5a913b15bc2b6843d255227aa35ec39b076e1af42ea862508ed1af623f8deb0932120c67493231c8d11be1cd85d51139093e23f83b70ad615b421e846f108610e41cd83e3076a30e41d28c590d7a35d42dc8bdf035a093c1d08d3f1a464f144a582351aad4f16a4985849aeb20e43558d7498b311bc61c83b7081231626bac6a70306135262cc47f074a15ac637883908fe1b6a35ecdeb09061244723850f1ca111be61c83b7087a1af4355878128ba196432e846f0b7130e61db8c1d8bb21f1e2e88c268d7b1e0461584d5085e141a237c43d255219545ac43e788de13521dbc3b7087a4aa421e83e7076e1af43b88c390f8e1eac1ea95690ae6316460e9591199b36949334c1d889a307262cc43d07ce0edc35e8771278a30e62a593e9184705c42c347c78d7a0edc1f387c718460ea41d2854b08ca12f2611c43d0f8e0f9c35e877128ba30941db87ab184530962d485ad076a516a611c60d184d1af61db83e70f8e55a42b98571087a1af461287730f561e9c6118c5918ae18d40d084370b0e143ca52854b199a391a612c43d25520eda35ec3b707ce1f1cab485730ae210f4aca8c390d7a549c2c292950a9a05cc6128d751085549eab48c390d7a56541db83e70f8e15cc2b887a7184a10dc6bacd752a4d30e61db83e7087a30e42a595978342161a61cc3b7087a15c495487ab089a30e2acac3b7087a1dcc9544d7588fe0eb401d84931aea143c24d848519b5564e08d8022ab1f124c6ba5527892e124c2428de10a1e376a403c00d100d0ede3e383b72902499a1dbc3b70f8e17a4a9343b7876e1fb2a2dc563086610e41f181812ab616e2933c3c9079e372a1dbd427076e0f9c2328de891d717a4a5643b7876e509a283c1790302141c29143b787ce10f461583b70f021dec217945b09a90ede21e8c2b076a0e641f387c70ada499c0c08843076e145438c801111d64a1425c84f713a10ede3e383b72a4f520461343b7887a30ac93384cf07ce060442183e501ee0edc1da83992a4e008c3e3856b03061e34a4087c70c1a1a0cac4c3cf2b29549e2b694c991d614044fc5267887a30ac1da839907ce1f1c26a87790dda313442183e30b7200449428c27087a30ac3e384d507ce0f8c1cc856d185a27e42b6850111d531360bd84310a450f9e1f38c289857134c26881810f0210e2614c56f0ada31742808aa487cf0f9c60dc5710ade3f1c3d5844d18990f9e60d843d07ce13540b892950f561dcc0c087c7290230a260dc43d0ee24aa223bd4c90b71119e3d3952687cf11dc1f38467087a306c3b987ab0342161c2528c298f8e15cc2b7843d184e18342f48439089a30a2613c3d5184d306e7e383e688ef10f4ab483e708ce15ac95481a10ee61ddc3d385872846306c2b3847708f610dc21c85af0996499c0c54c27879e3792233c43d02e64a543d58466983715cc2b78c2b1835119e22685730ade025c61443e78ae615bc2b68c27012e563c2b7856d0ae2312cac48573184e0ed41db89eb073a1f1cab4843d1086119c2dc862507ce564c61f846900460f3ca4095959bd610440188c8cab2711fc1d09323074a126c66344678ade15b462e856f0ada15c4625846709ea30faac8c4971bc9563e2b7856d0ae2312c4f58573184e0e743e3856308ce30fcac6c4f7154956262b6856f0ae6309c21e958d2b1210e2ac6c56d0ade15cc04b8c26ab17025c42155898caa5602ac3c17b0a45496e21984350ef6496a9acc51b0a3a1dec9ac53c58f8e0e926a3c121278930ae2b9856f18551f463e884328e331c6438e85b88913172c2448729053e4bd2697cd471a5e08d46b55585812e10e2ac1c03b075930862b985710ada30842268d2718a131c62b585e90be231c43c65581889a316aabfd4730c1a17a421c557d80e20fbaabdc781085e1362616c5e70dda16e2615cc2b0d7a30b2ab7c4931bc135d624d8ce0913b18942dc485590aa2272672c5730ade018430f83e08f8f55a4ab785d30bae1f1c1ea8e5696e733bc6ba47c78ba616ec1ea8d1314b21f1c72184a5081a39323e3c47f0d3a1034ab98e4d10ae214425987c7112a339401582a3015e2dcaabcc54f198555de2549322aaeb12a401655738ade15c434e845eaadf0f3cab783d51bc955c60518b54aadf16942d1859f0b3a173c1e78c6f1bd610441fb8c8d1ba201a496792c10792372c0188431008e52b4011928101460fc2ab6c069004554160519504aad7019c011406380c601a44215569aad20f3c6f8556987aa528c72e55678172008aab2c5d70751558e259950684cf1a9413343858f520e12044c5cd011155863cf857ea61306a498452db832e4b6aaafd4d310850ad63708781056a06f412653c18c7a4f023d9c0730f654a5e22b8095252e5576028955ca4bb49740f05555aaaa0a8c1468f3eaabb17d41de555b8de2135aaacca51010d5556786828f1fa552162d3859f0c254fce358827494a31404528510d8b965212360d10d13b2282c3608976a21b44344eb86bf12c5443635e93f281334a4404c83ec9d47443487c84051d45554635986af0f19551e376878d0d66136204cc09910fd5506a51920caa7f) (ReplayFast.packedGroup 6 0x199e2e9935e8b2b50240a74591884a36922c7c5cb05321b1c0db4507a51e123e01980e688c73e5424c848724010f7663c8750826304c4732812f1d310d8e11a815c85a7172c1ee92f4854b113cab041e9815e123c0e3c69d08c505ae0b58f4b09163d1a0b5c4a3091a45820b1c5d72949057602d810c8237046c062410d821a16442c781c7041504360db810d0fbe16543f8820a821b33540db40d585a6098437287090f221afc283880d114622cc15382a50e061cbc39684950b7a05744118d3b06220434302802b036e1f9c3e2850101a9057635f87090f220984169850711661cb4319872f0a4a1b9445187030bee2034152816302ba22dc154881705624b7c67381e902d60d8c324866709f61a2c3538a7d0ad62aaa353c1bd0bee12dc9aa468b8d1612dc514468b96ae2cec2b5c7ad0d190576169826102b9141e409881f1df1136e6fa809d2ab912ae5138692885f12c4a3f43b78f4e15342c2411f823e564a127c0312ad904d609a8c39290105861aa93f4826b04d46668c26826b30e412787710956517421e842f02c204d43b98c25076e2d642dc83e32b150ede21e824f0ee212aca2e8161184a10bc09a87730ede0edc2b684db08ca141c1f18c2089b71e9436a44ab8ae215b4217824f089a31443d284ab026a1b5c1db44ab885e05841db85710ada17642ea8c59095612d42a98bc126462c0c0668a9c895710bc2b8856d09b630da217c161049e1e9c3d5876f076e10f4217854b26ba161c1f1816f0f92147c2558c58885f093c3d393c482c3093c3b883b70ade10f42b5816105961a9c3d587af0e7e306c345842f184e48840fe86148e7f093c35387a7026a0edc61c86d48d7b4a9c35b92a08d4f15b42b7856b02c22a942b6856f05d62f1a1dac19f070505862b586bd076a093c2b781610ada56043d287ad18be1a9c60846bd876e1ae43b5876107aa1c0a353c8ad106e51dc5e343b59836093c3d387ab026a1dc41db843d18721b543459267184e0ed4306468b895612c461184d48ad715ac2b7856d18b915ae127856f0f561134630442f885e0bc416c8a60885f29ec16f8bd8826b10bc09a8c1b049e10bc3d583b70d5616842d48771087a135430681710b0e15aca3f8c268ad716a42d0860d076e12c4613442f8ada04d42b7843d049e1dcc1db86ab0ae2312c2d7809710864b043b8843d02cf528426a4135876e1aac127876f0ee215c42b6813528aa147c662816f02f2059c21784d5186e2c0c2a18e3f090e120c67083ab1bc110be127843d0ede0edc35581350a3e05bc2c34167887a161c1db86d10d5a1dc42b8856d293e31545818bc117ee151c1a18d931b8609841ae8be507020b1209ac43d049e1dbc3b983b70d56141c1f286ad0b6e16d42d785250e7e10bc2a584b10aa604d4a4f9281076e1cfc3bb876f0ee215acac487c9254a309a09ac76702ce05842b8856d18aa2c0c5e08c5306864c3c45e87d3026e04d42058d83051633f2283c433189a210a217c24f076e1cfc36c424f876e10f47e3868b049e1aac353842f1852141c26a442f876e093c355868b0ad610f46ba842f1855093e61c843d0d16093c3e38fc70ad615b4a6486bc8f8f0e741cd83990fa11af62b18c2528b61c642dc83e31086061c8e7878c849f1af43458fc7049e0edc2b7856b0ada10f44f68c3f13d6129c2588c2b076a309c61c85630b721f1c3bc87852a424a6c237958a8f8f13540c08183108618b43c646bd9f8e30a43458fc7049e0edc2b6843d0d7a4d6492d839d0d5611941da89d12b160edc32c8b41113a1f1a35ec09707c61a2c7e383b70ada10f435e8c5b0d521c5460e81af035a2d644fe936712964c3448a85471a5d30761cd83b7183a16e262dc56b076e1a2c637843d0d7a0f8c1cd8c7118da316c2dc4c6d9f8e093c2b680110b4a31b2638c56b076e1a2c637843d0d7a3f1c127856d0baa11bc0088c6d93a24a146364c6f8d56147c0bc817d2af620e2636c68b076e15ac232851f02f205f4abd88390f8e1a2c21e86bd07c60e6c7e3856d184353242dc468b9f8e093c1db856f0ad615c42b6843d1896277c4ee8c37255a1a2c62a86d10e2a1b4c2b1935b07c616e461084390be231c43c683d1297631ba610c56d0ae23f1c4ef89dd049e30dc1db868b18aa1b4c368856f189610f495687150ac64d6c2188c208d173f1c2b685712a4e093c7e3856d0ae230dc2b78c4b076e10f46368b030caa1a2c9f88c0a8f87519c01580ad0f8531b61db8fc70e4619540928c6d087a1a2c36b52ad849e3f1c2b68571186e15bc62585510aa6315458192ad06862f02956c3b71f8e093c2b68571186e15bc62585510aa655a432a8c6d16063154258852513ba1ae43b3816702c21d8421e872f117a1f4c09b840b08220fe469392ad1bd637442f4846e98db15c42b68b0318aa15bc625856b0d4e20e45e092b706d20d0c1ae8c6caad33f1c2b8856d2a4f113462854938d521aac66253c58db20eda991c3b719d210442048c7724b2331a966c1210e3e0ca209dc2e30275093e127847f076e51fc93388eb184d1a2e2ea85d10d15093e04b824ea39f1de42648c4c9a47473c6094c5b8bb2316662c8de1081239425e2c545259a2f1262cc407081a37aa44ec5d9075a00442dc46bd8cba0ed421c424f876e15bc2b6843d049e1af43c0889d0d5613540b892952b19))) (q (q (ReplayFast.packedGroup 6 0x1dcc67592ab150229cc57682570aaa0cd4384857f146a4b6c435886d10ea0b2c40f889b106e4bfc0438a830506474c101830e9683195c3308aad1682495450f4b418cc22a3432b8ab108921e7c0c8857f10d621d440f88371677195c55887810c362a040438257067a554c9398a350596072c8e982c30406083c12f8a73164b042418645558cae2ac412b8a35155a1984546844906e215546cf81cb010e4c0492a8c4f143d14e65568661151a195c55884490c922bb45e59349155a18cc32b8ab10c6a14e455a4555955a08442aa853b156915563308aad0a721f7429e94c50aaa287a29cc77b0ee6149447b88f308ba1d54a30835b152e14e450f43df955a06f40e58a6704c20cc457687a324e20f7c1bc87631062205c1584a998bf62a0412b9369156105860cd816095070dc4043930128ed29ee2618d03097d29ae07e86f5254e0b240e5830294bf2ad42a38a1e945b00ccab3452b889e14aa50aca151a422aaa50ac441190127463cb810b0a6a20a2460c303058d14362bf8bb50a1921e63b183108a130d5c1c240d593a228540cf8a970c362a6453d80d507060e2c6a0832f15262a54a128cd281ab21e430d8a99152e274450a82f7149e297c1a180d514d60d24284823d152921e643c8a970c362a643c88a7b145a230454a87ad047a36cc19783490596293ca1282ff14d61c2498788b9114e18145418702918328b443c8a3d152e18041298b2515260e2c4608a4e964b21e451e864d0c362a6453d89d1142a2a3e2278678918328b443c8a3d04a62a5c326861b15321e4453d89d1142a548c1a186d905fe438c6bd834914d62304541c6e10dc638245474879952e186c54c879114f621e410189d1142a02545e78d9f10fe17ec52794251506192453583430ae603544608a5f0dc62a3c552d55d1a012a761478fcc95231e4c70f424b808a092a530c7ad1b6521e643c832f0c362a6453d89d1142a0d245358a4f2a662a5a43cca61147a186c54c8879033e274450a823d152a0e0c54b82f7149e1b64a128a2d0686094c8714a618c362a6453d89d1142a293c1a18a97284a54e42fd8a6a90f321e430d8a9890f3274450a8a61152a21e419d850914d521e65308a95153a29ec3c985091c3e29aa284c34925de2a4c54b89d1142a142443593c28a130d249778a930ada17ec51e864d033e0e2452f86e50f261c8c1b289d110f21c1c54885690a112a764e88a15117a22cc438881f0cea29ac1a492ef27862a4a53dc9d10a8e2852530c23d065e297c1a48a6b149e035454b49d1952e066c1aa93f525d22a6497180850ede0e0c4e882f7149e297c45b8a6b022a4994a09814f042e49d42d0943693a3066c1aa93f5152a274451e92e9145a094c54a8a2d0c02021454c86d9284a4444456823093a3066c1aa838325c61dcc9fa8a9525d22a6404a85fb049a293c36c942514d607e419c8a2d0c2a18048f148b78672035235bc6b71dfe3b642048ef284cf02c413348278b8606d235bc6b70816105c92446b7a41a10448ff468b8d16102c20b92448d17482420891fa8b931e0499782c6886f18941f742fb85f63adc75d83f31d710bee17d917f07f245f217dc40b104d06e62d685a50c19059eabc8cc30ab2067494a877102ce1a2c3bb858d274a1ff42ba93a9086e17240dc8085294106e652c945d09aa135c35b804703720304a7e94088373135c023808528ba04940a7818b16aa0d3c0488da50db21a9c01180ab116e52dc17d8ed51db23a0c7488e6b0b86555424d81b8916f4a9caa58e0885f752dc9aa82fb260239fc7628e8f1cce3a5c75581e516491a9e3e895148b930214abc8cc3033a4a543b881670d161ddc2ba8141294213542e485b72aed1726a2e84d5031602e404944379986172445b8cc30d4e15643fe819d086e1b640429579252a1dc43458a5914c2528426a86b7079e2f0a353c5c9198615643fe819d086e1b640429579252a1dc40b3868b14b222dc35395572942135426b86b71b4a2f0c1e886ea916f02140a582308d4f517439f81b10d6e380c26a92a10b2a03dc1a782728b93330c2ac87fd033a10dc36c80852af24a543b881670d162964a2e93a50fa21a9c2e493d71b4a528405484d501261adc05c86eb17860f4439fd555227e0a2c7bc45c9aaf2330c2ac8a5927ae2e1c2e483cf07fe405a2e4d007170e0fe48024437aaf2330c2ac819d252a1dc43458a590ee64e943fe89d114f6538c2e485bb0b9a172c2e194a50c8e482c21b85af1b4a4d322e4c7fd274a330c53d87d113a20214abc8559033a4a543b881670d162964a2e8125116e016402e805b250250f426a80472812008c05c873f029e0884853840b214917062e085c893a3274453dc0852af2330c2ac819d14b21cfc76b4a61a00e29ec1ea8a61201129ee1e4900294c3011caab87ee93a34e944e883d3079e0f14810900f13d717a4a9749d1998615640b3933f274a1ff40ce94e3252a1dc4345900d010a555ca5084d71b4a524480448b7804e06ec3e0c7c100f522b62e7889d0c8d137e45684df09f22a8a456cc3d09da2a6244ec5a70b3e183a406c5ad0b4a183a3e8c5b30b4a191a3e3c5b10b46191a3b5c59d077d1cfeaab8bbd07d51b1e2d3859f0c19059e0409557033a55e46618559252a1dc4040868b0d4e003c3f685a908f6059a353d4a109ad1a2e66185591875) (ReplayFast.packedGroup 6 0x5cc558815b0346035c3d487a71502095c51a8095277209340b4887e81af0dbc0d1815b0e220ac40b98ab1012a093443f820301ae0d343a8830f146a10843c6817715024ee410f8a730152021c0d083de88432a842ba8e44869b06f42d081c1057b07f490140d78346025412681bd06de056c38882b1154216842d481730c1a07043a882bd0af629b454683af01ad0af60ad817315620c3c51a87110346025412685a90b42183415e8a6710fe080c1b7878d0d6205dc54093b914e6021c98083df04c2115488c4177865e068c04a887f040609340ad92e91b660d3450f808714e604240bb430f84ae0d5c54041c1838220e215ec1a306de072c3778a350f1a180c53642b18af24fea0bbc2cb037a1b8415e8a6704c20c34a2482b082e7056c187835702e605dc9fa430f810e0c3c51a815b0e1a10f43d286432686068c540830305c2041c99a936708ae2ab42f582130132184c62785d3143e02149314173810e0c3c51a8a9914e6056c3d2864303460dbc9d292e906ae14245568a1f27ea0bfc19b8173049a21fc15e82030f1a1c54553823100ee185a1e0c5a90b42184a187c30f274a2ab2187c15b0f4a190c9a181a30afa0254126887f276607ec1018a730a12021c1ef8a8082d3080c53983df010d056e0b48aad08962ad40b48aad0a76056c54083c115da1e542bf92db10d621b440f889b0346025443f8203277229cc384830f0e5e0a0c04343c183460cd49dc8a7286ef509ca4f8de886bf19d40849177104a10f43e980a9062701dc6ae42dd88ae4a420adcab502d20ddc0ad870905b9056e55a8aad0346025443f8203010e09340cf836f277229cc19c815b143e14fc6968675021210f441280a90fa601dc1af415b810e0ce40cf879502c20d54675930d010a2ac41c18775087a07e429d82ff2ac20aec0ad818b0626045c40f8aa711664f649db4377810e068c04a824d033e2ad41b7886b103e0ddc50f842127720d546758a7307061dd419c83c103f2375a210c7050e121b9a1bbc86b103e068c04a887f04062ad433a82dd8bf629ca13dc6b104f505a62ba8ab503460dbc47b88f3012a068443f8203020e2ac41bb92ef1502095c51a93b9042229cc19a82dd010a05a21bbcab506ee2a043cb832f0346025443f8203049a06841b788f711e6095c51a81cd03964ee4108821f14ce29ccaab8709151a015432582dd25aa021c7d28aa085bb0b7455a4377a74a2ac419781a3012a21fc1018ab506920d5453982dd943e297c33a92771521068e32486610cae2a345588421155a0b7419783771502068c043834906ae0d545398ab5143e1c243c9844314be18d439888b31176207c4468d3b0ce6098453391dd0c0628d21bbc2dd06ee2ad41ad852724fa287c2108aad06ee2ad404381a105ba1dcc1a88a730a1a231c54b4527a4fa287c1bb8ab505ba0cbc32b8ab10f9e4b4440f882f16764e2a286c54325e10dde16e832f0cae2ac43308a8d0c9218d4221850d146a095c1bb82e1010d1436293850d143d149e32b8ab108422ab43308a8d0c6a1dec3b992ab14e63e64293450d85ba0cbc32b8ab10cc22a342108aad17262a9c39181a1012a196c3bd88f711e6014c02a811f0a1a29cc107832d048e1e1c0e592b91b7614e62d086468a1b0494391837119660b7632b8ab10cc22a342868a810f420b7455a8539143e49f41a085550a8e2e4c5538cd914e6510ca3580771166207ca0582268aab195c55882dd0c6a2ad229cc661151a195c5588421155a143454082dd156a1dec9558a730c6a02145eb85279e622a9a16ec50d150210845568661151a1dec3b988f711e60b742ad87fd0eaa1d4ca3085d5152e4c1ca4986ad06a6021c5398331154e206c297940285bb14342108aad0cc22a3432d8a1f05ba15342ab8aa707d22a5c1ec8527010e03940698f608a4f23d454042dd8a1a287c32f877b0ee623dc47987550ea63214a3086ad152e150c16e808701ca4c940698f648a1b10849778aac8843108455a85270a761432293c421156a155432b8ab10cc22a34224857d0ee60cbc29c8a81069233ac53986e9143d143632b8ab10cc22a34224879f0ee614342bf8875106e2ccc2938a809667108455a85550cae2ac43bd938b1a620cd450f86e7a55629ca293c77325c514360c88197143e4d0454044218aaa195c5588661151a11243248b330a4e10843198677032e4b7454044218dce287c2938b330cae2ac43308a8d08921e7c3b9864925922a9c0af8d3714e5057e1ec870f021e3514286886102be212c210452796661b9c50f877b0ee623dc47985250eaa1d4c2ea9461260e2a5ca498527154d2cce3738a1f0aaa15f419783590a722a02373c1910aaa195c5588661151a11243cf853d0afe21d441b86e715024e2c47ac33d010d1b9e32b8ab10cc22a3422481910f3e14f42bf886d25a2155432486770c6623dc47985fb14e62d9ca308a9725e2021a2aac57d0dce2ad45a0855515024ba429e8a1e8dcf2d5c50f86571562198454684490dce28d454c8a730dd3397c04346e78cae2ac43308a8d08922d5c50f8bb51b3e34b443a883710da226c968886b03221e7c2b98649046623d40e58a670dce29cc2fd8a8315011b9e40f853f0e12042433a833b28ea51ac86e8d5d0dce1ba45994bb58406083c8bb8a7296af195c5588661151a11243cf857d0ef6)) (q (ReplayFast.packedGroup 6 0x1f3c7d581ed20111f3e0f981e520d11ef63de81f303ca41c23ded01903da3eb23d4c1ed1d111e1e04b809107d91dd68cf83f3232d1d4639f8fa703da3fba39fc1f320a91c46355846e8dd3195c07846e79b2208c2358c0d514ed1ab63b887810d25196e32182288bbf121c434457b8e8e1f22296c0950499145e04b865508ae210a1d4c1910a5a15fa1cac44329dd069e37a93d082e743041458f3880971cfc806403d894e15ea016c03d082e42ec0d39043005a012c6778fd2809700b420b8411007a44d420291330fbe1fc40b9908f2962012a0d3c02d080a105c01e91330822069c89a41dd87de016c3ec41a78352012e1e69130805b00f420b84052266104489a804b208644ec05085eb0c6601dc0fe802d002a01cc0ee865b10fd00b60d38417007a44ec0168f3f0096410c2029133082244d40fe8419227202842f5802529ba36140ee805b0a1e145c89b83952526029c0c54395a1763cfc88b8fd30b8e07c414b880a83531094aae41a7807a105c02580452085016e3d98bcf07d5012e01e8417005a3cfc0128411226a106489c84052266069c0d4806d085204341f692910a1e169c84792e5226e012c02d8395226200fc3de87f70dd106a620b803d035244c401f83a90bbe423c2029133083244e431880731a0644dc20e85e321763f4c0f2945f0fbe1ed426383b28bbf105c208803d226a101489983a9084e10740d49131007e178c1c881a7005a3cfc012913b29ba361420c913900b61ab434490bb02e61fdc41f87bd076602ac97284c50a1e177a356c417007a06a4898913b217605cc11a87f3251220840f186148bbf554423e43a9882e00f40d49131007a105c20291332522423c02d803f0722069c0168f3f004a44ec20c9139217605cc11a87f70fe61ef494492e51042143c0f1948507d106a601e84172276104489a94dd1b0a106489c8405226610943f78015009e0fac28b818b0b061ab2016c417007a44ec2089135080a44cc2ef86b10dce00b489884250fde00541f5410d80da10a41f5402d807a105c35890430832105c01e9139082244d4a6e8d85080a44cc1d485810dce206c0169137098e1ecc84781a907d2169c2cf810c835300fc2f18417007a10741d981a910811ba60b990ba8dcf00f420b841922720ea42a780e48d630ea46f446ad882e104401e9135080a44cc948845b211e199485d823502e61fcc400825b03ca3f4a33ac5a90b421832016d5510059177e20b803d0bbe44ea32fc5150fe9196e6d7822a895318c411543a9882e104401e9135083244e4202913308fe12d4254913f226e171434e85912262131c85d83a90bbe410a1d4c5e3072a101420b803d22660ea420e92911746423a2efc033008a07f402b43a9880a105c01e91330bc600fc1d98841107a1fe43dd817308be423c28287b2821b00f420b84052266104489a859122624a4484790bb0c26016c0f181fd20863f4c01f8235004e04320d4d0bb0ff205ca01ec419007a06a452c83a929463d221d4c3a90966174c8b141a9879a00f42088405083206a42ef807922ae558c7a245df9e82558c8a141a9a29a558c7a1407984121094942800b001a532c1de403d8822101401e800d035201e494285d3228a4564104914e80f31064202841114b200f400681a900f211fc01280c7250a176432f865b041245747ec8bc30bbd196e23f865b1faa2ec42ef465f804a1ba47eb45df8df61a748864079a50a01e4252914122aa08248a5407980f2455a0d4c1a90cea296432f84a5007a003423f802505460f34356869d0b3722d4280910c835319d42e28a590cbe12941c8803d08fe10147ed8fd7015e1a74263807308c23ed43dd94a3035218742cd85df1fbd1ab6943915e8ceb296432f84b129460f348b4465f883252042e983cd22c5196e8a184b1228d0a1e21283bc807b31fca408411080a17642e9803d22a645748b482090dcd00f652c85d30822101420c803d0cb60a1c2529163079a01e2143c5d32296457c104867480f345341049142807b0e5c52c83a30b4a197c011803d0ba611fc208840500f23f5c7ec82090d6101e60578395004a0694151888f050e01e43ef465f94b2174c2ec859d08fe009420284190cbe1ab48a58fd7229e1ba68a9869d0df60a8c88646ad802e02ac06383ef0a0a046c07b83bf0d621ab48b486e7879a451a358cfdf079a3f52356c88f0fbe21440e3915f0ceb0f348a0465f894a11b41f7914c8cb7455c8a48d0322a915ee35585558a1e11ea293c28d053e0a8c79e450d8a1a0a2c14e912e8a1b3dac1428f4a884303bc3eb92de87bf151c973830f0c661f3c727822886fb0ccc9c7434d85ae09541be430f82120cec09b430d8a6a404a0e7ce53254d068e0068031275905de97c86d682e708d4684416995b22bac6f78ae282b7173c342864681af05a40d1815b25ba2a049dc8a7301ae0cc404340d7834605cc558815b25ba2a049dc8a7311e623dc06b8645012a21fc313824d04ae28d40e785b90396299c101836f010e0bf498083df04c2367488a87a70d61035e06b81731562056c0d18095049a05a496e8a8104ae28d40e593b914ce29cc118808705fa4c0413a8085173e098488a416982b6186c0d18095049a056c0b98ab1061e28d40e58a67065e21fc1018a810f424ee41ad8a73010e4c0450f826125fa0424a06830c81af) (q (ReplayFast.packedGroup 6 0x17ec0b5899f09fe236a0b5c1910b6a168c36b819f012a02741cb839d02120d7c4e58a0b11f6281c224816b019a130499544df920625dc4ae896906760d7a1d8c013004203842da85fb04f20ec4043891d11ee033404385b50b461b5c1cb804b264e16d42d186d7073a1b049f689d687630cbc009802101c22bac485816b122213e4467416b8d8216d42d186d70bf605ac4ca84f911b505ae2da80210bf609e40b583b1170a23ea1d8c109031a03347a5826112fe263c38487910aed05ae2da80210bf609e404e823307320e74106816b09be063408487090f2215dc27689cc82d70e5c0258399176216d42d185b1071a16ac1cd839d11f6238406a88e50a8a034c0b59027076254e47cb8f850d4a1734984490b8b6a168c36b80130042038499349079216248445b890695d716d42d186d70026008407085fb120625dc4ae88d50e121e440849327031a25dc3608bc512c5237e30d89bb072b1e9c0d085890aae05864d484f711bd057e0b0839502be0214575855b1375057e0b0839502be22244d9415f813a05844d383950c8626dc32593a9087a1e7c0af439597ba1f1c0b08be5135e26fc5ee89b7013a269c1cb8399073618d41ec839524220f1c8fa4be597ba4ea404e854f08b52f760b0810713750586042816106aa4ba43e3823097b3139447b4bd78ae623825e4c4fd11c12ea65d489fb0f3e280a5d4c7990f3627da5c2c8b711b12d962da85a3072e0e7436b84b886b3066c1ac93168d8740ac7ee82831fd915de06986c327f1057e04e89a7073a15dc69b89af132614a40af454f8a9e2d924ddc9b309f626ea5c1c33b28d5027633083990736027421d44ef89de13dc4764b65822e4e0a575c3970736230a3acc4ff13ad136e04e875883bb361c70241a98f7a29fc0d4892f28e2011c1cc8b852aba17d493c8b2301fa377c26d93c103ba145a386c34102d10f9e0b48aeb293907761f381dc89b71ef40d48b8509b624bc9d98047252e4c3438688af289623d25abd1a3204a0a448ed4a7f95964dfc5ae41a98c2a1ef402381a9170529ae7b48fff054647920d4c1a92aba011ca258b5686434dfc64d824c83531ef46448b8509b655745658e5924f22f3c59180fd09aa06a4190819f14d64ee494c432186de0c8430d8a6a86430c8494c41a994fe2e14565927901fa2c8caae80472896555c02b80351cb2136c3de836f19122ea40d480a70316230c5b285689753512caab8ddf108607749f48de896cb050c1184a7f970a011ca2587bd14fe5574aab8b6509fa13ec06b4b9f898637a253fc3990f7a2e140d684db0bea2b2c93c80fd1646135453f955d179e189c023944b2aae015c0198ddf1cb20dbc6448ba91a0649b40538b9f17831d0439b878c973f03f426a8569282a4a645cf8bbd810e2ed62808c068ad344f42b44ba987321ef45c281ad09b617d4565927901fa2c8c26a8a7f008e512c02b80350066130caae8ba3aaae37a253fc6ab0baa29fa5cfc6030dd52e4619d8e10970b1ef40238b83a6fe326c2964b41aaa211ea58fc6910d2617a49964b1d8f564dc257ecb23058d1ef66fa804715fa015ca258035163a15f45a0819f163e025c054842514621ea43de87ce963f2d0430d804700ae511ca258df519122d741de8c9b0b3a169c58f864704620d240d14b41963a15f45a08a3096cf115c3474b238be21bd4a564b1d808e50a4a258afd07322c745a08b57077a16742d48a3116ce4afc2808b2296cf11643d584aa96af555c5184b1d9bea2d9c58e8a30963f1eb45ab8db2963b37d45b38b1d008e015c01a944728962bf464487cf03ee094c58f8b5d19362d5c5b2d36315552d5e1b487ad047a0d245ab4b1f8f52067c5c14b1d808e015c01a944b15fa37d458f819f16ce2c743d487cf16ca2e0e04b80a9084a1ef61ff87bc96cb2e04302861b077a16a42ce8b8317022d9436b86bf205e07948424b6786d2511c023944b19121ebc977838b2aae0d245ae8c9b16af0bfc5c481a6963f2d0458f850114452d0657e8df5060607da59dc11d17092cce72a841719492ca63c38ed6866b0cd4a354b239b122d6a58cc09708ae02a257ecdf5008e185433385e91b4a5214996892f0c26115c93d87710f5a512c02b94a1046208ac0d1831506060b2416a94be95db105c1ff8e208ea31d44742802920091d46013802f1d9d18be317831d04391cfe1e994dc83ef1cfc0fb875095c7011ca0f47a995c607943d44ae39d2607cc73c492f8caa501a025d5550095188e3118b22924724bc49182551251188e59482551631188631086230f192b662ce94e695431bd4a294a9986ba089a53fd3070b72189c43f4321857e0c8250ecafd143a034c52b4a778c42189c9c24249a6fe54241244a6d8b3e536a061c1a701864a8252fc3fd232109269488248907f0b547158b50859b20fc16682d705a22ea247ac35d046119c61aa930a8cdf19bc3388de68cdf47ec337920891e7068405442cd94ae0b3453f48c7916e2fea45ad37f252121a61a18bf28cd719ac8ec483f972229941718bdc90173de42498f728ffb06bc0238399006255aa001c2350c3a2f24001820a8d171a2c77d868b0ffa3bba3fbc4090fed1ff634584091da9123e05c848e8ff31fe40f681f31f651fe681681e521051fde1fb91f28fe715a42b287ef8a1e12fa3ecd4210ad11f5e81485648f9f) (ReplayFast.packedGroup 6 0x13f428089fa88c70ec41ca8501119e1564471439593ae156448e41c9839215121b0c9e3139a16d401085a3072e004c1ce94d70e9627a43e3863508c507262da85a30b6216ac1b081c913ce0e5419785590a96244c4ed89e9072e0e6c9d289e30f8e2e4c76b8455138107261cb839d0e96072425f436186c213c44f4436186c2244c0af825f0e46279c2da85a3072e0e6c4b286d706861afc75691c30a9f0ffc8e844f193ce16d42d185b10b56155c1ca442186824f34449941686c31564187c4f113bd057e2da85a30b6216ac0af830f06c2244c2a285590842277a2a2c9cd0b6a168c2d885ab09ee2392279c63517e113862da85a30b6216ac2ae888909e50d86187836109d227ec27388f686c30d8426ec4eb09ba238a1b0c55909d6233a187c30f09d20c3c0af85b50b4616c42d58361072b277c27f88e486c316d42d185b10b560d844f48557139a13e44724361872e0e641cd8723274a278c3e38635197217fc9048d991dbd0c3e0af89e7061e23dc27089d6861f0c3c2a783610aae0e542bb430f86c20c3c2a283ff0d811c363ac88e289e727344ef84f311c91b061cb8399073a46ec26391b48a9f057c2a789df0cef13ac47645678c9a095422786768a9f057c27a454587320e7476384c71d9113d627884e717b113c62da85a30b6216ac210c4fd11c90e561a0833d12ed0c3e1cc839b073a471426391cc82bf0d84292839907360e74106945d09a61b843b887790f0203b40bc81710302148c21d830f09820acc40c8813105a108447b89f1138e13c448e818d021635544a9809d202a282c1ca89fb07b211040af44f187320e742698181073651743c0843b138e05e43bc852313e223dc37080ed09820acc40c887109be27ec2ac84f713ad137e27981950eb215745058441289d10861b08399073a0834a2e84d302e206041cd8781087605e43bc85230b6a008426f854509fe13c447488e111c61084467814f096a09dc27a88d48843149409284208a8b0d8426f945d07320e7410684d302e206041cd8781087605e43bc85230a4a23b44f689c309f2274c21085b500420e6c0a784b504ee25a427ac3d922a644ac14f8fd689bf51741cc839d09a605c41cd81790ef2148c0108013072a137c27a856701ce053a27ac5590a02233a1cac5570729137ea2e877107320e742698171252a10f4370820d061e03b426082b3102620b440c884d105606041cd8781087605e43bc85230a4a13d447488fb09be238227ac399073610ec1ce8523031a151427a854f202a15de97781068a9f272c6a589f28a8b027480a952d06664ecc4d144f592ae24fc4a484df87b24aca260c399073a083446c850113150c3e165830e82bf21c4415815e884311141cc839d09a606041cd945d0f0210ec0bc87790a46083427f8917130a27b44e1818d02160d9496f856f08422064047882b129a35149dc899a888b23dc27d88ec872b0e541d8c4f709ea23da1cac9d70a02238a1b0c525072e0e641cd839d065e0e541b083b1041a5174269877902f2072429184450e9612fc4bf89d711c6273c96f87591032274c3e988891222042c9e644458b6a168c1cb839d0dae12fc4bf89d711c6273c4ec86c125be1c1c3c8872f113620521d8c3950762273427588e2886716d42d185b10b5623944ed89e90e0e31d21f3d1531d6a0ffc89f43b18b6a168c0e483b1264d0d861b081c9829607221b0c3e7072a0d821f3c5b50b460ec63a586d6872b11fc010839700260e741ca94e505b50e5623f85b50b4634d21c3c17f0f190d86993896286bf0454192430f870e0d820f7c70d07cd0726010801301c10576013815c82d7178c0e4416183ee07ba083c1071375057e454875b0751041e0838395137d041e4dd8107121e057c2ac816082bf041c487872302be2c744db87c70c6a041c487854f135e14c41cd923107b211544d3415f820e243c2a789af0a62067439183990736162c5d58773136e1f1c21986352436269c920841f2461041e39181070f8e4e9439181070f8e0e64693816a820f0e64083816b02be349c4db416b936606443ca8547013a24ec1cd839d134e53cc2bf886b10da2124968889b1a964fdc4d78d4713260c3c2028b8282bf041c4d981910f2a151c0928723013a24ec1cb839907360e743268635089e0a94437886d11362e0c4c98d470aca486c1e39204820f0e641cd839d020e0cec4c98d4702be26bc2a3809d127610741ec92b310c2212ca8c8d4a820f041c9d289b6820f0e641cd810702bf269c22a8bee820f027449d86350c9a1e4c2a3839b073a2e4c22189af1a8e264c54888bd1176213444693c9079a19ca04ec15f11be05ac4b088df02be05ac04e89a7020e26cc222815f11be05ac487839d07360d7c6a389af021626fc383810713661e541a181910aee26a429a932b2722031c35c9326820f041c0af88df02d60e741cd835f1a8e26bc48789bf068602744d38b93136d0d7e0af88df02d6243c4df834306ba0d7c46f815f02d626fc1cb8399020e1f1c4db863523920f148e0435f82be237c0b58993137e243c04e89b329e6397a0b5c0950042004c1cc839d033e17ec07083b125de0e243b993850406137c0b5891d122e241c10684e5122505ae0cf83890ee64e1410185b50b461b5c3c792ef047a17ec1af816b13fe27ec78788ec86bf0d0c19b89a282d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69c4a184ed12a105be0b78357811a24dc499833706720d5c4aa4397835e186c11e83958fa208a20b7c93302de255435f895082df05bc1abd2e911fd05be49988d102de2554092801f00220334070839506ae3c2a1cac1b106ae149a159c87905650e36292853f096e252a0b7c9510d7e24ca046c1b1035e023447f893302de0d9606688d082ff06c4286900082df06c40d7808d06924ca4192816f02f605fc1ca895506ca23fc499834307190e561b480110d290e362db85a50dae3daa1b2c8ff12660d0c0d8801f0022234407080cd0a4e3c2a0afc12102bd0d86066893286b30d6424184871e9d0d667ab849923010196004809706da03f437a954f16aa551403280a886a706742ac815086971984a84430f89624cfa173c2e7287e43e41f990ea85cf43dc88183fb21d106ae146910c826304c479a419586762eb20afc1b1035e1c7c196413b82760cfc19e8b0082772efc1a08ad0821f3a7c873841721f9041e2e78646819f012c4c486ea816349a475f409d9b023bac8fb84051db102361a5835e80430b9c179808680272134415844307b22ae43af400980420e5c009839d001202341d8870d0976031c070839d00120e5c04683b10e1a12ec5b280cf07320e7410680090b6a00841cb801301ce09dc25c83530d7202741658359260102760468399073a033c2698171001251743b885890f020e6c0c0843b01621de428d80ed0dc2083408388f7131627c4043899f032a043c13082b3103220546aa880f12a60a9c198809c820f02341cc839d019e134c0b8800928ba1dc42c487810736060421d80b10ae61de428d80ed0dc2083427f879b11b223a446a88db06ca1c3c1308ce7102a205c407887b054e193c19881aa811b0e641ce80cf09a605c4004945d0ee21624076820d00420e5c00988ed13f6261427c82df011a12e425d86b9018e211c09d89ff01c225a41a9899b04c2339c40a880f054e0cc49748106827700241ce8397019e0e64269817128ba1dc42c488ed13f613e404684b90b6a168c60540e3a7d6208a067c0090b6a168c2d885ab09ea04ec47289df019e22245b28394819f0024010839700260e748f684f50276244c2d885ab0b4616d4472800900420e5c009839d139a038c0678f911ee612047b8413b801204ec8f884dc8277002433b888916ca1372058cbc91385002600480b102750026222800928ba1dc41cc839d09a605c4052929482770c3c09d809d128a041c292858d0f5e10f49d2861b25c6278c3e389e9065e0d243c986350c9a265c0af946b25da19ca09dc0090b6a168c2d885ab11ca04ec0a48361071a0e5627b89cc871b14942a9932712ca1ae4219436189c204ee1c689e902760d844ef413b922616c42d585a30b6a23940c9800900ee14943d1813a871b244c2d885ab0b4616d44728193001201dc2928797027704ec4b2436192ca00240108397073a22242ab89132932273419e93a501a60b6c1b083a11ebd0b6622d82b5812e10ea12fc3d523d10726118822b069208720d5c09d11a50026058800882bf0e5c1cc83d323d502c627484eb11ed02363ac89d280130e640e4945d0f020e6c1ce84d3030210ec0bc87790a4613041b280ed041a057c292838d072e02340588ba909de0ad4231818d035627ec4f889c71406113c1d483d910d61d4442d800883570634092839b073a148c12f838d072e13fc4f689c313ee042c1ec84430c961d44004897d10ca0ca43ea832f279a25a2058c08d0b6a168c1cb839d016206ac3e382d9119e23c447d85590c6a238c36a8bf085b30b64280839485b31f1c2da85a3072e0e7423f84f90daa282c2798a02835722242ab88cf09ee2442058c1c9011a057c12f84df09ee0b640e4815f04be023426f84f728ba1dc41cc839d09a605c494a80ed0982149405881ab031a10f41b2838d072e0e6c1ec87510012218442593f70a02282c4a98a0317260d0404e44df824a0e64a2e878107360e742698181087605e43bc852309820d94370852500420e5c00988f711d2238447887990c96217446d8329065e2e4c47d85570e96238c07182da811b4e9404642d98aae14044eb41ab87320e742698179073651743bc85230a0227c2058c39928ba1e041cd839d09a6060421d8501138d02360af81c905b204941cc945d0f020e6c1ce84d3030210ec0bc87790a4613041b280ed0a4a0e341cb856108fe118c0c6808d13f627c44e3844107b21d44004886110b6212c43593f70afe254c3d1809c811b03b41cb839b09fe27b44e183d90ea2023421e94a0811b06341b2838d0012217c4308817109650ec9fb81bd266a2532004c10b035622a4285876501625224692885701160234004446383560e341cb839b11da23dc47488e117ae1e6c0c8810b08820f641d4875110d6216c3df850b0116023405887b929110b6623184ef056b0e64a2e878107360e742698181087605e43bc852309820d9407686e10a4a137c47688cf11c623dc47488e117ae1e6c2ae844107b223ec3839457103221f432788d3013a0b6415a44df87320e74269817928ba1de4260825f0b6a168c1cb84df09fe245c4e9855d0dae25a425f826102960ca44cd44df873251743c0839b073a134c0c0843b02f21de4291820d13ae27ec48e89f1138e06542ae84df08820f64505886b10ea212441b93f712a62a0c04e4445888a) (ReplayFast.packedGroup 6 0x742d981af034208a486c83ed0eae1f4209cc06102720e5c0bfc16f1a2904e60478397027205360b7890c8273023c09c816f123d04e604781650f2e0534417889b027239c4042853b1229059604682511ce2021447e414d86f64e043ce41398f2e023c03081af02722d343984139835e1c241b08908811f01841cb808d024a3454047822d029a05940848991124e266418982510a7e20d4416882f0fa61fec44d81390eca08fc0df82af12f104e63cb808d036206bc1ca872f0c661ae411780770272031c0bf414d872e01840928d15011e08b400f8011029a209441a88bd062626444d887091a761e5429f872f064a257c14682ce864b0a3c4af4313811a06bc3cb818f1a6209447388229124e24b403b8633288105363e9839700c2049468a808f045a06bc0a689b1254635720a6c7d3036206bc1898d31105e226c0a689990a7e35741c98077018e08bc31987330d7205fe4ad852702fe3f420a6c7d3029a0c4e04682511ce20c4c496414d8a8e0532167c0e11e1508b69d2835e829b34c4417889b0f2e04240d78335045a20a2047c39700c2049468a89a1011e04241cb89bd1262023412881af059e05344fe42cf811e24c40468397137a09449d28109072e26f42d285b3035e28143d0882900ee191c117414d8f464a8c414408f821214940a6898d011e14f44fe408f872e26f404789c908aa06c40d6858702e20b243b88584811f063c498808d04a2023c21e9596811f0234047864f06ce06c40d693f71a4a213c076883706ae0b020a6c397137a24c40468251035a53d2030c06112620d944c681b1035e0c9408a891f011a06fc1cb89bd04a206b481c833d12e901860d881af064a04541cb82cf00c2243419f890080c302341cb81b1035e0c9408a82cf064e0d941cc81bf02be0d041a189ad0a6a0dd4113815f135a02340d68061296a0534837903d04a626d428b83d9134905362d285b30c8e4e942b2406182be0c140d885a5035a06bc7d99049206a42041ce90730c3e018497d814d0fe23c843ef9353040a41aa1cec0090b6e16942d985ad08ed0e664bd834112090c9e494834111f90b3e1cb808d064e0b3c0df83a8864f06c40d78325022a0c9c382836502be02344bd8981124a2414128818f0a6a0e72167c1ad06ca0e5c1d48399059e0be482643a9836206bc192811502be24a449588fd0f2e063c085439d93a208b49ee4399836206bc1928115120200240d681af03620c9408a817b064e1dec382815f072e02342db85a50b6616b41ba90630a8e41841ca89ad0c8e159423b905d07b226942298842872b09440c793dc86eb06bc5a64365836206b40d78327064a1de4970435f835e0e52116c63304590d5e1658374811b51140464311919a13fc48d42d191f213fc50442af836206b40d382ad8b6e16942d985ad13c90a9e0d881af217a0c1c844415386160ab415792c68267237427389aa81d311f425e408d811a24e40d7815311fe063c074813312aa1e5c1a08227021601dc4a3815f07be24da099c13301d20412085c1af0452089c3198077061903a60a9810b001204cc153894b08b2518c3d5815311fe16dc0d8801f0b4a16cc2d680110c86155c3a5854d2536250407483ad1266251c23b847b127a034c02583d91f0a122c7bf42a782660a9c0a988ff011a24e43d182d112aa0e7432189372a2a24cc0848077073225b2168c1530e46042e4aa88ff011a24cc1ae810b02be251a153c15311fe04cc292853d28c6252a0a9c133054e252c0a9852516390a9e0a9852502660a9c29d852912aa251c3d286430e2a1d52153c15306b614ec4aa4153862224dc0b7832f06b62554499870906ae20bc44d930f12a104ce1af88ff129e054c099839d126e0d6c153893305a2023449c833106ca156c4a5844f25b50d960d891df1ff60a3489642a782660d7c47f82a702a604cc1af88ff06b60d944a08529128e4e1c4a184e512a10d9629b852f1296251c3d3933686bf24cc1b28133073a0d7c49b439d836206bc1a8932886bf023449c8933067a063c4a787a107320de441a87d3266614f44a5808d127224cc19e818f129e1e841cc8379106a1f4c99981092a1601dc092801f0b4a00742d98011082a100caab83ed250a03847b6413382a6023449c895506be23fc1a0893306ae20d441687d3103e042c4a3815f126e0d7469d813302ff031c147817e8217023449c810b0a6a10844684133811a24e41a0818f021204cc03b8e708733023449c82e311a10d7e04286a682a7054c1af4361810a089a1afc5b70b4a1b5a1abc08d1272505c4684311836206bc1a7835e82a7253c18888ff06c20d443a489370212023449c81530f4223441ab80772a290e36227853d17950d8618888ff036206bc99489370212253c0a9808d12721e84113807711a20d5e0468939031e0d8409992d1105e0de4171893286230d6c0b74153811a24e40d881af065e4ca40a98936854f22244a5416f810a39c20a9c331126504160d7865a811b023430d8954811b0b441cc893506ae05bc04689370b6e06c42d287230e120e3447f819b06aa4fd44a787930c6a1cb445c88b31022207c4998261054e4aec8978311018e251c36e81050aa6054a1c6c38d12650b461cc893505a223421c6c8d1031a0e6449a808d126e0e3421142d185a224ca1cdc1ad20710e6646881b1035a)) (q (ReplayFast.packedGroup 6 0x183a293c5a90db514862598db68a3715d42bc94268017002c9b5450d80660382285c5cb051a1b3227cc5ff0c062af227ac2a3010d13862708bd0872f286419f83970d2218241c340cb8f4a032a279c53b25b513c61658a6105a913be6fa8d0089cf139c54684e51509139e2738cce891b02bc2468460886710cc07b84d289c32b4c29a8bc689bf39fc762828d1d5513761518f3a898342f4884828d1f8912ee8698fbd051a42da255cf391e520a3478244778532021a231c04f18e511661ab815088a70e4c0a844459bea49b4aae443389a23404376827683eb172c14c81f51ac2108ea4181b4884316b42d28612863f0c7c1ae40b5816a04f407040138a62192c00941cf839e557491043df8a9616240b893e887bb00ec05c84ad01cd0f662f695248013002463c43b1801228b2127c009049d0ea600483dc873b002438c439b801230b208fc009023d0e660048594872f002425543958012547a1c9c00928110e3600493ca870f00249e0437d801217e21bdc009181d044e004811286eb0024aa2426f801209ba1b3c0090ac50d960048b8c86c300246bb40938012024a1afc0091ae10d5e0048b2a868300249df433f8012289a10dc00904350cee00488c88673002496a433580121c4a199c00924fd0cc60049280864f002436f40238012008a192c0090b710ace418882d102e207c1594313848608aa185ca9d1f7506ae34f81aa86130d3c07042cf8ef61a4a157c17d070d04e62d0813883df0dc40f7401f803e248a0e0cd1f038102260178088826716dc09941058b6e0412153c02710e50a962e685c0847f04d466b423b826a359211cc1351ba908be09a8e34845b04d47184205826a36320e8c1351a8506fe09a8d06832f04d464c417f826a38ea0b7c1351c2905ae09a8e2c82cb04d471e415f826a37e20a9c0090466023499d414d867622fa09cc5a929f104de1b88a1082671bbc0e840f38ae203ca085c53b19a5041637788ca80c30cc46f7404d8bde013200cc2d71b9900460b78e71002200643d3926a803f02341288253136900763d393ee80230e5c00881b1035e0064994801d121a007c4c8401d802206c40d78019265200744848331120100760d881af00324ca40088333067a256a008c1af003201840858011120a0e5c32d897b011a04144c34011821606c40d7801926520044484801d072e264200ec1b1035e0064994808d003a2674082c255071900460d881ad026641040088309021606bc09c8229029a00643218e71072e01dc4868105136a04dc96982a4827306c40d68133208209841cd808d04aa00744b541338022042c0a68139011a08e411d856d00320d9c0d7830904c2054c32d8132829b065c0c88397121904ce3cf896a8217018400881b1035e0064994808d06ce06b44cc89151306042409c8229072e007431989b113ea327c0c787a10c9a095409a90390472054a030c011036206bc00c9329011a0e5c03089b11332245400e89f50c9a09543d0837d106e06c40d681a713ba15c40d7801926522664046836713f21b8c3b6830b027101861cb81b1035a069c00c93450c66190c0998397036206b40d38061021602341198a0104aa13944f0410b836206b40d3838d1be501860cb808d1232193412a8060820b14f44864061889e4d2200ec1050031004600c92dd003a006404681af002226c448a83330452421c321825513e9004600e8019035e39c411480770c86004448689b50212064429e82a510da4b4409b801f866e257a008c077011a0044199891904aa113c05282a68023006404685a5035e004484382551232185c29e89ef21421d1c2a890a313aa0eb424b909a803b06c40d78019265224244cc81b1035e00649948991032206c40d780192652023411486330c86267429e85668033018400c801f02de00740b28974803b16dc0d885a52955006600e8061003e2b340d782291ce206b469e81e3072e06c400c85ad0272042c0a6827f02be40e486a82ab040a1f7c3f5816b21ae0efc0d3817e82bf04e400e8061003e042c0a68acd035e08a473881ad1a7a0e5c0d885ad02be41640bf82c329a22c8c82f83c320b505fe46b852082bf09fc0f1808d036206b42d681af055608d484d82050fbe1fac402816b04ce427484f9037058225620a6c08d035a06bc1168fbe821702340d681af2a1a430a00fc01f0022042c4ba816f123e0cf407088f9019a05fa085ce71010a1e5c1658e7100ee05940a6818f021606fc4b3815f07be256a0dfc139035e08a404681b1035a06fc930828d045b3edc11a8fa8837f1e5c3198ee082ff02340d681af1e5a3c8c11a8f1a829b0594480808d0b6e16940d681af0dae053448d4165867e0d04480406180c20e5c4af89bd011a16dc2d281ad035e26e436b814d8d7e438c8328235214504e604681b1035a06bc84690b9046a4102047c1351b7901867388397137a0214486834312bd00761cb8061003a023c4de899102720ce44af41399ce20e5c49483d7011a08cc0d6813904a626d428b89a5029a1ef4052905b083e417a0a6c08d035e08d40f28fb6827306bc1148e71072e24a42d981ad0271023e00e8061072e02342d981ad035e023c1288e710452021468a8139a6da056c86d8d3d27c9023e0308931124e39c403b8797010a23f40c783de803b01841cb808f027205341cb817f02ca) (ReplayFast.packedGroup 6 0xbf2138c21704e20ca20cac195172d04ee279813b174920d602a836b167620d2030c06110d123f619884d485a321dc17f82d111f70894416c1ff28a10b4617f81ff05a11f6602a83270662158c26c42d185fe07e499a857d05a21a3c5b394ff0456029c94882fd06aa0d242b580f114765474a9d80ff277a15945858ea2862313f495a42d185fe07e4319863d192620b417e83550fb215f4aa182d1177a4cc4188482d85fe15f417e82cf833e0d543d683690442324c02a8053284e37a416780a10cfe15344168142859f067c58c87ad06d21ab416794a10dde135a3ecd335087a4f6c3a780f10f0e21c20a1c14300aa130c25f87f30fb21e8a47bc06f043923c60f78b3491db28ec11548498ac616c2135c26b26062122474c1cb26692396aae85e924420ee2471c535244223aa094c23502512386178942e91bf029c050818a85630ac429f48cb84b64f4c0da4173818e05ca2fec5fd04e5012e5d883c500951b6e6a881e519ed1b567f281e5209d093e3b88777049d01c603883ea81031b6c36a88ca80fb01f4040802291bb0c642c3417d822e05f2418cc930fba53aa157d0c50786431a0bec17d055e045441848db9bea2bf21e4c3cf079245ea2adcd1f0ab523662d392c089df13bc0d3426ba3f24c0c76941d983b209ac01148d7802205540ab8033072501d60bc8075066523561b683330046062c05f82c88e43047cabe45158a2a1c82289c3f31dcd0fd620783f5080e3b3a0a1c4c3097e050c289856490c32e84003425fa3ce4ce41e4825e85df0f3c1e98e3285d33af41338eaa85c3008417782e105d22a02177c2ef010d0bce07b886085df0bcc1778a4a91a7523c8ce840b1d7d23465158b4909da2d0a467c657265d2336180816091973f1481d81e7219523261b5818a918f15142b184be917f0fdc77348bd9bbe546a44dcd0d113522e690b91fd078e491237bc33106661bda454c70f2a35226e6ef83331181224e1f68ed68d3f1a7c812488d954a069a43dd4272a6e55740d34879944a28a41728a348def179c37b4877847a0bf243acb870f4521ce45b8a6290e31a4c20583f31d3d21be1ea90ec90db0b1443287710f0249ea3b6c1fd28a1034e05180d28e1b1db438682991f1d21ae435828305363d12435cf8f05024572432c6df058920e641c8bcc855b0ab436f486188d2134a329ca410ca62e0242fc8af0605034e04f8545064d03460688a0d01a628da42eca6515662ac445b8a708af312547ce45778aee15e425f43b18762001c2b1485b8bd2556a427c7850306135a0bbc177173d212e3c28183286921261f98ee4908f4d9496b4839955603345864837a442509a127c03100d2093c198856309a920d61bd833103151c7e38f8dfa906316d4390482f8232062c05d832c905b15dc9f040ff802a03fa167c76f059d10c60278431031520ae63288c717cd05460cc81509053167c942481f8dbe14fa147cff31f9e0a3c78448198b524c52126c56100ad077e119808d06de14fc12686df0be6077a40aca7b1bd120462ad81de883f3fac7f3841f1fd110ce0ac8432901f12e45a242b185621bc419247fb94aa0b7c5c747d5972a0b7c52d47d38fa6400c1e690088fa70f4c6e246a797b61a9c60a44f3974a2efc2798bb88f7b1ef404347c78ac64c523dfcf771f051bce7358e7507fa39b224ac4990936125490346ef87b20ef236fc6f30dde0c92316c62d0a7d0dd61ba86de8f7b13fc5dc47b9a6ee37a207fc01b01fd1eae39c87430a7d1a9e16f8a7c809f013c35347a3864e024c03a479b8f361c0437f91e28f432dac16b8a448f3f1e7c8df83cd23691e7e1e283d3238d1e768b6917107e645ca3cdd1790df645d23cad2911dad1e3e3b783288eb346dc3ac91b88f1b06f468f818b066615d2002c00501b11db63868f108ebf45e41518f4c8eb346dc3ac427184e20c92366c6cd23b51d668ea83fb23951d5e39e85768eab07e49d347518b3a07823a7c19f01511cce14d90008617156c0f0417382e60c2a397d26f220d1cae1e68e9c8e3b0a5c14d8fcc8e3301c40c54715823e147a389c175030e02a2387c7710f021a42091c12303150dd603783748e1b0a5c14d90248e0f1cac3949248863708ac18d823082e70a8c0b94705862e048a371cfe720a2079486346e18662134a36fc0bb03151b6e7f590cb03ca414a36ac1eb03e23eba366c2a31ec51b0629f874f06d60d7208ec11d0232008a35dc5970d76181a353c4cf12e51a562e794a48d273a6c87483f921cd19de64994a30d1d196e56b92bd21fa0fcc877464f88ae4a6a062c0f5018918861cd943c87c70f8c38e95870875187e3d3939a8c2f14fc23194c28c1f1a1ca5046039b8e0a346bf45f9806615322f7c06f031517060c583930a9904f6051809f027a062a2dcc7810be2562c1de451b8b8e06d2231c51b08c50f6628d83d888b3146c22c45b78a364fca2dac51b0c4116c628d8b408b57146c5e0427b8a3609ea2d1c51b2a09141e28d85068b2b146caa345878a362e222bfc51b2a4115e628d95508aef146c41c45758a3649722b3c51b19f5158e28d942286af146c1ab45618a364bda2adc51b263d153628d86948a8b146c947453f8a361e320c5c51b031514de28d95511b6104f628d813d0d2914d602281fd273d14a62d485288a5f178c43b44e5977213945db45298b42))) (q (q (ReplayFast.packedGroup 6 0x6c4051809f008a0bcc0c54105818604cc58c8d2708ae2b8c023819f2942145c3208081036218f436f864306062a6c1638df50bea2f3c1088387020a00cc40a41338272190404081b10c7a1b7c061836d02661a1c33f853f288e089c19185868267190404081b10c7a1b7c09994a108420b1a0e7d0c907f23a5a09cc0c31bbe1f740998a610c8202040d8863d0dbe226c0198c9304424d9c321836d02720d741368319067e14fc30788db2a6d04e6a23834f253209e42d486b502724e9c1c7855f19560b1a099c0c3026608f41814133810219040d8863d0dbe030c15b82b911820d243d680c301020db4a238587280e54da061c0810266030c041807f039e0044199839708ae0d141d88b670e1e07ec16443b19432020c03f83330c7a1b7caa7434588ae286428b801111d20d145b3860904522f7c13694d2872f04cc061882d0102030c0e78011026621ec1a2c6410c7a1b7c03f808305ee497c051809f00a623520e7c13311f6030e040813303f2030c0d394268187030c0088081044e0154029837d2532050e95094268187073c6498055026607fc32180810442030c22b93d5068a33c40d88a9b028637a2061c081018621ea1a2d4a10d5a553a061c1cf0c86088402a813303f2020417b81b1068a509c6f480c317a621d21c6c45710f5073e040813306da54540e7868f28b22d9c0fc805300aa029c050822b11aa01bc0c582b910f5073e0ff81338102073c31e8641072e020c03f8225026600441c386df03a60e321cbc081039e0154474839b159a0ec40e983870266024431e80530c86298427894a110da4c3487083970a2e1082278c081039e0ec422b8421aaba54da1d8c8e904020e6e320863d0a6a1a14a5082c1058e06c436f41cf8102073c041807f014a1db4387830ba91a0e32179c0bf0681073e02a8053010223a4a139515254e488429a822b16ce0df40e742cf91ca54da10cc2eb1811068e17282e3152d020604081a30c861e9432782cf14c20864a2880a50cee369406586e926020abe15790ca8433020402981a30c861e941678a61260208649a1868d06161ba449794cc85bb46848bf84132339068e179808103460b749a7808300fe01dc02980a50146027c38794272a920c9c1d888fc85e70b7411280110c7a02040d1934f010601fc03b860b00a6028c04f83270762509c1cd88fc85bb068c16e8219810208aca8a860b0c1210843f694271bd20bcc1938219064a0e6ca19442180aa014c30586090a2e349c22b8bdf00e60efc387832708e623f216ec08103461a14a5082dc872f534c54c42dd8d061a1416e942686ef234c47b840f1d6d0b766f4949f2a920e5a0d1c1a328a2068c347945901020b3c566805505ba4d9c10892972a350b760408053059e0c2c16e41eb83d629521a2c11306f60d72185d4810ea2080216ec2cf14c2068c98082dc834702041678acd0c82068c9b38657012a08441af8055072a0c2c22b8ca9284d0c2e0d193670446020404a82cf159a19041af94a106ed068e04082cf159a068c03f8083040252dc05286ad2a3507ae5568a6f10e62aba0d1c1a30142029c34384571bd2020402982cf159a08040de94b703c2347c2f981eb061509ee1a286a683d7509ca0e92f30fea20d20d1c08129421ab41679435296e0802094c5431622150457d4081859e298416a81a3010604a404086430f4a193c0528da50e1e108445e41db86a208720d1c1290102190ca5186d48253020432194510102190ca2c95150f4a1a343289343125e4ff41a881a3117902060948081266a54fc00b85eb03d64d9c10f93690cae0dbc16781db0d12184c13d85d11205076e0f58081266a49e49b38223288a020c03f88a881030b3c53082d503b604a433e80811461076e27881da8c430ff48ca41db83b628c2138c01104e20caa0edc621010105f68d5918308124672040c12903b607ac16780a5294602040be84090db51b8e390818a8db7415c7f881e521a1199605f818a8c4304a40f58665044a004434186850c8218f4041807f163e18845a74665859e298416a82cf02521a140ed8683163e528c33242fb84264d9a0f5c2cf14c20b5417d41e79a3e079c0f58cf48d23528451d869085f704a4a5182fa87930f248bf83c523110bee16782fb05b91b5e36d8d1e8dab0b3c16ec2dd04551996040817d07861b8a16ed4bf05ba498a17dc2cf14c20b54094868529461a0c167939505f6377c3ee417d8daa4312094c12926d251e443b412982fa02141678a610cca5144112822326ce51e40b088f105aa425c82690c3025206a48b7417d859e298416a817d16ce08ac9488a3102c24c842ce948124c505f61678a6102fa0d7411382cf14c20d74320863d1bbe511c10e8273266a4c842d486d7120709f45de417d859e28c40b09479119e4c846869367275216a42f9803304421a1c0be8d7c91ff015c02388bc91ef234c8c14877859e0584518477d90ee1df45d3833717d91df63be833d173921de577877d15c9150e2a18547188517f608c83408ad709cc6548274859f13cc17f81ff059e21da168c37b11ed0b3e17f88fb274a0b44a6482ff03f24cd402a8053274a0bf41b487ad06aa067c1a48b19059e1a3ca7f856b01421bbc0788e250bfa4394a4085d90f962ef2167d3a5059d1e463c886bf0e0521a650d84eb16050b4616884f38c36) (ReplayFast.packedGroup 6 0x13d4869424d834209320b1d351076a1424300816304550bb631681670102107c32b845905da0b3ca50854104561e542ad95570b91150644e854085db02040b3862d083e116431281070a12179417683b7170d116632b8377297e1a542e7874d044e4a44a439584883f059c20f8443aaae110c479441f88b211140d494a10c5a020420f84d728221726ac28b6f0b92113c166441f88b2020420f82ec88b311140d4862d224d066e1b4850d0336116498545e58b9e179430895848ccf1f740b34659845618c40e4441f82ce4a443a78091083d195e0d486110b9e0b3a32ac7ef098518b61818369294234740cf8b550c5302042c68c2e8c030d24a6945178c5218b2221c0910885116609f845889af025c3a74443a522107e3ee822a85c329b43e442d59da2100c8f742b78e3a3c1414c8f3883b347ec28b9226839f2d74a56865d2b150626170887911c2533c59f41678e263474a5082b7034223cc95481670b1a158404880950ee21e9c0e7818903b2528c76b41d98352135c040830304be00d4118835d03b207dc163883e83130adc95487a7010222b415b92a90ee252840e781a909ae163404083030f4e565caab825f006a0c3c9628cbb0c4e18040fb82c705aa234420f8b51088606220e7c1cf0c2507660d6947903b20b120e7c2b725521e9c04088ad056e163418192a90f4e1dc4acb94a10102111401a830f258a0fd43008087058e49cc0e74651841e0d72327c19f04991116222886f21d111161e7836587a6441205cc0b90a190ade2228365056e14a60d494a308910d9615b81a901021114224889d0a522034a508ed725b20d94083955b0a5a186c6064449946254dc17f81f6856f193c15b8ae317de528ca5080810892340426b82ff0ee2073c6d982d48c9f53c415b4445a9421c4c0228445286a54dc3b88779102119060fd827889570a8ca48417382e612aa31ec4d309ae12943b893768c2718f432086131d4d190620883f71d3d18f675090f7080a441a317ce9708224342309c3f921f9062684c8f552322414c0c491a28c03169c53b93a688932d3c6f993790c26112422186011861184e75283f921f5183e9348eb68c17182c8c283c52319182e1e683d322f513c601784f08c13113421f8b468be73a9420b910e87d754dc680955718760fac2a584c28b2b1094a6587ec8af3213c158455f86da207a2add4110f29150e73d8fc107fe3f0a2a0cb290e9d14e612484948a2f0ffc77744418ff21f3c20b87a884a7094c9ff8ea684a70ff428b425184a2094c12b8ab686372dbc0c28c03063611045bf45358fe610ea28bc4051d350bb650a8c0305da061227cc53f0a5a18ba278c027005639aa277c77309cf116c21d84958f664b34a69425184a22bc201ec4d709a203dc01e449181261d3a23ec7b1256d0b5e12a8b1b05ae288a22bca2b165e0b5c59b401fa88a007a224c44909cd108627c8b130c0a2aea1fad46f219e1bec86943e38b5211f21b3c3670871094655b82511589094e55b825315810f0636f830a876316bc29c439d898612fc2a5847c87373cdc7e4828b217d0e6687890ff07fe3aa21cbd09305163c9a191c5bf0d75064e0c98322871f00441cc4133887a04ca1afd44506bd0ceea22833a83cf079c36b438d8cb20f8a1c3c0f5275d0df628784a50b3e0fbc00d85a108f50d360de855a868b5524a8d433f8c4a29ea191c64d06990c6e12b8b6c85f711fc50e42f38a7a2a3a16ec1b106f9073e0e790ca856f21c434990f707fe3a8214ec29d053e3d72156c2ad0812297a156d19907e64682138c02302330464138426f892209ba136c495101505f6136817c84df125c2bc423d897e130c2a9847c820b1c34a344081a74a0202065cddd11a9030e08493cc8103032c040838d0102041406580c3047a088c156423d820a0adc11e8081010601fc13742b7820a032c0618081043e0ab69b384ef284d09be06580c30e1e0c0c135c2c5291a0cca0efc865035a0b020ebc23106360d72082c0cb01020e34061810501960204a5086ad058a0b2446793db0605075609992251dda0ffc8fc413387ea09aa082c10508ae3694a9b8080820b04cc08286830186020467593a906060e6a099c1050c8218f4a5080cb010204cc29a81a7055a0b22099c1050d06030c33e8b1f0c8218f432194a1294602041b681d528e24cd404a81d703be0c9435486b3073a16542b2880e820b030c04094a101961c3c16488cf10be0b1207cc22b03f60872065c1050186020409984571a4e19545b3870f115e0adc07c8df526d204cc0618d27010219540828b6708ae1c3c28b88af056e03e46fa8bcf04220bec02886670bd206c4065834104de02dc2e88814859f0b3c753937b1d410b3e16790e9082e441a167c411081643ba065c13308ae4f540828655115e032c47a40f98bd20b1c91080f9077d0ade15b82b9118109b616e8407081a461a099c26d01020b3c1368133010201fc0d880830666030c1b680a3013e062c1e0830320da08f2136c133020a51420fdc22b062a08c2099c0810266108441b4139a52208aa099c105018602041b682b705720c0c99a87ad033e4b8c1a4813302721a0452e88de8273041404082b7266a030c18187ad033e4b8c1a482b911da1a32099c69104550416040836d020a01fc0d880830666190431e86df0186089411e8303058e)) (q (ReplayFast.packedGroup 6 0x7760ee809d0dfe11da180c54b25e50ade26687c684af0adc88e404f809e10ea125d1e10496095c87142ff89ca021a17cc56706490bb625f84c3099215a200ac015002e50c423142d78a8a495a16ac6cf0b261b2215dc29f22e50ade8d1828d1fd509be1418fba84db1d7c7f1425785323efa128c01f04f1092e8f090c284370c4498841f786ee234c8bf41e784de09b20eac29f19f104ce3668ff8808704cc0ea804305a9075e77f8eb31d1501c608f8070830b2cec01141738d3e3f620b3c2b9062e062a0b1d00d05123f4a0a0c01f043504f62058512822b1cf439a855e80871054771400b8016512c02380a5022a1e24ac28d1f06da1e141b783690086020409e813103ce18246fb8da71662115c16b83af165a2ce415584d9294e362a09ec00b2896011c05281150f1256141b683690102358c09881e71aa22cc42238456826351ec08ac00b2896010c018813d0229048e225844d1a4504862258bcc822b045400580a32896011c0188ddf02420e2c96587710689048608a800b014a1634005944b008e058a08ac0810c2a002c0188d0d022a04849e3830303ee04c40058cdd01021854a258043008e029431e8123107d04c600580311a1a020430a81f71461048e005944b0086028c05280311a1a4a543b888c08243002c04086152896011c052825e822f189423a41158016020430a944b0086011c05180a50062343408b9465022a4a543b888c1060203a208bc00b01021854a258047014a4a7a08ac6152a6e233451840e9856e0fd404340d786da007c89140cb8b3a4d1a020c2792972161a010c023003f02ec332400b8042010400f83690196324ca0f94291bbe511c00580a706ae04fc11840cb803e0da40208033004250a46ef94471a1a0284053817306ae14340738141027e04541c4877105fe032c679825080b71514073401f808200cc09881a90042020400f805b2946324ca0f8ddf288e343400580a701ce3ba4259813f06ae1ddc9bb844880b7092c09040418082016c06b80351a1a04c40d494a307161122020c02100b6029ca0f80d70082010c6ef80351a1a324c08b92ef2902167c2d082ff158e14b40e440d78042016c053941f288e324c09881a91dd2045c52c94810b421764021863d1a52048c2ac80d701d1048e0eb835d06d6158208bc05b026200d4686852880b7020430a811702420e2c02d813103523c4c17f4121826206a41818120822f016c6f440d7822e035a058d2690162183c1fd8eb881af154c0a8405b81ae020430a81310352016c1c581218312182a02dd427026206a46ef80d70042020405081211b661dc43b9941d08b610ec21b805b0cb1048609880810c2a035c0c481a90c15035e17f81310352340418180210102185405380a10242377ca2381630f5e4ddc69492ef0ab2152c0c28a6d05fe0c0c09181c90576059c06b84eb08822d4a0b3c4e90a0211045174163aa6e0bfa090c2ff026206a4680830306d200840408615014e028425f85630242509c22a87af073a058c2bb94b906261f2c043844102cd048615c92991732048446f4253846a3c02126c6f30f7e101420b8f6c833708ac328823082cf2c9c2768a248263377c09841618a2e0fa2098c131288e0584a14816702e714341da814b0335059e0b08131288e143401080a70066015c0c48d511d2e15840a090cd082a10648628c9321a1058609894470a1a0084053803300ae50a418183690ac2050409f84b707121dc447f41599a0616bc2aa411186da0ccc1f8818b02221592098c13114b20084098815902c21b646f487a726ee50e477441618db2525c39e87b882b30204010861502b2058415b825305fd05660988021010237a422a86150fba20c42a186a307320a8c12b413182b232fc01080810c2a056409890e50b2a043a0b0c2570be643b2098c24d0baa53ec3a4815702624b7418181890842433a05fc0bf0176232413a4159810218540ac80351a1a059c17f82b702c2021c12b8a2516420b7c867416780420564a0f944719262b8c0408615014e0db42b0816702e60adc181953725de12dc2ac854b0e09059e043825707ea3a948878303080a54dc87d8455096e152c0384159810218540b38158856f0adc7de8f2b0546434a0acc2ff097e0fd40ac8173010d095e04386052a25059e010816704a7043c2ca83ea82cf020430a833f02cd094694c84b882470da41bf8349024509362bd874714d9061625b855714da15ea0b3c6a30732150c25594ea82c7130c2ab83b10739043e129810e8043059c0c282570042058c01a8d1d0e26193a010c08102ce058c12681850952528468e871315c6528c01083ed2aae2d54ac2941116de06643c0932f04a203e429e823126ea0b2419782f9031238ac96d8b3c84af01cc115424d8042058c57194a3220a0f3487941859926058e126816326a2059c0c2874e849b058c3a7809109ae199a0b1c1630497020430a416382c606a412f41638312008418190ca8043059c040862d05da058c010418581221962010c1670886020431682ed15c6528c0108185282256145b7932f089e07dc6ff41858102059c31682ed15c6528c010871325220614601831b03ee095c04a824b1a0237ca010c2ed006a528c31680810e263474187824d0312135c0c2802114290c3e01a8e971f7a103c20890cd21a232ec1878f2b07ea) (q (ReplayFast.packedGroup 6 0x4f3c09d8226819f005c05280a7014203d417b80cf0692089c1dc813f042a0a22067c0f506e2078c05c90e5054a1f4c05280a1014e01541b4854d09e206dc3f1880304b20974326801701e20bdc21e81150c66045c0bc816104420e0413a80cf010e17fc3cc86731122213452880f701aa0284053805506d21534052843d06ea1f44aab87a307ae2e1c9fb8e0d0a1e0b6c5d74161814a028405390e501e24bbc11383b909cd045e07a837103c602e487282a50fa6029405080a700aa0da42a684f1036e1f8c401825904ba193400b80f105ee014c21e81150c66237c09f9503019e021c2ff87990ce62244426811701ab130c0f380d4822f021c21e81170fa210ec08f8501149a352c529413f8022089c31382d082770ee427740f5802e02e408a813b02c20bf409f80f506da237c3e8811281eb03f407a83b1047a30ea09fc36d027e237c07e90e5048a52a453c8a80848b091428084eb16fa095462b4245848a13a452282551561091651f8255153d058609d80a1014e02940298055002e02e408a822711ae0e3c1d881610036103c10a855904f2139c13b90e482c3004417683268277028405380a500aa02e408a824507760cbc110835d06d60bf409d8317019d04ee1b580a500aa10f40fc863305960f9c1bd88df067e0ae41b580a1014e10f40d3871f065a1de43b7877b0a6e058416d84bf08aa04ea1f3c901011a257c64f896a862f0ae418b88de87770454052801701720044113862705a20eea1dcc22700220ee21ddc0a5044e004402a82fd06da237c1998215063d0ee61dc801b1b92007a1dcc327042a09ca122c0e101661534712801b0f0a1ddc0b68dc8802f07e400b82211b3d035628080d4802f07e400b82231b3d005e05c825f03f24dfca22852d0772116c0078017014e4bbc12243b99b3e0dfe1088326854b0ee4152900d0b7e40221bac53508b50c7e030879e85db37242a2424580361e04113824509510a261c4878f29d10a160668b9b159d093e1608226817302e42f694070cc21d540b185290889054e108815282c7011ca6140b9817204c608a82e0817304c40b18055008e045456c87d1077a0efc9ea80972b161894390824f1bd20bb405c850d09724a84059856905fa1e140cf843082c7011c08a8ad9077a109422a83bf0fa2029409880551bd2058c17684bf022635f423482210f45058e023811515b20efc1de842508aa1f441d880a1014e02940988055063e0bf493a83690bf20d545de83bb050a0a241e98162850b0a7c14283e6863f0db407e85c0849f0684954824f11e505b61ae836b063d045608a816d04be4394053861b001609de3c0847701e105b630d863f0c8a17b4a0385070cc21d5429c4115822a1e9c31f93770e9a004432287370abe13ca08ac11504be212c1ba4115822a09dcaa4816d0e6a1cf43ab837e82db191431f811504ee145c09880551bd2130c0b68093261a143208ac61b0c7e1914aa481150142029c052813100a618fc3228de909e60db45918517118e1eac26188d70a19141e2f694ac86cb0d94874414f8a0e053a254c8d505f911de04a944503f201540298d9f05fa084446a4375aa92116c05280a7014210ec098805300aa07e430d863f0c8a1c842548477044e1c5c10a832906ea0c9a2a0c49729b914e655082fc8a2f1d34008851689531ce43a184a88a6707e400545298352501c9bf80f08a2f1cdc3a082b107b252b2289c7a70b0913fe1c087b089db09545b144e58f4e4dda271c2550f15138604d94b6863f062c18f853e822b045417e409b979e026a19dd28326fd026e19d955d0b3a026a26cc53318bd1336329871b09f62912264c6c7020d09c600894d300e609c2255c7350e7a15fa0b6c16d098512a62af82fc88ef4dfc11394e908ee120e45a94d288ef01ac21d4475941e13fc569415382a6091a231c24306c1116616e821c88af292427f8b9c889f4a4411342899fbe3ff4144902e88931b8461d444796161382120c1bd1a3e06bc12081cd04220082221cacb254252da220d53d18cd0cee5e7955d0676544412341ef83de4df488141ef99163a6c2038ea0832b06f468f406d80da1f720b4c36906d601860ca816903de018220fc86909fa138c50b419583de06540b443bb9d023ab41dd83ff083e0a3489544378b6a198c29f4049809210e2216d33d170d00261a6800888530bbc26a4421a2a60ffc75a441f8a9e3b32207c00d2935102e2f385aa87f3125c2418e4887d747cc1fc8ed487773fd4894828d23850ee615285cb0b86482a13ac2730b6e09d400f842d29710ebe3b887790f020ac21ccc275297216da1bfc3d900110dde0148e8685df1de43c08785056109de17794dc817f02fc13b41d58c4a10a437141338266075481282a11e21010e3ee804286af0ffc20b923285d72d845b882eb14710d161a2829b05063cf21a2cf6b050244ba16fc06b0bdd0b0e54b86b105ca293a103c3b90776169c10342c180e614e209bc13715b6284c16f8af280eb0b0c16086df0302189403a433f830201d2187c30f067e105420b91aa867f3b0c2098ebe86230cfc18884130c410cfe8c391ab07f6466218dc4fb15690c4e36886d306490bb625f84cb05d90c468c1840122f90c3e8c3918308323ada180cd2906010c0e61d85e90bce216c9a684d10af205c42888588855b0ab48c3949522fd) (ReplayFast.packedGroup 6 0x20422d41b980a6002a0bec0a5045504de0408c2e824708ac373821506b9019e04081b90cea1b1c033800b03fa01540ff81e32946048c05280a1014e116c0be81ef0b9e54bc54486470bce17a415a813704421eac68f94dd1aa234e46438da319ee00fc017836283df05f400581fd0102019c091845b26fe029c05080a5037219d4029805503fe3ba411582930436109c03987b329aa008c1f886f703dd086e15a80f104350a4e0058123014a05f4a5181ff0b22498a10dd0d11d2e1014864417d801607f404080670246116c9bf80a701420294a5181b900a601540ff817d1dd208ac10d82930bd2238c30685d126020da430d85610a9a156a149d37f056a09ee078810e8437180403987b329aa008c980833307e107be300847c82fb02040dc86750d8e173c1c7952f1512191c2f385e9056a04dc10d87aa826f093c1138073078202fa091d4a301021b1c033800b03fe048c2e7838f2a5e2a2432385e70bd25614617813704f605f417394e103dd09ee2d5821b86da4c020bec0810c8e0e3cac2884b0f560f9c3ac8373043504de6d3917f0f5616ac1f3919d07f64642091d4a3001607fc09181371b4a0f2209bc123294602040dc86c7001607f4029805503fe4dfc04b813711d61614078958b0e4252fc0be80a300fe52bc15088fc826f10e407882ae8247019c00581fd00aa07fc2fb82ad26fe025c9ea812317de10e43c086490ee603c46d9813706160b1c03494a0826f020413d82cd05e604da091c2ad27aa025c00581fd26fe02040dc86c700ce014c0ff85f711d6238c09183690392067c96583410ee603dcac583f12581048e040827b059a04dc27d81230a7a0a4c10d864d04aa19e2156d4a3010206e433a86c700ce002c0fe805300aa07fc6d282ad06060e1c1d4831d0f290ea6005805304560c7604f80a306390e1e30d934a86070204617800b00a60c0c115809f01460d04042807f259e0e1c1b4861b2596034c00f87710ede21ac3ec90290fae111c1d4438784560c761a080d726010c0e3ca800b00a6027c0518341043e035c180c3b526010ab695c852d0f021dcc185883280cf02040dc86750d8e068403385cf2a5e2a2432387a71a520c0a033c0810372019c22a8da52946002c0ff81fd06021744005838b014a08ac22a80a11dd20c740d08d2925220ab446383271676230c2ac835c863b08ac9488c3b24420e2c98092628603019c22a80a504563ba404081b90cea1b1c0d0860d28e60e1c3b7831d2a620c041814387810218342f3806728e611549488da529460294156853f0b02230a156d4dd15da0f14647407b804e4b0c03d4067855a019c04086c7010208ac11385cf0c8e1d3428942ad80fe002c04082ad03720c9a156c2ad013e0684385838700ce002c114808503fe0e2c1ae8555105d0e1e04085cf010a0e1c3d384670a261cdc07285310afd0e1e04084c880cf0e1c1118067055b1ddc954406780160e1c04f81a1035e019ca51821f03fe07f406b838b003e0b0498082ac870f020430a81b900ce07fc0fe801b0d8e0684975821d070e555c6d294a307164c041e4406780aa024c193806711e5161686283cf21950a1e2f4828687bf152c23283df0b121de49c94049a96e01240f045798c86005a2bbcc090a021ac20a1c465028515861aa8230829b18d40a6455f8e4e0b4a2adcde91116509a2aac76f2551048622681208aa71dac942454f8102045a2a1c5d7002d14e6336825a8a6f4f4c12d447da9a61ecc1a8847c8883110460b4285850a1ef229ac6550f6514c603b88608a530c540b045278d7e54aa0e4c74f012207220bdc17b2a3a557a1b3c59f06cd145e33593b48a0f0f641df44f3a63a401a276cba509da2eea278c59d0a4d13be7dc8faf046a3f120eec1dd24c50d5e1ab840523e5139e00b822a89b316fc65e44cd96d22f5412a8bac8973170c2df85bd206112a691b901b051a454223bd14320220a3490e4469803611a447e44339a0210ca231c1cb26fd07667438ef3054639ba09ec13d03b10ea688190ab075241da227c547029910c61a681e08233006c08c821c87d72e84113414382862c2c5888531160d0f9e967844e85230a4426a43bba7562c5c29e8c68877309e413b8086875308d4266413d827a0faa0f6d41b1435002636887350e7a0022001c1ed00050e4ea078258828714f40a1438f810238da152c76f05490dd604089f4868b02044b5433f81022462196c08113890c5e04088ee85df16fc5f042ed835a1e3215dc36d0a990ae600883a8854b1dec46e42a18f0a10c214ec25924ea09f2149c7a116e109b693b8d3a82ab0e4c0aa40dd81be037401141e783ce021a12cc26d04b20a4c3998f0a85270a541498f1884db09b414e8ff305423c22148c77105dd09de13b8b57052a0a647fc4289810e09e613a8c9484ef2d5c15d8fea84eb1bfc3809246848b33b41224259852e0a4414c8f6a847b1e6c04383452a51071613e81c50479091613e823d80c21e6c04341e785d60bc451b4161803e09ca0a1c54709b104fe42184350cba0efa09dd1d70df6476a098d2430df648fa08bcc93002d009608b802500563a1a08bcf11004e39ba08ac14305f903d60e6846281ab55749368442819f0d840f04017802e02e60ff800a802f002c09880170172097a00bc0170172029405380a101ea0bdc067835519d6))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac68f80490e16191430f87a71a520284a9888490e6e0d6c61d404980ce324c16981bd1a3e005c00580530042088497782230342070431381af15b20ec402480a101260a8446b8559029d024e033800b00aa024c107824101f9024e0de8d1f00ce014c02a81af05a207840c582ed057e0712024c00b00a601540d092a925d602a4a50877103c2024422c954e804307040108067192608842a782d300922b641d88093053a2ef2049c0670016015478a804504be52b422192a705ba4a62024c00b00aa011403382232942088431381af0c8a01240e98f1503be0ee419a811904e2513409b809301aa10d2024c00b00aa011403383b9026e025c0249501296e5612024c1af03260d7c1218361009211cc148402181d6088431380b30c8e150c1da81c1020e4b141d881af0016015402980a701420b4c0f781bd1a3e008415a8acb0182133c3bc86f5032a52dc0a082a106f603f60308245047903ae31380b3020e4b146d7800b00a6058c16981ef09b654dca8040b3838202cc6d78789058e019c00580a70142045c0b185f903de136c07880e88167186c32282210382189c0d7800b00ce014ca40811703de0b4c0de8d1f01d6008415a88e705c900860f780a1014e014c02a81af00e600840ea832704fa0cc419988c70ac602cc980835905fd03ae0de8d1f0142029c02980550c4e06bc3b88741018210ec03987b30e420c9c2b180ea818306f468f80a700aa06bc56580fd032a0b7c26a82d101820e5207ec1af066203f410894b68383189c2ea86470016014c02a80670baa189c0d787470e6a1cf416b832506261aac38a82e7037a07e40e082430c565404111955705850b9e2ea81af0c4e0b5c18983a500ce0b4a16bc73d0e6a019c1a68c9305a7005c15b42ab89aa134c2f883bc84ff337400b41ed87a23d9a0edc23103b608aa0c9d37f0bea50420c3c1870325070e21287ec830f019c0c38e77014a070a0c3c18703873e3c1ea8fa0830f324c7d181871efa0f347d041939ef2019c1e98fa0830f01e42028f84830709fc0d441758d0a27aa0b6c6250a1e340c40d801b08f616c42d087410d0e52920b4c405244d05262e78a890c1a102c56c41479102221c26c40b9a9160b5c1b5836d028e0e4c05c81830eee05d43c28589006e021c26a8a50828f05d43bb80b9028e060c3c481870f0a0da42c4816d1a5236da05cc07705ce1f6ca6e82d703061e240c3877702ea1e141b48169029202e4a6c802f032600dc1fc816d0e4635e46a782af1ace0a34169419382d202040c1878506de0da4606803709a902e60b480371a3e064c17394dd00ee536404487e5110e1f7c42885cd005e05a40a487db05ae02e40f681a91b8e070c1838d4d29da535473083fd1c4d07b62e6802f091607b414f860283db1a7497a910d0e46159428284e908bd02e617394dd00ee53640b481490fb60b5c7248d8f051a07b41e980b91c8107b66df8d8f1a3e36a4155888483270b5c6bc819305ce15020c9d4d905ae35e403b82e70fb6353c0b4814905ce5374017836b06d20abc6a994c10fca221c285872300c105a603b82e70fb6537416b82af29b200bc0b48d791a9e35a424e94c10fca104c4438d730a1608943948d5282d305a40a382d70efe1e243bb878506d20894360416985ae064c0428dc10eee1dfc3a9816883271ddc16b877f0ea602041b783690326110404285471585064e17394dd0826101c1b4836f01021ddc16b877f0ea60db429d853d010a07b45708ac915ea064c58a42e7aa0e060c3bb81750f0a12b425984d50b12509a16bc00b05ae12bc25a81750eee16240c187852a990b5e1b6836905fa0b9c0a482d685cf029404083ab02ea1ddc2c594dd070e38bc17382d780ce0b5a1c3cd1f037a061c203841307f638e470985d529c255fc100419580ce065446f42d78146027c16b8195832a0ada1b9c0810c450a4e2ea8293095507fe0d081ff26ed0d8e53f941086b710a40c182b0804306c4a6a807300410c2605b8309272d06160d6801f06b60614128435b835a007c15f87190045047608e9312863b1a741ed43038fda097a024cacb28220122175c3af09a1093e07e84e08353093c8b481a907aa4572127c2eb03520f3c8ae41a9a18206a41c3916a835306a47f0830320960c7489f80890fbe1fac3f8824f03ca088c84a8235104222c48a3859122a506a67f0830320960c7489f80890fbe1fac12781e50a9e088c1009095035208d44109146863b3374127c35b1d6a0c0c210841522ca0c74312815b0e9a093a1adcc93227d0c0e860830322d20d6c89f83c7228e0d8c0d4435b86b645ac022803500ae0dcc1c3c02d014a3ad21b9c30322d245741b183cb228d0d8e0fc830322d243041ad916b0cda01147f081f30b8617d41df92a7296e1384119825b10021f8467781b51d6a087c13e435b992644fc181831d87a645a2185c21f10fd0c0e0fe800a85f32b2c95384e085e7143c3d942eba94644fa172c2b10a0d0b0e35e8b4484330bb410041e783ce0bac17282e31489068e16182f303460862179c08705e22e92163c35b1112002c0cc808500a60b1c46b42e7887a4f5461742c1858208a2163c55d1bd10ade100800a855f078c005404f8302013a156c2b703150a86089800a85271e942e887350c7619f43ab82f88437198493687b310fd07fe288884883df) (ReplayFast.packedGroup 6 0x7b604a852d044e091a04cc1a1012a072c296800d003b1e04029805511a9003e0d08207012a05841b882fd01ca068c007802114ee4e745e78d9f037a0074049874901760066527808700322e2a00ec225259e02943ce400f812a0684103816105fa03940d192b9001e21fc114822b06964f1c18894390176378c527400f8426089c0f6800f074e026410f801d258236e204cd5570132498a107cbe3003231020a6cb770a0228f2061c0c30d6214045bb40c38aee067c04a80c300b700cc02d40c38aee1ac4061814d071619c4142414d8aee02540cf808d0016014c299852d001a0c843c083071875030e040861b0db2061c07d80c3279e2afa07dcbbb16be3112061c61b0bf6140455f8aff17ea312425b818d0f2614940a6409b866e030a00ac0952aba026c2968321041e005407d42938e920044149434d85161f0a147c6fd0b1d02ee14780bb030e0a2c0d440bb851a1372002c005017507fe00281fe82db00140b6405b800a016a0c2c00503090a4e0028292829300140a442ad800a0ab216fc00505bd0bae00282ea82cf00140b34339800a14a20b0c00502c1053e002814e866b001421b4251800a094200ac00500290cae00288c6803f001400f4041800a0102192c00509f10c4e00287aa860f00143ec4305800a237a158c00505610bfe00286ee85cf00143ab42e5800a185a16ec0050bf10b5e00283d885a700142d542d1800a55c2164c0050ae90b0e0028b54858300141f842b5800a159a152c0050ac50a8600288c4853b001419c4291800a153213ec0050a8909ce002853e831700140c54271a7d211947fb42638342067c3d842458532061a121c00505be0872120c6a10c0d054e069800a801b00340a9423d800a51149d480550226045c17e88df25720cca113c0810cc218ac0338200841711c408d420786a2036604a944501b107b61089445064d035e04a944523a6072c06b837e82a7006c0a941e9810a0d5404941e5884a081a0eacadd116e2c4a0aec0810e8e1322001c7f10fd6000a0a2c15d1ebe0514774806703da3d8a0aec15d1ece174c94e809282bb05147b481d51ec20fdc202815c83ab05147b481d51cd210447748f6283ab029403f808303aa20a41f641d5828a3da47b1840d012e075404b8f6500fe17dc00292590022002c051832703f2007c11e41d5800a051403f80110016028c193801f05810736010822682bb39a40528f62828b019c7b38c9307a63d7a093c03b19e10366107887f048e07343bd94010bfa0caa05cc5c70b86443a02fc72505a90126a168127143500160028d1f037a002ca4594a30401001e0888340800b1cfca6e836b06de00140338007194a0ffc70d94d3044d001e03b8006800b019c002402981025292002d4dd01720014014805f082a392a014cd111cb60014a7b8d951ada347c0de836f06d20794146948b0091001668f94dd1ada344404487e70f8a079467180b900ee06f41b5836f06d2001472d94c71b2a02b41458373040200a41ae8579166500a6a6e8029024a051406c40059a3e53746b68d1101121f9c3e281e519c602e40148077037a0dac1b783690546128c1b98b33040208842bc8d4906ba08d4092800502b902e665280078172001a0e0c0a50125064e042811302a105669159249080a3bca0a2c49929b904361c8852e81c32c8c16440bb810209cca81839901762d52000ce89023a0004777840d1dee038477a80fd86fa12941d6800d001e0562070c0011dde103477b824101c2077c73940e180023bbc20695631ded022e2e388570fd206ea000cca5023a022c739803b07563bf4000828d05320a7c7588ec11d96064c25984ad01c21684a4040e1816e03f493a906d19da147c08680e1028a059a0c9c3ab1dfa0a3475880e7816e00ec073400180f23b740c983ab1dfa541c2e3847f096612b477b8ef50e4a1a740e08895113e21443f48461000206ea0c9c4c5098e3bd425684790b42560a045ca59023a01e476e843d0b8e328c653847f197e3bf4151888f0fbe1f943f187f10f6a221c44181931dea129477b872509420b542cc85970d361a6437f86f90c723b04752866910fa213404581e903a9022e1eb841d26ae4fdc948808b04163a520f4c03f001607e474941d589d20eca0c9c5c702a9047608e83fd080a050476a81d50326171c0f495631ce507a60f48241885e3bf20f4c88f02aa065477a4141823a0ff40a083f7014a47ea0a0c11d07ee075492c80a5248e064c2e393c7096612947c581412471077e2e3814083ab047420084051dee0fdc052923e838b0c1494c4193823a0fdc810811d080a0294744411d823a3b9c20c922f0c660d5cab181928383121497a41938c6604747738357083248bc7c090190b8e064c9168195894a29620c9ca59096248d40a0c155111d047608e80a5244d04763fb843d023a05049e3416984c607a20b1c4a5278d05563f288870fce00ac151869d0bbe0c720a0c3f70fee10349179259246a1294916869d09663e0423f9019054600ac2cd411d823a104445f411d82d23bba069c0b901a50466008811c8223003c2344009835a0022081c0b90b45013e3c0804e81fb1dfc152402181020082075c00f022103560088154818306bc16840b38596040a049c08104620084113404984020dca010c0210342189c0d780670446555c64982d3037a)) (q (ReplayFast.packedGroup 6 0x22401c8c9681171894149815a807300fc6468039032d022601f8c8d006e0ff46568089194205740a84089807e0fec646403f997e00de0458a59016e030c01f8cad011600dc0448c9d094a32842008c9700f232441e694a3194d022605b80c3011e31dc044856f02d231ea047c0b7007e030c656808b0112023c64e869d022611fc259957319422144392889509b252cc6534113aa0e022a047c3dd0117022c04780c3814a00da047c0b700ce0542045c037016e0294646403987a6329c1e28591192100de044808b093608fc05b8197011600e40448485006e05aa045c039016e065c044808b0472023c0b5957310ae1fa49e384b3047e223c0df408f807202dc0cb808b02c608e2045c039011200fc0bf80b7032e06fc045816b07fa05bca5785b30185022e017856f2ae605a4045823f051a0a7c10292af011d030e1fe816f00d2027c051800b054a0c9a01cc03f02fe08b401c8413047100e6116803f02fe022405b81970072030c11f83a70ade4a742ce859f0ba608bc0df840102d205bc0b592c108ca0f34a56815e818702dc0cb822d025e00fc0bf80890e4a2964256816b0d3a55cc428889509b24d3c11740b7816e00fc0bf80c3083208b2061c0b7011200fc0bf80c3082e08e2061c0c302d603f4202816e8187105c11c8419045a030c259823f03be06fa061c419045a1214ab988570fd206fc44782a7047e36dc04740b78226105c08981c5016e030c0ca8139029a01e470083cd294639320a6c419022504e620c8e18818702dc0e2814d022602240618e172ae6215c3f484191c32558c668888f1a09030e05b81c5029a044c04480790186068c52c813903de0f940e884190396380425e94b30399072e2b8856d0aa2072a0e8c1ef071a2964aa482eb07461b8209cc03f00ee115409c41cd879a39320d1c5730ade15c42b681a31896115460f41a380f215cc2b78c2903462a1c22a8c288347068c20c81cc83471a74ab988570fd2134c26881710ee21bc42c4956303a232d4665802710a6517c0d18cc103c6374c65b41d1aae6215c3f4888f19fe0f34a518d12839b083471f8dfd2ac6068c66d84d11a5604043788cdf1b55030e420883d0fd21eecab98419018638fc447956319b5072e62a86350102314205bc08919fa044c0a681c51ba202dc6ed84191bc201dc179803f045502de20c8de1004e15bcab981690116331c146829f1b0636d405b814b0a1907162028112829b022423f812f029a125cac795071bc1053623f81130112053424b81c52ac610146e895750b5e103c68141c588fe125c24d8a59198d05360e284970299071623f8a58834715cc2b88b7a826b101420b8dd0825f124c0444113807e044c6f581a3026a382c1e68e570ba604ba0d1c03f0112126c2498ce92ac6394209ac03f022637ac03c8e23011204bc2e98e571a2e04d43ef88512ae6100c7238a59094a394209ac03f16e504be01f8113290237aa089c03f07a60ffc72b8e2301b30f142c88e0a8187341468780fd1a1500fe64980c3007e036411781650102052206cc03f07a608e201fc1a300ce04d401f83d31b5900fe0d1803f01b20ffc20a8067025e02240e28e4d1c3a344c31281130fbe2144ab98e430a1e0fa421283c51c0d07161e981a380ce00fc09a812f01b202246f28da10dfa068c1108cfd1a7e009c08981f503561f7c2cc869d1b061fc498281c51bb5068e04481351b4236d414a806729be379201fc1a30d0a27ac06181a30d0a323464885cf0ae615c430a860d03c617742f58c7d007e0ecc42087e9019231ea0d1c0c302a232320b6c41507a639320b2c197045a105411c415187a6329a0a7c3d31c3904be09781358102005a097c0d90112030c24b812f191a11fc6d08135012505362428dda826b08e42928633026a1d9c3b0832f04421d3467e8d3f004e07c408987df107633946e8841b0c4a05b4404815b1bb622ec6f2869d0e620a3a097c089092e55ba089c5cb03e23562083c5cb02a903660618081190608ec0e680d91abe18946498d57082a35ac3a694a5020e35bc1e382091ab503661ff8c931aad030e06180a50475030e05280c300ce08ba061c1bf01120894047829f0446074404280810ada07cc41387df0fce1f9441d885110ce221c672816f0c4a52d45a580c307d6005c1da877d076e0182061c56f0ada11fcab9816b295e11ac11687290a92142c097820519da08fa04cc1ef0cbe160417f408981b232c40618e63011238a464983ff1be1022604480c31cc605946498df10b220f4c72e40899a36383c0618e6302ca324c6f885730ae2026472e85cf0d0a0af4699803f0bc60ecc42087e9011235ea061c0d91962030c20b8df081870594a518e5d0226030c714411381b2101465840d9814a0592061c07901330f34707408d823a491202dc233001f003c005401d812a072c2968d9b0039006600f8022801f0534061808d001e0dc400c832f012a024c03380530a66029419093c704bd006619780d90102006456a80670126068c98d80a50bfe11348cf4019812a06640428113029d003e0a6809501860dc4040808d0346003c0cc823d010a044c986805b01ae0b1c0a8843d0a4a4b6c0f681bd0032083c549400f811a030c0a68de901ca026400780198db20dc404c82fd012a06840d1808103da06f400c80bb017e007c1d892b9064d) (ReplayFast.packedGroup 6 0x644040834309f62ac4539845102160d2431a852b1e5e1ae455380c71696088c535407d81260d2427e84fb14e501262be807d0afa024c1aa804880fb0214024406382124e6202bca330a022d6a01accbf006a296403184b300ae002c029807d095a023c155818102e20a42047ca5900c612cc005805300fa00d40088103011e027c05180d3057603fa031cc9314b211fca5181271dd2018a093c08100ae058a031c1450a2e3fe48ed91d7026604ec073802b029e165c886405780ae02940814057806a040c0318661253a174c0dc805701e2039c1ea90de80c7040c0318035002252042cf9585008e055c0118331012e562c05182c12581040e649823081cf039c8848cbf0205039e073810380ce0d92073d4a3220a1bec0738f3309ea3f12073c1492aca019c15781031f8a44142e1816722121bec07390bd098251f444f87e9104d039e033910502ce442437d910702920abc0818fc501ce12b4259910122061a74623889f0fd2517c1e68ea121e6011c09392af00f9039e073814882cf0eac0a4c0670889040e0338445020644042408485220610bc884410388fe123a047c10301a5005604080150e9a0e1400887470c7e19140a4808f05a606249808f1501e20fd41258086811f1b7c98040158e821cdc00a85cf02cd00563a68747002a05b49ce84b30aae023a00ac0151926182a00ac6450c7e1d3400887410e6e00540f7842b0562509a00ac7370e9a1d1c3a082d70572155c0ba85831112190c3a0873705a60cd4215801482eb1bb461d416da7ce0f3c1ea9184829b15649d0414b834230641484135900e034a07ac327013e007a067c2cb020a1b0a022c1ad006a0114097800b2ac60eac0f181fd290216742dd83a7014a0f7423f814d014e028413e832701ea4ddc3b787730e2a033c11587b305520b7c09a82bf029646bc8d99125051a05b20a5c14b0052106426f414b836a1f7c40282e904ce101488d40f58456052c07a844281fb17ac07e416f849e2b2a0b6c5cb036a1f9444386cb28fa1a5c34e911f057e49d20b5d2cb07061dcc185416980061f7a06bc8a101ad059e15a80fc82cb528c3958ea482c7113421f815f98661404545415d82ce094208ec11d249d056e7c68133030e3c440a2855f1f0d05660cc845282af52042ce94ac82575154a69817b0a39041614c818281fb020430640afa4923bcc9dd81590d6e106492180fd247a3bcc013924719921f9c3e28035074e558c23f8187015e468c0828782815f17dc3479109249219b4779945f0fbe009c1e6921915c607e483e80030bc242c40a784fb0a0202bc0c384b32b2e2aaa057cef32492171c1a681a90832490c252923d015e04ac8ed8315090605620a8c3190a29053e0f985c3048104e626d81ee825f04e465f812e8273037c09c815100f2053a09cc6b9027105460528c9301be296425294810b76054401582a30376055475e91a9080a464a0a8cff11fd2101473f414fa902296425285bb2946053c7f383cd1fdd053e01582a3037605548c583cd234d053675e91a90832469209cd4810b4a167464980a514b2528c01a84bd014e02840058053056e0a9422983270272052c1c584e50245052ea9b92b903c104e681b82df045504d67f68e7f08063fa2097d4a3192646cc09780a51d8904be09a8405025d04d61e691b0825f466c03c918e81bf04d47ad80df1eaa04e47a794a3025e02947334139827204d47ad4139882e399c06f80a51ea9037e1e78f4f01be04e49a78e6681bf037c7ac4139826a10447ad40df887a037a09ac13519263d3c1e98f58801b0034124413599263d3c09a8f5502ea0f147a84135879e3d3a097cf59080a105c2088f531e9e3d5403c83cd1ea1037e1ea8f5481ab4904393924280fb0664a02801100fa055c06f80d4822700849c241018cc2501a06cc23104560d3c0a580c3a9a6230a05bc1fb06b9023e12c8bbc81170a5c1224089810e115c3fd847522ee1f5202ec1b1060a0284053837b04a100fe066833d028900e610080450861005e00b9474806f02a404b8136805346b47f6828d2241005e03380290112029400b4029802e00fc0528238802f00a41e280168053005c047802900ba0f4c04c8e07007200dc20b815d1c15017601c8017082e005c02e808f0052005c01b808b01b1023e0478039002e105c1ff80371c4605740a7408f802e00e41ff84151c3101760b68038805300e400b8037082e05fc2ea805d0e8e0ffc014816e81130f4c117405d802e0e7c0b24017806e32fc01b805d1bca174400b8de1047200e404784191bd61a14044408f8072005c05b8de080bb005c01c805d011e37ac6f08239079a372c05b8625084a070c0f281ef07d217c41ef876f04e1023e319808e80bb023c040805c811f00e400b808f1bc101761e68dcb002e00e46f08239006e017439e9531084a02da02ed4e3006d005e01c80370ae615bc0618deb0baa1d1c0898dd100ba02041d8857b002e18646d083e1108a21640ae8de50e021b7401b85710ada11fc25a85030202331a089c0370e8e08e42ea94a50d0a379404c83cd1b95026621280470131030e01c8113026a08e432f81ef0b02002c02980c305fe372a089c039026a08e42128dcb01870f340338de4816f100c6e8408f883237aa044c625294a15ec39a87490e7a004415a871108de10b421382e68073))) (q (q (ReplayFast.packedGroup 6 0x3140264007801600c4003806900ce027c02980a5014600ac03282dd0051019603482a5068216b42d985a507de4a1428c818b206e097a015c0a3036203d2014c00700d2002c03281f9049202942a7806703c6026c01480e707aa02e40d2839b221e422c81f90bf22163cdca33861d0d4a1f7c086885121ea023c23f8a592a1d00a60038069001601942a781f90492026c03381e3015a113401483d522ce3d2482390930b8e3ec411a85368053001c005806503f202b42a7806703c602cc1ea844d0052492c83f8f930b8e08d414588ca805300a406483c308120e843ef921f10a2023a014c44d00563dd47cf8f1f28ca171c11a8029119500ae015828b03661f8c401825b046a420c83485c728ca055484240b3800e002c034806503f20924056844d0a9e026c033808103c60f541cb8f27216a42cc28d87df05f621441a684eb291102b60038069014a002c032854f03f2092404d806703c602cc05690af215a40cc79290a90b8e19b42f0802b05163ec4352814f0bbe1f9a056c00700ce0294005806900ca07e42a78249013602cc0f181a5015a48e483c92451f161a942e3861d1f621f7c428810d242a121c04740ad800e019c052800b00d201940fc854f0492026c05981e30b8602b406481b51f623dbca328bc2815b001c052800b00ca153c0fc87df015a3e340018f1c815b1f7c42887eb0b86001c005806900ca07e412480a50a9e078c14580ad20f61cbc91d8821242e034404740ad815a1f8c44188030fbe2144402866d0c3a000c29c825d0c7241d411b879704d21a9413380f32912123423f8a5920cd02ce7a29159208a456c848802b02d2218a04dc21f0929023ea448347098a141446c94ac80cb028c0528053013e019c0348031159a008c07a80d3054a05b4034929d28ca0e9c2cf80bb097a0fbc043854b1769001e005803100a6029404781cf0b7201941d3929d0b4a001a032c065014a019c05980b50136023205ac08104fd023e032808e81671dd48c2409b828248cc1f99208811f02945f780670102023c66e81630119023e052806704bd01962fb808f014a097c00580a500ca562ca5e8053013e02942dc81cf014600c403f8341054a23f2032c00b0bee023c1e98053014a028c03285b9039e00c40518053013e01fc052854f0ee61114954866f01660a9404d8340816723f404dc31709fa0dd2032c053224e08040e7955d2b1649b40329500811f00c41d394650136023c00580a501660f341ea80e72312486433681f90df6100468c814f242600ac2598f7a81670294029929d0b4a00c41d380b302ad026e0058031016a055c1d3929d0b3a16943f6809b014a2f3cac580f107aa039a05ac0a519ba0f341ea9216811f023c0528cdd07aa48a2047c08f253a169401883a702ae011c05280b38b72001a04dc047014a1ff42dc8110811f18cc2fb80a50d1e2fbc0b183cd241d01f625d810504de3f3203bc6311dad01261418e7c8067041412b402f806600bc0138ed080670ddc803402987aa1baa00bc0cf0051004e13e8326800b001421e819f0026163401b40138a9e067c005807f0a66004c9bf803300224bbc1c4822901ea005c3b7821701820ca2019c005087a0d242c68017800a002c17b80490c3602040f58121089a20ac05a4013800a10f431440058016031c04d808f002e0124165807725de0cbc00285ff00f900160638049002e023c04d807703d24bbc17b87af033e4e8c002832f059600cc56f8ae90c6a098427b8aff00262be4aab8455044a456a009c7090f26192c9c68b0507be2c2495d8013104900ce0638049002e023c04d807703d24bbc01993a3065e1e4c0c680cd016618d42a384f717ea2fe4040854b022e3e6a059c0cd031a1e4c31a844e80ef0bdc0f4850117d22c3c077818d019a0d0c03b809306922ff4384806310461f340594077961e1e4c30d807701060eec31a92e7061a2ff462e8349259a33c40a2409b8136031e6f180168137005c024861b01364bbca15409b802e07a430d809b0a022c5a019c3810066052a04dc0170692186c04d85011801026e00b83810092186c2808c690a0213dc95884b7189230d4292854b0136402c6314005800a02540b0408f802e023c05ac61b01021404635408f802e378c0f480490102023c197834325de2c32047c049033e0204047834927460e2404988390ede020c0a280b519e20ca2047c0170102002c17b808f0a8e14045f58caf17fd023e0ea8ae6802f012430d8081002e2aac9d18a5710ba0bdc00540178092186c0cf82cb00160bdc033808f25de1ebc9e793a3065e005c2ff8087143e031c55a4017865e0b2c00b8a5b156a29d453487990dca036c4118817114e4dbc3818aa30d724ac402a856b02961baa06dca690dca1e6452d832f05962aa406d8813114613a43818aa307be548a06dca7514b629a41308a21065e2c941018aa911f20b2ca36936f19ce06f455180ed1b3e0f7c1508327000a03941054017802e021c50f80c794ce29cc2a3826104da2a4200bc6350f2601f45248a0f148e151c3728b911522080c45980170c9219349c28a3680fb18d43c986bf018e22ac339876300f9031e35f87690eca22943c8408f955a2abc0f58a6314aa17fc2fd86e514821934455407da5da1cb2024c0db09fa186c024807d0896397c18d407d80fa13f430d831b00ee) (ReplayFast.packedGroup 6 0x1674010800900a602940338017022a099402280410002075c1e684011db5011608e83cd08ed005e00b80490083100c20c84a8801f00840d7800b014a0284053800f00260b7410880d8801f009c00c8021035e0024005805300aa029405080a7008a0274126849b0082012c01182a50656003c14e8c3a8097006c16f8211009612fc81b84cb0b520e74a13404b8102016c07d852716f1010601380a500420114004809d049a126c4618019035e002c02980550142029c0338081009e006c10a821101e2030c16c806b0b021564020804b00b5013e01182a506561122022c009014a4a4429a8ba2804f00840d780090016029405080a7004e043c94880730f66555c00986551bd1009e004800b00aa029405080a700ce4a142d08093004e03a403e834f05b9009e05280930016015494285a10b3e16ec2ce802103c6028405380810a6600f417e8125069e08f40ae8483043a069c02c94ad02ca01146ac80270f8101167e584051f8500f600c8021035e002c02a80a505fa034c03040198142029c163800b05ba06bc004805300aa0064119821100460a9401e84bf019d00f6053800b0032008430d8a591a5207bc9bf846306764c0402240198032028405382c70016029401082dd035e002402a808129a6013c152832700de0b7c03a803d00d2023413d82d90f4e031a01ed3610986154401e827b05b101d69428a59032a1674694845d206e0b62027c01929a6028405382c70016029401082dd0c36002402a800f250a29642cf8d29097a024c060824303de1cec3a2804f05ca54d2007c081097e0b6c064800f049a138c0874019835e002c02980550142029c1bd80bf042a006201ed03709960f8a00ac203260214241c18349067201c40444009815a01d404c8533007a002453680cb002a32fc0058055014a0284053830f2602035c46180c100e60bb2056c03d002a32fc05288c30142029c04c8533001232fc00a803d035a19c416e86d90716034204cccbf014a019c04082b709ce00f400486d9002a32fc005805300aa029405381af0132114c06e80731185026605080a705ba06bc03382b7000a0bf40048a6d002a002c0298055014a024c091819b016e008c06082a5018900f600486d9094e032c00a800b00a6015405280a1014e545404c853301b607bc05686711b6615943b8876f023e00f429140ad845602b403982df0422013c2219534815b545401180ad03c2066c14e942681b7026429980a5002a54540e0800901961b6400580550142029c1c5855906ba048c0cd837b05d9026605280152a2a070400486d90016015403382b7000a0bf404c855906ba034e091837b06660c1204cc0090db2129c03382b7000a045201ed427013200f2061c35d063d01d60be801581020b84004c00901a61b4c368800b01420154052928506be024c115874b06a2030a004c0d30da20284053874900160154029802102320944033854f159a005494586d30c360294058800900ea4c02069c61b014a034c3a4809281a713c431b800b00aa4f8c02980a5014e37a461d84550c3e0994219888d07d24c0417e926281a307bc005805300aa03441f293df0045034605287b3045501861ae8060816302c40fb806701a207dc18780b100ce07bc30580810386139456c40d1884a182a019c2790066021a03bc0770455033e16d800e81934dcc54a406382120b8c0c7833d01de098415983790eb61d740718062818f07fc139406180c200d205fc351263101ae0358073087501f607483f519da01f4043402d9d5e00b48ad401d813e028c1a082a50039016e040805b09d902ee226843f151630141718bb280731dc43bc87810dea044c01c40af810a001a03cd025015e039a023d113018e3bfc03c80bb017e48341e29223008e0a1c1ff9236817f528c03c40bba49201e41e7954080f3494c05d92530192002c05380a100aa014c81880c71dfe494c67787df10a20f4c9068079246e100c942855314b249442d084c508fe129492692a1291202fc0d440c9879a488a063c06724a6029405dc3d52491022e04088468003000477d403384ae00cc6ec4071817601c414c808a817b50640944063866e018a03bc62700ed00de21e803680d302f4034402b8056002a05cc19d029902d604082628167061405f40ad803603aa047d3510391023635782ac81170a0c14d8f0680e3061c0d48281017501a62658819206d012626f810500923a32032c0051b6501362e585c72491007600580070596019c566804d026a0072026c2cb00ce2b340518053013e007c1a0401d80fe001c165800b00520074111821f076a4c0400580070596019c566803100a6029404f8081254e0ccc1628d97039e04fc3b8844d00d2019200ec00b000e0b2c0338acd00620804052802905f22fbc00e81d306660b143b8804d00d3029403382cb28ca4aa40458137051101360528bef00ce0c0a00ec0a50016001c165802900ce080417c801d0062014c0f0859d250a01341128bef00ce020416580690a120e2c065813704ea290a034c2cd089a019632d808d0cda22e2026c2cb0601007600580070596019c56680a3013e00740b59300805300c40348067013e014c05280a300562b34100802301a600a43d9929101360b0407b836280530be4014834b10fd00a601485a70b5e0bb41b380708053008c1f687212b0a)) (q (ReplayFast.packedGroup 6 0xc4c05a802f076209cc0a880b0802f001c1158009000e4a44aab808a802b00240008007001603c400280032942153c299822b002201cc948863101f2005cac24011887e0004040958b02bd00262268002800f0014001844d010a001c19f8010800f000c2268007062e0042003c0850146002404b82dd00ce02041578003089a015c0418011035a16945668345001e4a1416580cd000e3c5c2048f0c8023028c004809701020abc001844d00ae01fc19382a500a6020c000801117de16e447e813e8023021403f8081055e000c22680570012028c04b8327054a0b74014853301e201fc0158097000210e40088179002d004604b80a3054a01fc01580c505f9002604082af0006113402b843f010a2bdc1968b7500a6007403f8003087e1134196815301022a2c60280bb176600fc066821f01be3c0c2998252800b01943b980050716067c00080810006002c01b807f026e2d64ac5809700720c9a001c00100060abc0088009002a0094a518c9314b2520423f85bb0bb200642528023036e1f943f088870f6e006c016923f0cf604c47c49243003e25c2016c4191dde3bcc0ec86fb00bd006e00082af0022002401294810b76324c52c8019094a008c0db87e5110e565c2ec85a508fe528c7788047248a3e3492082a30df6002c09682d50326107c391801a80473a1c8118419203d006600080092902167464994a30032408481183cd201e1fb4073866d12de022a00cc0010012324ca40859f011e17642dd859d14b211fca518011004a0abc0db87e5110e00647c5818702b63e1c37d83cd0d3a06ac7bd86c5005a1fb439193d5016d00663f087b70fca221c0008019247648e491e86fb05461b2c00fc2d50c6a0c8a00cc001020e01e200ac0030002002494e85a50b7616749e3847f269e519403f808519ba0abc00880a30016027c0dc802b064e039c00e8bc301560a948108dcf1e2240940b9901d0df60f3400f82ef201e14142f081570fda086c00c8fae80070e7c01a80310146002c04f81b900fe005400181ad03f2008c01cc2a50051000e1cf82af006a005401c807f00560004073800b00ce092404d8201059602bc8108faf09de3ee481180030a71005601c8001010a002c033803b002a13ca01dc039010a06e400081ad003a13ca01cc07f0056019c000854f00420adc17c825e806b019c1cf8001006a153c1e9868a806b0004033839f04be019c00582b7006a024c00094a1073e557456593892aae4f541e98eef0d16105401c83130ad248fa01ac001073e0f4c09e403380021112017c0811826020463282f11555009e33093b8803f0c7442a81c68037050c05e40198886134495084d30de205e41644011803600241578011003e0062008c01f0756153ca83847f096612b401a94b3004e004483e907b20f241d437d85c50d3a136444b88990f6e220c073866d093d00461d5854f2a0e12cc23f84ad006a52cc00880e7005e01e43738152805f009c0199021005e013414f84228067178425c86fb006640746e7869d028e181a019c29f276100be923923f091248e2013c70701a9007e29983ab04ee007c043401b8012009c00d401f803e09e2013c3ab0076007c2999507096612b4acb942725420c24019401f8ba603f200dc00900320f7429080052b2e045200cd4b3056d005600c82008007000c3ff400980ce097c0048015014600bc07390070016078c03391fb19921f8c4018233020214e408991fc8013019c005801b04022b2c8bf8015014600bc073900703c647ec66487e5103a066402a8009010252dc15492a719e2365c0f38f6f0bfe095414b82f480370054051802f01ce401c00581e300ce47ec66487e3100605c400480810a9e139c29991fd1dae01dc03985390466097c07c801781c20bf200ac00b200e005c042801500330b2c003401780ce002c029801701023474a50809325d602a4161809104be0ef4aae94070b4e17c415b800f03b6139c27f8324802f002c00b80670152555c029809104be0ef4aae85a7001e224a00bd007002e0b2c05740178016401c00ac08500ce014c566801c8013002c30d81e901ce015400283b5071636cc3b78067159a022c33782250e9e135c2488091008601b43eb400180ce005c00780a70142002c02a8009014a00040098067002e4a2c00a805301020064565955d02de0be4aab8de9293e017200cc60b0fa64c046809537187655646948105076202ca00bc0a5000208aa00ac509071619c4148855a8027153c115400f8a9e0ada000c019004200240058055014a02840538067000200141c5838300ca19c41a487710ee60a4400785db03ba1fcc0bb400f801602840538055052207bc004843d250a04bc2ce85a1002a0944953826b295a01aa000c0a5001e000494880732aae004c5de4001814a003c049800b00aa4a142ce8019004206bc02980a1014e019c000801706ba00f40cd837b0431005e01192850b3e167452c829d0172545ca5681388027029c05081af001601540298023054a007c0098a5900120294038803d01720452000c0a5001e002c02a92850b4229640138019004206bc004805300b2006c0378211024619040928001002e05641a98071032a0452000c00b00aa4a1400c802103c602940338081010e133402085ff0c6a000403d928c808302046f64017aac60f740058055250a) (q (ReplayFast.packedGroup 3 0x343d98a59252207ec236812b0a42046a001c0090006001c0078c930c5e00140018081089a365a007c067000e00ca004c00b00fe003c003806700122b340a980e88013000c0038067059602bc004400f800e019c0008cbf088900261ea8fc8800f001c00180010012025447981370016118c0139351275202048de844d08962f9c5558b0d17f6018c0904009800e0004a22807f010600249bf8bcf24da50441b1805104260cc439082d08013000c0408162800f001c0498009001603c400180110006112c00a80090002001c00580f1000a3474a5080670102005c010800f1926189412f8787296e2c8c17c818b11e6) (ReplayFast.packedGroup 1 0x2400380010006153c167861300160024001854f2a2a004c039832703f2024c00094a10906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32581 : (runProg 6 (evenMask 217) (s32581,get4 s32581 0) p32581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h44 h68 h72 h76 h82 h86 h88 h90 h100 h102 h108 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32581 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R Z7247 u82 82),(R u1 Z5 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4722 u124 124),Z7757,(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1932 38),(R Z5707 u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2665,Z6587,Z2665,Z2665⟩⟩,⟨⟨(R u72 Z284 72),Z3797,Z7393,(R u72 Z284 72)⟩,⟨Z1291,(R (R Z5010 u76 76) u124 124),Z1291,Z1291⟩,⟨(R u44 Z2137 44),Z6042,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2891,(R Z6906 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u44 Z581 44),(R Z4134 u90 90),(R Z7546 u88 88),(R u44 Z581 44)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5177,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6200 u82 82),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u44 Z3091 44),(R Z7037 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z751 79),Z4450,Z7646,(R u79 Z751 79)⟩,⟨Z1645,(R Z5504 u124 124),Z1645,Z1645⟩,⟨Z2494,Z6410,Z2494,Z2494⟩,⟨(R u127 Z3257 127),Z7149,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7275 u82 82),(R u65 Z32 65)⟩,⟨(R u86 Z1111 86),(R Z4920 u76 76),Z7795,(R u86 Z1111 86)⟩,⟨Z2001,Z5824,Z2001,Z2001⟩,⟨(R u113 Z2727 113),Z6622,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3854,Z7440,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1307,(R (R Z5045 u76 76) u124 124),Z1307,Z1307⟩,⟨Z2155,Z6087,Z2155,Z2155⟩,⟨(R u49 Z2927 49),(R Z6952 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z660 79),Z4188,Z7574,(R u79 Z660 79)⟩,⟨Z1490,(R Z5222 u90 90),Z1490,Z1490⟩,⟨Z2345,Z6248,Z2345,Z2345⟩,⟨Z3175,Z7066,Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),Z4510,Z7671,(R u79 (R u72 Z793 72) 79)⟩,⟨(R u38 (R u36 Z1723 36) 38),(R (R Z5530 u90 90) u124 124),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2527 113),Z6455,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),Z7171,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,Z7321,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1167,(R Z4962 u76 76),Z7828,Z1167⟩,⟨(R u38 Z2032 38),(R Z5848 u124 124),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u86 Z2792 86),Z6662,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R Z7500 u88 88),(R u65 Z450 65)⟩,⟨Z1388,Z5091,Z1388,Z1388⟩,⟨Z2187,Z6123,Z2187,Z2187⟩,⟨Z2981,Z6979,Z2981,Z2981⟩⟩,⟨⟨Z704,Z4342,Z7599,Z704⟩,⟨Z1516,Z5267,Z1516,Z1516⟩,⟨(R u38 Z2365 38),Z6316,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3217,Z7098,Z3217,Z3217⟩⟩,⟨⟨Z934,Z4628,Z7695,Z934⟩,⟨Z1817,(R Z5573 u90 90),Z1817,Z1817⟩,⟨(R u49 Z2544 49),Z6518,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R (R Z7205 u82 82) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3738,Z7349,(R u1 Z213 1)⟩,⟨Z1236,(R Z4986 u76 76),Z1236,Z1236⟩,⟨Z2107,(R Z5866 u124 124),Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6710,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4092 u76 76),(R Z7520 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1405,Z5126,Z1405,Z1405⟩,⟨(R u44 Z2246 44),Z6155,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3018,Z7008,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z730 15),(R Z4380 u90 90),Z7622,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5420 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2396 u102 102),(R Z6372 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3235 63),Z7120,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z969,Z4682,Z7730,Z969⟩,⟨Z1897,Z5607,Z1897,Z1897⟩,⟨(R u49 Z2598 49),Z6555,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z7226 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R Z7254 u82 82),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R Z4730 u124 124),Z7766,(R Z1045 u22 22)⟩,⟨(R u38 Z1936 38),(R Z5736 u124 124),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2680,Z6592,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z314 15),Z3826,(R Z7404 u88 88),(R u15 Z314 15)⟩,⟨Z1295,(R Z5032 u76 76),Z1295,Z1295⟩,⟨Z2142,Z6058,Z2142,Z2142⟩,⟨Z2902,(R Z6914 u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z621 15),Z4142,(R Z7551 u88 88),(R u15 Z621 15)⟩,⟨Z1464,(R Z5185 u124 124),Z1464,Z1464⟩,⟨Z2316,(R Z6210 u82 82),Z2316,Z2316⟩,⟨(R u63 Z3128 63),(R Z7041 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4462 u124 124),Z7653,(R u79 Z755 79)⟩,⟨(R Z1656 u88 88),(R Z5510 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2503 u108 108),Z6418,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3261 127),Z7154,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R Z7287 u82 82),(R u1 Z42 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4926 u76 76),Z7801,(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2007,Z5829,Z2007,Z2007⟩,⟨(R u113 Z2738 113),Z6627,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3861,Z7468,(R (R u72 Z403 72) u88 88)⟩,⟨Z1341,(R Z5050 u76 76),Z1341,Z1341⟩,⟨Z2169,Z6092,Z2169,Z2169⟩,⟨(R u113 Z2943 113),(R Z6958 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z683,Z4210,Z7578,Z683⟩,⟨Z1496,(R Z5232 u90 90),Z1496,Z1496⟩,⟨(R u38 Z2350 38),Z6264,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3196,(R Z7082 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4528,Z7676,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5539 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),Z6470,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R Z7177 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,Z7330,(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R (R Z4967 u76 76) u90 90),Z7832,(R Z1177 u88 88)⟩,⟨Z2038,(R Z5852 u124 124),Z2038,Z2038⟩,⟨Z2806,Z6670,Z2806,Z2806⟩⟩,⟨⟨Z460,Z3885,(R Z7504 u88 88),Z460⟩,⟨Z1393,Z5101,Z1393,Z1393⟩,⟨Z2229,Z6132,Z2229,Z2229⟩,⟨Z2988,Z6986,Z2988,Z2988⟩⟩,⟨⟨Z715,Z4352,Z7605,Z715⟩,⟨(R u86 Z1528 86),(R Z5290 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2371,Z6338,Z2371,Z2371⟩,⟨Z3221,Z7104,Z3221,Z3221⟩⟩,⟨⟨Z941,Z4646,Z7703,Z941⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5578 u90 90),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2549 49),Z6534,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R (R Z7212 u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3756,Z7359,(R u65 Z227 65)⟩,⟨Z1260,(R Z4990 u76 76),Z1260,Z1260⟩,⟨Z2113,(R Z5871 u124 124),Z2113,Z2113⟩,⟨Z2863,Z6890,Z2863,Z2863⟩⟩,⟨⟨(R Z510 u90 90),(R Z4104 u76 76),(R Z7524 u88 88),(R Z510 u90 90)⟩,⟨Z1409,(R Z5136 u124 124),Z1409,Z1409⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6163,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3036 63),Z7014,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4408 u90 90),Z7631,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5430 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2400 u102 102),(R Z6386 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3241 63),Z7126,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z974,Z4692,Z7738,Z974⟩,⟨(R Z1918 u102 102),(R Z5648 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2623 113),Z6562,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R Z7230 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R Z7261 u82 82),(R u65 Z22 65)⟩,⟨(R u86 Z1052 86),(R Z4908 u76 76),Z7774,(R u86 Z1052 86)⟩,⟨(R u38 Z1940 38),Z5743,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2696 u100 100),Z6600,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3831,Z7416,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1299,(R Z5037 u76 76),Z1299,Z1299⟩,⟨(R u44 Z2147 44),Z6067,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2909 u88 88),Z6922,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z645 79),Z4164,(R Z7565 u88 88),(R u79 Z645 79)⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨Z2327,(R Z6222 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3151 127),(R Z7046 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4470,Z7660,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5518 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2510 49),Z6434,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),Z7159,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3616,(R Z7292 u82 82),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4933 u76 76),Z7813,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2016,(R Z5833 u124 124),Z2016,Z2016⟩,⟨(R u113 Z2745 113),Z6639,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,Z7473,(R u1 Z426 1)⟩,⟨Z1363,(R (R Z5054 u76 76) u124 124),Z1363,Z1363⟩,⟨Z2179,Z6099,Z2179,Z2179⟩,⟨(R u113 Z2953 113),Z6968,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z691,Z4250,Z7588,Z691⟩,⟨Z1501,Z5244,Z1501,Z1501⟩,⟨(R u38 Z2356 38),Z6280,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3201,(R Z7087 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4538,Z7686,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1782,(R Z5561 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2535 113),Z6490,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3316 u124 124),(R Z7185 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z7334,(R u65 Z130 65)⟩,⟨Z1187,(R (R Z4973 u76 76) u90 90),Z7851,Z1187⟩,⟨(R u36 Z2047 36),Z5857,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z475,(R Z4062 u76 76),(R Z7510 u88 88),Z475⟩,⟨Z1397,(R Z5108 u90 90),Z1397,Z1397⟩,⟨(R Z2236 u108 108),Z6139,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2997,Z6994,Z2997,Z2997⟩⟩,⟨⟨Z719,(R Z4362 u124 124),Z7610,Z719⟩,⟨(R u86 Z1535 86),Z5300,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2380,(R Z6354 u88 88),Z2380,Z2380⟩,⟨Z3225,Z7109,Z3225,Z3225⟩⟩,⟨⟨Z951,Z4658,Z7711,Z951⟩,⟨(R u36 Z1830 36),(R Z5583 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2569 113),Z6539,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R Z7216 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3762,Z7374,(R u65 Z238 65)⟩,⟨Z1280,(R Z4999 u76 76),Z1280,Z1280⟩,⟨Z2122,Z5943,Z2122,Z2122⟩,⟨Z2878,Z6897,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z519 15),(R Z4112 u76 76),(R Z7530 u88 88),(R u15 Z519 15)⟩,⟨Z1413,Z5145,Z1413,Z1413⟩,⟨(R u44 Z2254 44),(R Z6172 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3061 127),Z7020,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4415 u90 90) u124 124),Z7635,(R u79 Z743 79)⟩,⟨Z1606,(R Z5462 u124 124),Z1606,Z1606⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6392 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z7131,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z981,(R Z4704 u124 124),Z7744,Z981⟩,⟨Z1923,(R Z5661 u124 124),Z1923,Z1923⟩,⟨(R u113 Z2634 113),Z6567,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7236 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R Z7269 u82 82),(R u65 Z26 65)⟩,⟨(R u86 Z1059 86),(R Z4916 u76 76),Z7781,(R u86 Z1059 86)⟩,⟨(R u38 Z1944 38),(R Z5750 u124 124),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2700,Z6615,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z340 79),Z3845,Z7427,(R u79 Z340 79)⟩,⟨Z1303,(R Z5041 u76 76),Z1303,Z1303⟩,⟨(R u44 Z2151 44),Z6075,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2914 49),(R Z6948 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z656 79),Z4178,Z7569,(R u79 Z656 79)⟩,⟨Z1480,(R Z5208 u90 90),Z1480,Z1480⟩,⟨Z2339,(R Z6230 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z7052 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4498,Z7665,(R u79 (R u72 Z786 72) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5525 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),Z6446,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7167,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7309 u88 88),(R u65 Z68 65)⟩,⟨Z1141,(R Z4955 u76 76),Z7820,Z1141⟩,⟨Z2028,Z5840,Z2028,Z2028⟩,⟨(R Z2775 u22 22),Z6646,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R Z7490 u88 88),(R u65 Z441 65)⟩,⟨Z1370,Z5062,Z1370,Z1370⟩,⟨(R Z2183 u108 108),Z6110,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2965,Z6974,Z2965,Z2965⟩⟩,⟨⟨Z696,Z4326,Z7593,Z696⟩,⟨Z1507,Z5262,Z1507,Z1507⟩,⟨Z2361,Z6302,Z2361,Z2361⟩,⟨Z3212,(R Z7094 u88 88),Z3212,Z3212⟩⟩,⟨⟨Z888,(R Z4546 u124 124),Z7690,Z888⟩,⟨(R Z1812 u100 100),(R Z5568 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2540 113),Z6502,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R Z7195 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z194,Z3729,Z7343,Z194⟩,⟨(R (R Z1203 u8 8) u22 22),(R (R (R Z4977 u76 76) u90 90) u124 124),(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨(R u72 Z2076 72),(R Z5862 u124 124),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u127 Z2846 127),Z6704,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z484,(R Z4072 u76 76),(R Z7514 u88 88),Z484⟩,⟨Z1401,(R Z5114 u90 90),Z1401,Z1401⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨(R (R Z3014 u90 90) u124 124),Z7000,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z723,(R Z4370 u90 90),Z7615,Z723⟩,⟨Z1542,(R Z5308 u124 124),Z1542,Z1542⟩,⟨Z2387,(R Z6364 u88 88),Z2387,Z2387⟩,⟨Z3229,Z7115,Z3229,Z3229⟩⟩,⟨⟨Z964,Z4672,Z7716,Z964⟩,⟨(R u38 Z1873 38),Z5603,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2575 113),Z6546,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R Z7220 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z3771,Z7380,(R u38 Z256 38)⟩,⟨(R Z1286 u90 90),(R Z5006 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2133,(R Z6034 u82 82),Z2133,Z2133⟩,⟨Z2884,(R Z6901 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z555 79),(R Z4118 u76 76),(R Z7542 u88 88),(R u79 Z555 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5170 u124 124),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2258 44),(R Z6190 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u44 Z3083 44),Z7032,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z747 79),Z4422,Z7642,(R u79 Z747 79)⟩,⟨Z1629,Z5493,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7136,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4714 u124 124),Z7750,(R u68 Z1004 68)⟩,⟨(R u38 Z1928 38),(R Z5700 u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u36 Z2653 36),Z6575,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3525,(R Z7241 u82 82),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7248 u82 82),(R u1 Z8 1)⟩,⟨Z1023,(R Z4724 u124 124),Z7758,Z1023⟩,⟨(R u38 Z1933 38),Z5728,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u36 Z2666 36),Z6588,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3813,Z7395,(R u86 (R u72 Z285 72) 86)⟩,⟨Z1292,(R Z5029 u76 76),Z1292,Z1292⟩,⟨(R u44 Z2138 44),(R Z6047 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2896,(R Z6907 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R Z586 u4 4),(R Z4136 u90 90),(R Z7548 u88 88),(R Z586 u4 4)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5179,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u44 Z2265 44),(R Z6202 u82 82),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3093,(R Z7038 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z752 79),Z4454,Z7648,(R u79 Z752 79)⟩,⟨(R Z1653 u88 88),Z5505,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2495,Z6411,Z2495,Z2495⟩,⟨(R u127 Z3258 127),Z7150,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7276 u82 82),(R u65 Z34 65)⟩,⟨(R u86 Z1112 86),(R Z4922 u76 76),Z7796,(R u86 Z1112 86)⟩,⟨Z2002,(R Z5826 u124 124),Z2002,Z2002⟩,⟨(R u113 Z2731 113),Z6623,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u72 (R u68 Z390 68) 72),Z3858,Z7443,(R u72 (R u68 Z390 68) 72)⟩,⟨Z1308,(R Z5046 u76 76),Z1308,Z1308⟩,⟨Z2156,Z6089,Z2156,Z2156⟩,⟨(R u49 Z2930 49),(R Z6955 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z669,Z4194,Z7575,Z669⟩,⟨Z1491,(R Z5224 u90 90),Z1491,Z1491⟩,⟨Z2347,Z6255,Z2347,Z2347⟩,⟨Z3177,Z7071,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z794 79),Z4512,Z7672,(R u79 Z794 79)⟩,⟨Z1758,(R Z5531 u90 90),Z1758,Z1758⟩,⟨(R u113 Z2528 113),Z6458,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z7172,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3661,Z7322,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1168,(R Z4963 u76 76),Z7829,Z1168⟩,⟨(R u38 Z2033 38),Z5849,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u86 Z2794 86),Z6663,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R Z7501 u88 88),(R u65 Z452 65)⟩,⟨Z1389,Z5098,Z1389,Z1389⟩,⟨(R Z2188 u108 108),Z6126,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2984,Z6980,Z2984,Z2984⟩⟩,⟨⟨Z707,Z4346,Z7601,Z707⟩,⟨Z1519,Z5286,Z1519,Z1519⟩,⟨(R u38 Z2366 38),Z6323,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3218,Z7099,Z3218,Z3218⟩⟩,⟨⟨Z935,Z4636,Z7696,Z935⟩,⟨(R u36 Z1819 36),(R Z5574 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2545 49),Z6519,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z7207 u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3739,Z7351,(R u65 Z221 65)⟩,⟨Z1248,(R Z4987 u76 76),Z1248,Z1248⟩,⟨Z2108,(R Z5868 u124 124),Z2108,Z2108⟩,⟨Z2855,Z6711,Z2855,Z2855⟩⟩,⟨⟨(R Z507 u76 76),(R Z4096 u76 76),(R Z7521 u88 88),(R Z507 u76 76)⟩,⟨Z1406,Z5127,Z1406,Z1406⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6158,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3024 63),Z7009,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4396 u90 90),Z7627,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5424 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2397,(R Z6374 u88 88),Z2397,Z2397⟩,⟨(R u63 Z3237 63),Z7121,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z970,Z4684,Z7731,Z970⟩,⟨Z1911,Z5634,Z1911,Z1911⟩,⟨(R u49 Z2610 49),Z6558,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R Z7227 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z7255 u82 82),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z4732 u124 124),Z7767,(R Z1046 u22 22)⟩,⟨(R u38 Z1937 38),Z5737,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2686,Z6595,Z2686,Z2686⟩⟩,⟨⟨(R u15 Z315 15),Z3827,(R Z7408 u88 88),(R u15 Z315 15)⟩,⟨Z1296,(R Z5033 u76 76),Z1296,Z1296⟩,⟨Z2144,Z6062,Z2144,Z2144⟩,⟨Z2906,(R Z6915 u82 82),Z2906,Z2906⟩⟩,⟨⟨(R u15 Z622 15),Z4144,(R Z7554 u88 88),(R u15 Z622 15)⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨Z2317,(R Z6211 u82 82),Z2317,Z2317⟩,⟨(R u63 Z3137 63),(R Z7042 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4464 u124 124),Z7654,(R u79 Z757 79)⟩,⟨(R Z1657 u88 88),(R Z5514 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2504,Z6422,Z2504,Z2504⟩,⟨(R u127 Z3262 127),Z7155,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z7289 u82 82),(R u1 Z43 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4929 u76 76),Z7802,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2009,(R Z5830 u124 124),Z2009,Z2009⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z406,Z3862,Z7470,Z406⟩,⟨Z1343,(R Z5051 u76 76),Z1343,Z1343⟩,⟨Z2170,Z6094,Z2170,Z2170⟩,⟨(R u113 Z2946 113),Z6959,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z688,Z4234,Z7580,Z688⟩,⟨Z1497,(R (R Z5233 u90 90) u124 124),Z1497,Z1497⟩,⟨Z2351,Z6271,Z2351,Z2351⟩,⟨Z3197,(R Z7083 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4530,Z7683,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1762 u100 100),(R (R Z5540 u90 90) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),Z6471,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R Z7178 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,Z7331,(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R (R Z4968 u76 76) u90 90),Z7840,(R Z1179 u88 88)⟩,⟨(R u38 (R u36 Z2041 36) 38),Z5853,(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R u63 Z2814 63),Z6690,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z470,Z3886,(R Z7505 u88 88),Z470⟩,⟨Z1394,(R Z5102 u90 90),Z1394,Z1394⟩,⟨Z2230,Z6135,Z2230,Z2230⟩,⟨Z2989,Z6989,Z2989,Z2989⟩⟩,⟨⟨Z716,Z4354,Z7606,Z716⟩,⟨Z1529,Z5292,Z1529,Z1529⟩,⟨Z2375,Z6342,Z2375,Z2375⟩,⟨Z3222,Z7106,Z3222,Z3222⟩⟩,⟨⟨Z948,Z4648,Z7705,Z948⟩,⟨(R u36 Z1824 36),(R (R Z5579 u90 90) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2550 49),Z6535,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,(R (R Z7213 u82 82) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3758,Z7360,(R u65 Z232 65)⟩,⟨Z1273,(R Z4995 u76 76),Z1273,Z1273⟩,⟨Z2115,(R Z5872 u124 124),Z2115,Z2115⟩,⟨Z2871,Z6891,Z2871,Z2871⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4106 u76 76),(R Z7527 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1410,Z5137,Z1410,Z1410⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6164,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3037 63),Z7015,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4410 u90 90),Z7632,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5441 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,(R Z6387 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3242 63),Z7127,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z975,Z4694,Z7739,Z975⟩,⟨(R Z1919 u102 102),(R Z5650 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2624 113),Z6563,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z7231 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7262 u82 82),(R u65 Z23 65)⟩,⟨(R u86 Z1053 86),(R Z4910 u76 76),Z7778,(R u86 Z1053 86)⟩,⟨(R u38 Z1941 38),Z5747,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6602,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3832,Z7420,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1300,(R Z5038 u76 76),Z1300,Z1300⟩,⟨(R u44 Z2148 44),Z6068,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2910 u88 88),Z6929,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z646 79),Z4168,(R Z7566 u88 88),(R u79 Z646 79)⟩,⟨Z1471,(R Z5190 u124 124),Z1471,Z1471⟩,⟨Z2328,(R Z6223 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3152 127),(R Z7049 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4472,Z7661,(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5519 u90 90) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),Z6435,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),Z7160,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3617,Z7300,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R Z4934 u76 76),Z7815,Z1129⟩,⟨Z2024,(R Z5835 u124 124),Z2024,Z2024⟩,⟨Z2753,Z6642,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7476,(R u65 Z434 65)⟩,⟨Z1364,(R Z5055 u76 76),Z1364,Z1364⟩,⟨Z2180,(R Z6102 u82 82),Z2180,Z2180⟩,⟨(R u113 Z2955 113),Z6969,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z692,(R Z4314 u90 90),Z7589,Z692⟩,⟨Z1503,(R Z5245 u124 124),Z1503,Z1503⟩,⟨(R u38 Z2357 38),Z6291,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3203,(R Z7088 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z885 u22 22),Z4540,Z7687,(R Z885 u22 22)⟩,⟨Z1791,(R Z5563 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2536 113),Z6494,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z7186 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3703,Z7336,(R u72 (R u68 Z173 68) 72)⟩,⟨Z1189,(R (R Z4974 u76 76) u90 90),Z7852,Z1189⟩,⟨Z2064,(R Z5858 u124 124),Z2064,Z2064⟩,⟨(R u127 Z2837 127),Z6698,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z478,(R Z4064 u76 76),(R Z7511 u88 88),Z478⟩,⟨Z1398,(R Z5111 u90 90),Z1398,Z1398⟩,⟨(R Z2237 u108 108),Z6140,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3008,Z6997,Z3008,Z3008⟩⟩,⟨⟨Z720,(R Z4364 u124 124),Z7611,Z720⟩,⟨Z1536,(R Z5301 u124 124),Z1536,Z1536⟩,⟨Z2381,(R Z6358 u88 88),Z2381,Z2381⟩,⟨Z3226,Z7110,Z3226,Z3226⟩⟩,⟨⟨Z952,Z4660,Z7712,Z952⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5584 u90 90) u124 124),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2570 113),Z6540,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3456,(R Z7217 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3763,Z7375,(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),(R (R Z5000 u76 76) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2125,Z5951,Z2125,Z2125⟩,⟨Z2880,Z6898,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4114 u76 76) u124 124),(R Z7532 u88 88),(R u15 Z531 15)⟩,⟨Z1414,(R Z5146 u124 124),Z1414,Z1414⟩,⟨(R u44 Z2255 44),(R Z6174 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3062 127),Z7021,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4416 u90 90) u124 124),Z7636,(R u79 Z744 79)⟩,⟨Z1617,Z5463,Z1617,Z1617⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6394 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z7133,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z983,Z4708,Z7745,Z983⟩,⟨(R u38 Z1925 38),Z5662,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2635 113),Z6568,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,(R Z7237 u82 82),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7270 u82 82),(R u65 Z28 65)⟩,⟨Z1063,(R Z4917 u76 76),Z7792,Z1063⟩,⟨(R u38 Z1945 38),Z5818,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u49 Z2706 49),Z6618,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,Z7434,(R u79 Z343 79)⟩,⟨Z1304,(R Z5042 u76 76),Z1304,Z1304⟩,⟨(R u44 Z2152 44),Z6078,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2917 49),(R Z6949 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4182 u124 124),Z7570,(R u79 Z657 79)⟩,⟨Z1481,Z5209,Z1481,Z1481⟩,⟨Z2342,(R Z6231 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z7057,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4500,Z7666,(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5526 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6450,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),Z7168,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7313 u88 88),(R u65 Z70 65)⟩,⟨Z1142,(R Z4958 u76 76),Z7821,Z1142⟩,⟨Z2029,(R Z5841 u124 124),Z2029,Z2029⟩,⟨Z2781,Z6647,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z3877,(R Z7491 u88 88),(R u65 Z446 65)⟩,⟨Z1375,Z5070,Z1375,Z1375⟩,⟨(R Z2184 u108 108),(R Z6114 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2966,Z6975,Z2966,Z2966⟩⟩,⟨⟨Z697,Z4328,Z7594,Z697⟩,⟨Z1510,Z5264,Z1510,Z1510⟩,⟨(R u38 Z2362 38),Z6306,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3213,Z7095,Z3213,Z3213⟩⟩,⟨⟨(R Z889 u22 22),(R Z4548 u124 124),Z7691,(R Z889 u22 22)⟩,⟨(R Z1813 u100 100),(R Z5569 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2541,Z6506,Z2541,Z2541⟩,⟨Z3324,(R (R Z7202 u82 82) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3733,Z7344,(R u1 Z200 1)⟩,⟨(R (R Z1205 u8 8) u22 22),(R (R Z4978 u76 76) u90 90),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5863,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),Z6706,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z485,(R Z4076 u76 76),(R Z7515 u88 88),Z485⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨(R u44 Z2243 44),Z6147,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3015 u90 90) u124 124),Z7001,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4374 u90 90),Z7616,(R u15 Z726 15)⟩,⟨(R u86 Z1546 86),(R Z5310 u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2390,(R Z6367 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3232 63),Z7116,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z965,Z4676,Z7717,Z965⟩,⟨(R u38 Z1874 38),Z5604,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2593 u82 82),Z6547,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3465,(R Z7221 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),Z3773,Z7381,(R (R Z268 u8 8) u22 22)⟩,⟨Z1287,(R Z5007 u76 76),Z1287,Z1287⟩,⟨Z2134,(R Z6035 u82 82),Z2134,Z2134⟩,⟨Z2885,(R (R Z6903 u82 82) u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z556 79),(R Z4120 u76 76),(R Z7543 u88 88),(R u79 Z556 79)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5174,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6194 u82 82),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u44 Z3085 44),Z7034,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z748 79),Z4426,Z7643,(R u79 Z748 79)⟩,⟨Z1630,Z5495,Z1630,Z1630⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6399 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7138,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1005,(R Z4716 u124 124),Z7751,Z1005⟩,⟨(R u38 Z1929 38),Z5702,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u36 Z2659 36),Z6576,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3536,(R Z7244 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R Z7249 u82 82),(R u1 Z9 1)⟩,⟨Z1037,Z4726,Z7764,Z1037⟩,⟨(R u38 Z1934 38),Z5729,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u36 Z2667 36),Z6590,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3816,Z7396,(R u86 (R u72 Z287 72) 86)⟩,⟨Z1293,(R Z5030 u76 76),Z1293,Z1293⟩,⟨(R u44 Z2139 44),Z6050,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2897,(R Z6909 u82 82),Z2897,Z2897⟩⟩,⟨⟨Z618,Z4138,(R Z7549 u88 88),Z618⟩,⟨Z1447,(R Z5181 u124 124),Z1447,Z1447⟩,⟨Z2295,(R Z6203 u82 82),Z2295,Z2295⟩,⟨Z3124,(R (R Z7039 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z753 79),Z4456,Z7649,(R u79 Z753 79)⟩,⟨(R Z1654 u88 88),(R Z5506 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2501 u108 108),Z6412,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3259 127),Z7151,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z7277 u82 82),(R u1 Z40 1)⟩,⟨(R u86 Z1122 86),(R (R Z4923 u76 76) u90 90),Z7799,(R u86 Z1122 86)⟩,⟨Z2004,Z5827,Z2004,Z2004⟩,⟨(R u113 Z2732 113),Z6624,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3859,Z7445,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1310,(R Z5047 u76 76),Z1310,Z1310⟩,⟨Z2167,Z6090,Z2167,Z2167⟩,⟨(R u49 Z2932 49),(R Z6956 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,Z4202,Z7576,Z671⟩,⟨Z1494,(R Z5228 u90 90),Z1494,Z1494⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨Z3194,Z7075,Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4522,Z7674,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5535 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),Z6460,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3666,Z7325,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1171,(R (R Z4964 u76 76) u124 124),Z7830,Z1171⟩,⟨(R u36 Z2035 36),(R Z5850 u124 124),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u86 Z2797 86),Z6664,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z455,Z3882,(R Z7502 u88 88),Z455⟩,⟨Z1390,Z5099,Z1390,Z1390⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z2986,Z6981,Z2986,Z2986⟩⟩,⟨⟨Z709,Z4348,Z7602,Z709⟩,⟨(R Z1522 u22 22),Z5288,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2367,Z6334,Z2367,Z2367⟩,⟨Z3219,Z7100,Z3219,Z3219⟩⟩,⟨⟨Z939,Z4638,Z7697,Z939⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5575 u90 90) u124 124),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2546 49),Z6526,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7208 u82 82) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3741,Z7352,(R u65 Z225 65)⟩,⟨Z1256,(R Z4988 u76 76),Z1256,Z1256⟩,⟨Z2110,(R Z5869 u124 124),Z2110,Z2110⟩,⟨Z2859,(R Z6887 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4098 u76 76),(R Z7522 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1407,Z5134,Z1407,Z1407⟩,⟨(R u44 Z2248 44),Z6159,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3025 63),Z7012,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4400 u90 90),Z7629,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5427 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u102 102),(R Z6375 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3238 63),Z7124,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z971,(R Z4686 u124 124),Z7732,Z971⟩,⟨Z1912,Z5639,Z1912,Z1912⟩,⟨(R u113 Z2621 113),Z6559,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R Z7228 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7256 u82 82),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R Z4906 u76 76),Z7768,(R Z1048 u22 22)⟩,⟨(R u38 Z1938 38),Z5739,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6596,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z318 15),Z3829,Z7412,(R u15 Z318 15)⟩,⟨Z1297,(R (R Z5034 u76 76) u124 124),Z1297,Z1297⟩,⟨Z2145,Z6063,Z2145,Z2145⟩,⟨(R Z2907 u88 88),(R Z6916 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z630 15),Z4146,(R Z7562 u88 88),(R u15 Z630 15)⟩,⟨Z1468,Z5187,Z1468,Z1468⟩,⟨Z2319,(R Z6218 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3139 63),(R Z7043 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4466,Z7657,(R u15 Z759 15)⟩,⟨Z1659,(R Z5516 u90 90),Z1659,Z1659⟩,⟨(R Z2505 u108 108),Z6423,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3263 127),Z7156,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z7290 u82 82),(R u1 Z44 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4930 u76 76),Z7805,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2013,Z5831,Z2013,Z2013⟩,⟨(R u113 Z2743 113),Z6631,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,Z7471,(R u1 Z414 1)⟩,⟨Z1355,(R (R Z5052 u76 76) u124 124),Z1355,Z1355⟩,⟨Z2171,Z6095,Z2171,Z2171⟩,⟨(R u113 Z2947 113),Z6960,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z689,Z4238,Z7584,Z689⟩,⟨Z1499,Z5236,Z1499,Z1499⟩,⟨Z2352,Z6272,Z2352,Z2352⟩,⟨Z3199,(R Z7084 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4534,Z7684,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),(R Z5541 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),Z6483,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R Z7180 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z7332,(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R (R Z4971 u76 76) u90 90),Z7842,(R Z1180 u88 88)⟩,⟨(R u38 (R u36 Z2042 36) 38),Z5854,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R u63 Z2815 63),Z6691,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z471,(R Z4050 u76 76),(R Z7508 u88 88),Z471⟩,⟨Z1395,(R Z5103 u90 90),Z1395,Z1395⟩,⟨Z2231,Z6136,Z2231,Z2231⟩,⟨Z2990,Z6991,Z2990,Z2990⟩⟩,⟨⟨Z717,Z4356,Z7608,Z717⟩,⟨Z1530,Z5294,Z1530,Z1530⟩,⟨Z2377,Z6346,Z2377,Z2377⟩,⟨Z3223,Z7107,Z3223,Z3223⟩⟩,⟨⟨Z949,Z4652,Z7706,Z949⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5581 u90 90),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2551 49),Z6536,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R (R Z7214 u82 82) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,Z7363,(R u65 Z233 65)⟩,⟨Z1274,(R Z4996 u76 76),Z1274,Z1274⟩,⟨Z2116,Z5911,Z2116,Z2116⟩,⟨Z2872,Z6893,Z2872,Z2872⟩⟩,⟨⟨Z512,(R Z4108 u76 76),(R Z7528 u88 88),Z512⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨(R u44 Z2252 44),Z6166,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3056 127),Z7018,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4413 u90 90) u124 124),Z7633,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5456,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6390 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z7129,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z977,Z4696,Z7740,Z977⟩,⟨(R Z1920 u102 102),Z5659,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2632 113),Z6564,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z7234 u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7264 u82 82),(R u65 Z24 65)⟩,⟨(R u86 Z1057 86),(R Z4914 u76 76),Z7779,(R u86 Z1057 86)⟩,⟨(R u38 Z1942 38),(R Z5748 u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6603,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3842,Z7422,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1301,(R Z5039 u76 76),Z1301,Z1301⟩,⟨(R u44 Z2149 44),Z6070,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2911 u88 88),Z6943,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z647 79),Z4174,Z7567,(R u79 Z647 79)⟩,⟨Z1478,Z5191,Z1478,Z1478⟩,⟨Z2329,(R Z6226 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3153 127),(R Z7050 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4488,Z7663,(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2514 49),Z6438,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),Z7161,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3618,Z7305,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1130,(R (R Z4935 u76 76) u124 124),Z7816,Z1130⟩,⟨Z2025,(R Z5837 u124 124),Z2025,Z2025⟩,⟨(R u38 Z2767 38),Z6643,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,Z7486,(R u65 Z437 65)⟩,⟨Z1366,(R (R Z5056 u76 76) u124 124),Z1366,Z1366⟩,⟨Z2181,(R Z6103 u82 82),Z2181,Z2181⟩,⟨(R u113 Z2956 113),Z6970,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z694,Z4318,Z7590,Z694⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨Z2358,Z6292,Z2358,Z2358⟩,⟨Z3208,(R Z7091 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z886 u22 22),Z4542,Z7688,(R Z886 u22 22)⟩,⟨Z1808,(R (R Z5564 u90 90) u124 124),Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z6495,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z7189 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3704,Z7340,(R u72 (R u68 Z179 68) 72)⟩,⟨Z1191,(R (R Z4975 u76 76) u90 90),Z1191,Z1191⟩,⟨(R u72 Z2065 72),Z5859,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u127 Z2840 127),Z6702,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z481,(R (R Z4068 u76 76) u90 90),(R Z7512 u88 88),Z481⟩,⟨Z1399,(R Z5112 u90 90),Z1399,Z1399⟩,⟨(R Z2238 u108 108),Z6142,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3012 u124 124),Z6998,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z721,Z4366,Z7612,Z721⟩,⟨(R u86 Z1540 86),Z5304,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2384,(R Z6362 u88 88),Z2384,Z2384⟩,⟨Z3227,Z7111,Z3227,Z3227⟩⟩,⟨⟨Z960,Z4662,Z7714,Z960⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5585 u90 90),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2572 113),Z6543,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3458,(R Z7218 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z244,Z3764,Z7377,Z244⟩,⟨(R Z1283 u90 90),(R Z5001 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2130,Z6030,Z2130,Z2130⟩,⟨Z2882,Z6899,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4115 u76 76) u124 124),(R Z7536 u88 88),(R u79 Z550 79)⟩,⟨Z1416,Z5147,Z1416,Z1416⟩,⟨(R u44 (R u36 Z2256 36) 44),(R (R Z6178 u82 82) u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3063 127),Z7024,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4418 u90 90),Z7640,(R u79 Z745 79)⟩,⟨Z1627,Z5485,Z1627,Z1627⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6395 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z7134,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z985,Z4710,Z7746,Z985⟩,⟨(R u38 Z1926 38),(R Z5691 u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3522,(R Z7238 u82 82),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3585,(R Z7272 u82 82),(R u65 Z29 65)⟩,⟨Z1075,(R Z4918 u76 76),Z7793,Z1075⟩,⟨Z1977,Z5820,Z1977,Z1977⟩,⟨(R u49 Z2707 49),Z6619,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,Z7435,(R u79 Z346 79)⟩,⟨Z1305,(R Z5043 u76 76),Z1305,Z1305⟩,⟨Z2153,Z6079,Z2153,Z2153⟩,⟨(R u49 Z2920 49),(R Z6950 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4184 u124 124),Z7571,(R u79 Z658 79)⟩,⟨Z1482,Z5218,Z1482,Z1482⟩,⟨Z2343,Z6244,Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z7061,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4502,Z7669,(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5528 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6452,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z7169,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7316 u88 88),Z88⟩,⟨Z1153,(R Z4959 u76 76),Z7822,Z1153⟩,⟨Z2030,Z5842,Z2030,Z2030⟩,⟨(R u86 Z2783 86),Z6651,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R Z7494 u88 88),(R u65 Z447 65)⟩,⟨Z1376,(R Z5071 u124 124),Z1376,Z1376⟩,⟨(R Z2185 u108 108),Z6118,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2977,Z6976,Z2977,Z2977⟩⟩,⟨⟨Z702,Z4338,Z7595,Z702⟩,⟨Z1512,Z5265,Z1512,Z1512⟩,⟨(R u38 Z2363 38),Z6310,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3214,Z7096,Z3214,Z3214⟩⟩,⟨⟨Z917,Z4550,Z7693,Z917⟩,⟨(R Z1814 u100 100),(R (R Z5570 u90 90) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2542 49),Z6507,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R Z7203 u82 82) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,Z7345,(R u1 Z201 1)⟩,⟨(R (R Z1208 u8 8) u22 22),(R Z4980 u76 76),(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2095,(R Z5864 u124 124),Z2095,Z2095⟩,⟨(R u127 Z2849 127),Z6707,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z492,(R Z4078 u76 76),(R Z7518 u88 88),Z492⟩,⟨Z1403,Z5124,Z1403,Z1403⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6148,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R Z3016 u90 90),Z7006,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4376 u90 90),Z7617,(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),(R Z5418 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2393,(R Z6368 u88 88),Z2393,Z2393⟩,⟨(R u63 Z3233 63),Z7117,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z966,Z4678,Z7727,Z966⟩,⟨(R u38 Z1879 38),Z5605,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2594,Z6548,Z2594,Z2594⟩,⟨Z3467,(R Z7223 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3774,Z7382,(R u72 Z275 72)⟩,⟨Z1289,(R Z5008 u76 76),Z1289,Z1289⟩,⟨Z2135,Z6039,Z2135,Z2135⟩,⟨Z2886,(R Z6904 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z557 79),Z4122,(R Z7544 u88 88),(R u79 Z557 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5175,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6195 u82 82),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3086,Z7035,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z749 79),Z4428,Z7644,(R u79 Z749 79)⟩,⟨Z1631,(R Z5497 u124 124),Z1631,Z1631⟩,⟨Z2454,Z6402,Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7144,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u68 Z1006 68),Z4718,Z7752,(R u68 Z1006 68)⟩,⟨(R u38 Z1930 38),(R Z5703 u124 124),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u36 Z2661 36),Z6579,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3543,(R Z7245 u82 82),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R Z7250 u82 82),(R u1 Z12 1)⟩,⟨Z1038,Z4728,Z7765,Z1038⟩,⟨(R u38 Z1935 38),(R Z5730 u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2669,Z6591,Z2669,Z2669⟩⟩,⟨⟨Z300,Z3823,(R Z7400 u88 88),Z300⟩,⟨Z1294,(R Z5031 u76 76),Z1294,Z1294⟩,⟨(R u44 Z2140 44),Z6054,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2899,(R Z6910 u82 82),Z2899,Z2899⟩⟩,⟨⟨(R u15 Z619 15),Z4140,(R Z7550 u88 88),(R u15 Z619 15)⟩,⟨Z1452,Z5183,Z1452,Z1452⟩,⟨Z2300,(R Z6207 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z7040 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4458,Z7650,(R u79 Z754 79)⟩,⟨Z1655,(R Z5509 u90 90),Z1655,Z1655⟩,⟨(R Z2502 u108 108),Z6416,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3260 127),Z7152,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R Z7282 u82 82),(R u1 Z41 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4924 u76 76),Z7800,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2006,Z5828,Z2006,Z2006⟩,⟨(R u113 Z2733 113),Z6626,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u72 (R u68 Z397 68) 72),Z3860,Z7461,(R u72 (R u68 Z397 68) 72)⟩,⟨Z1311,(R (R Z5049 u76 76) u124 124),Z1311,Z1311⟩,⟨Z2168,Z6091,Z2168,Z2168⟩,⟨(R u113 Z2940 113),(R Z6957 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z677,Z4206,Z7577,Z677⟩,⟨Z1495,(R Z5229 u90 90),Z1495,Z1495⟩,⟨Z2349,Z6260,Z2349,Z2349⟩,⟨Z3195,Z7079,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4524,Z7675,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5538 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),Z6466,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z7176 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,Z7329,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1176 u88 88),(R (R Z4966 u76 76) u90 90),Z7831,(R Z1176 u88 88)⟩,⟨(R u36 Z2036 36),Z5851,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2800 u102 102),Z6667,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z459,Z3883,(R Z7503 u88 88),Z459⟩,⟨Z1392,(R Z5100 u124 124),Z1392,Z1392⟩,⟨(R u44 Z2191 44),Z6131,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2987,Z6983,Z2987,Z2987⟩⟩,⟨⟨Z714,Z4350,Z7604,Z714⟩,⟨(R Z1525 u22 22),Z5289,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u38 Z2368 38),Z6335,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3220,Z7101,Z3220,Z3220⟩⟩,⟨⟨Z940,(R Z4644 u124 124),Z7702,Z940⟩,⟨(R u36 Z1821 36),(R Z5577 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2548 49),Z6530,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R (R Z7211 u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3747,Z7355,(R u65 Z226 65)⟩,⟨Z1259,(R (R Z4989 u76 76) u124 124),Z1259,Z1259⟩,⟨Z2112,Z5870,Z2112,Z2112⟩,⟨Z2860,Z6889,Z2860,Z2860⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4100 u76 76),(R Z7523 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1408,Z5135,Z1408,Z1408⟩,⟨(R u44 Z2249 44),Z6162,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3031 63),Z7013,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4402 u90 90),Z7630,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5429 u90 90) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u102 102),(R Z6378 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3239 63),Z7125,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z972,(R Z4688 u124 124),Z7734,Z972⟩,⟨Z1913,Z5647,Z1913,Z1913⟩,⟨(R u113 Z2622 113),Z6560,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R Z7229 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R Z7258 u82 82),(R u65 Z21 65)⟩,⟨(R u86 Z1051 86),(R (R Z4907 u76 76) u90 90),Z7769,(R u86 Z1051 86)⟩,⟨(R u38 Z1939 38),(R Z5741 u124 124),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2695 u124 124),Z6599,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,Z7413,(R u15 Z320 15)⟩,⟨Z1298,(R Z5036 u76 76),Z1298,Z1298⟩,⟨Z2146,Z6066,Z2146,Z2146⟩,⟨(R Z2908 u88 88),Z6920,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z634 15),Z4148,(R Z7564 u88 88),(R u15 Z634 15)⟩,⟨Z1469,(R Z5188 u124 124),Z1469,Z1469⟩,⟨Z2326,(R Z6219 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z7044 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4468,Z7659,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5517 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),Z6426,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,Z7157,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R Z7291 u82 82),(R u1 Z45 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4931 u76 76),Z7812,(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2015,Z5832,Z2015,Z2015⟩,⟨(R u113 Z2744 113),Z6638,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7472,(R u1 Z415 1)⟩,⟨Z1356,(R Z5053 u76 76),Z1356,Z1356⟩,⟨Z2172,Z6098,Z2172,Z2172⟩,⟨(R u113 Z2952 113),Z6964,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z690,Z4242,Z7587,Z690⟩,⟨Z1500,Z5239,Z1500,Z1500⟩,⟨(R u38 Z2353 38),Z6279,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3200,(R Z7085 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4536,Z7685,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1770 36),(R Z5559 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2534 113),Z6484,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z7181 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z7333,(R u65 Z129 65)⟩,⟨Z1181,(R (R Z4972 u76 76) u90 90),Z7849,Z1181⟩,⟨(R u38 Z2044 38),(R Z5855 u124 124),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2826 63),Z6692,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z472,(R Z4052 u76 76),(R Z7509 u88 88),Z472⟩,⟨Z1396,(R Z5104 u90 90),Z1396,Z1396⟩,⟨Z2235,Z6138,Z2235,Z2235⟩,⟨Z2991,Z6993,Z2991,Z2991⟩⟩,⟨⟨Z718,Z4358,Z7609,Z718⟩,⟨(R u86 Z1534 86),Z5299,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2378,(R Z6350 u88 88),Z2378,Z2378⟩,⟨Z3224,Z7108,Z3224,Z3224⟩⟩,⟨⟨Z950,Z4656,Z7708,Z950⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5582 u90 90) u124 124),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2568 113),Z6538,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R Z7215 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3761,Z7373,(R u65 Z237 65)⟩,⟨Z1277,(R Z4998 u76 76),Z1277,Z1277⟩,⟨Z2121,Z5915,Z2121,Z2121⟩,⟨Z2875,Z6894,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z518 15),(R Z4110 u76 76),(R Z7529 u88 88),(R u15 Z518 15)⟩,⟨Z1412,Z5144,Z1412,Z1412⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6168,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3057 127),Z7019,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4414 u90 90) u124 124),Z7634,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5460,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6391 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z7130,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z979,Z4698,Z7741,Z979⟩,⟨(R Z1922 u102 102),Z5660,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2633 113),Z6566,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R Z7235 u82 82),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7265 u82 82),(R u65 Z25 65)⟩,⟨(R u86 Z1058 86),(R Z4915 u76 76),Z7780,(R u86 Z1058 86)⟩,⟨(R u38 Z1943 38),Z5749,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6607,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3843,Z7423,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1302,(R (R Z5040 u76 76) u124 124),Z1302,Z1302⟩,⟨(R u44 Z2150 44),Z6071,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2912,(R Z6947 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z648 79),Z4176,Z7568,(R u79 Z648 79)⟩,⟨Z1479,(R Z5192 u124 124),Z1479,Z1479⟩,⟨Z2330,(R Z6227 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3154 127),(R Z7051 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4492,Z7664,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5521 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2515 49),Z6442,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),Z7162,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7308 u88 88),(R u65 Z66 65)⟩,⟨Z1133,(R (R Z4952 u76 76) u90 90),Z7817,Z1133⟩,⟨Z2027,Z5839,Z2027,Z2027⟩,⟨(R u38 Z2770 38),Z6644,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R Z7489 u88 88),(R u65 Z440 65)⟩,⟨Z1369,Z5058,Z1369,Z1369⟩,⟨Z2182,Z6107,Z2182,Z2182⟩,⟨(R u113 Z2958 113),Z6972,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z695,Z4322,Z7591,Z695⟩,⟨Z1506,Z5260,Z1506,Z1506⟩,⟨(R u38 Z2359 38),Z6298,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3211,(R Z7092 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z887 u22 22),Z4544,Z7689,(R Z887 u22 22)⟩,⟨Z1809,(R Z5566 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2538 113),Z6500,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z7191 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3706,Z7341,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1200,(R (R Z4976 u76 76) u90 90),Z1200,Z1200⟩,⟨(R u72 Z2066 72),(R Z5860 u124 124),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u127 Z2841 127),Z6703,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z483,(R Z4070 u76 76),(R Z7513 u88 88),Z483⟩,⟨Z1400,(R (R Z5113 u90 90) u124 124),Z1400,Z1400⟩,⟨(R Z2240 u108 108),Z6143,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6999,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z722,Z4368,Z7614,Z722⟩,⟨(R u86 Z1541 86),Z5307,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2386,(R Z6363 u88 88),Z2386,Z2386⟩,⟨Z3228,Z7112,Z3228,Z3228⟩⟩,⟨⟨Z961,(R Z4668 u124 124),Z7715,Z961⟩,⟨Z1871,(R (R Z5586 u90 90) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2573 113),Z6544,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,(R Z7219 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z247,Z3765,Z7379,Z247⟩,⟨(R Z1285 u90 90),(R Z5005 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2131,Z6031,Z2131,Z2131⟩,⟨Z2883,Z6900,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4116 u76 76) u124 124),(R Z7539 u88 88),(R u79 Z551 79)⟩,⟨Z1425,Z5169,Z1425,Z1425⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6186 u82 82),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R Z3068 u124 124),Z7031,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4420 u90 90),Z7641,(R u79 Z746 79)⟩,⟨Z1628,(R Z5492 u124 124),Z1628,Z1628⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6396 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7135,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z988,Z4712,Z7747,Z988⟩,⟨(R u38 Z1927 38),Z5694,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2647,Z6574,Z2647,Z2647⟩,⟨Z3524,(R Z7240 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7274 u82 82),(R u65 Z31 65)⟩,⟨(R u86 Z1110 86),(R (R Z4919 u76 76) u124 124),Z7794,(R u86 Z1110 86)⟩,⟨Z1978,Z5823,Z1978,Z1978⟩,⟨(R u49 Z2719 49),Z6620,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3849,Z7438,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1306,(R Z5044 u76 76),Z1306,Z1306⟩,⟨Z2154,Z6086,Z2154,Z2154⟩,⟨(R u49 Z2921 49),(R Z6951 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z659 79),Z4186,Z7572,(R u79 Z659 79)⟩,⟨Z1483,(R Z5220 u124 124),Z1483,Z1483⟩,⟨Z2344,Z6246,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z7065,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z4508 u124 124),Z7670,(R u79 (R u72 Z792 72) 79)⟩,⟨Z1712,(R Z5529 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6454,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z7170,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7317 u88 88),(R u1 Z104 1)⟩,⟨Z1154,(R Z4960 u76 76),Z7827,Z1154⟩,⟨(R u38 (R u36 Z2031 36) 38),Z5843,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨(R u86 Z2788 86),Z6659,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R Z7498 u88 88),(R u65 Z449 65)⟩,⟨Z1381,(R Z5088 u90 90),Z1381,Z1381⟩,⟨(R Z2186 u108 108),Z6122,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2978,Z6978,Z2978,Z2978⟩⟩,⟨⟨Z703,Z4340,Z7596,Z703⟩,⟨Z1513,(R Z5266 u124 124),Z1513,Z1513⟩,⟨Z2364,Z6311,Z2364,Z2364⟩,⟨Z3215,Z7097,Z3215,Z3215⟩⟩,⟨⟨Z922,Z4552,Z7694,Z922⟩,⟨(R Z1815 u100 100),(R Z5571 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),Z6510,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R (R Z7204 u82 82) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3737,Z7346,(R u1 Z211 1)⟩,⟨Z1235,(R Z4984 u76 76),Z1235,Z1235⟩,⟨Z2104,Z5865,Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6708,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z503,(R Z4080 u76 76),(R Z7519 u88 88),Z503⟩,⟨Z1404,(R Z5125 u124 124),Z1404,Z1404⟩,⟨(R u44 Z2245 44),Z6154,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3017 u90 90) u124 124),Z7007,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4378 u90 90),Z7620,(R u15 Z728 15)⟩,⟨Z1553,(R Z5419 u90 90),Z1553,Z1553⟩,⟨(R Z2395 u102 102),(R Z6371 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3234 63),Z7118,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z967,Z4680,Z7729,Z967⟩,⟨Z1885,(R Z5606 u124 124),Z1885,Z1885⟩,⟨(R u49 Z2597 49),Z6554,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R Z7224 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u86 (R u72 Z276 72) 86),Z3794,Z7385,(R u86 (R u72 Z276 72) 86)⟩,⟨Z1290,(R Z5009 u76 76),Z1290,Z1290⟩,⟨Z2136,Z6040,Z2136,Z2136⟩,⟨Z2888,(R Z6905 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R Z562 u76 76),Z4130,(R Z7545 u88 88),(R Z562 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5176 u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u44 Z2261 44),(R Z6199 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3087 44),Z7036,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z750 79),Z4444,Z7645,(R u79 Z750 79)⟩,⟨Z1644,Z5503,Z1644,Z1644⟩,⟨Z2478,Z6406,Z2478,Z2478⟩,⟨(R u127 Z3256 127),Z7146,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u68 Z1016 68),Z4720,Z7753,(R u68 Z1016 68)⟩,⟨(R u38 Z1931 38),(R Z5705 u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u36 Z2664 36),Z6580,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3545,(R Z7246 u82 82),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32581 ok32581)
