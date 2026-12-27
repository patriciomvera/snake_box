import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s23701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369916264488) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 756690505747988508) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553951382) (lf 119853210615884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 828739301813977100) (lf 1056891) (lf 1056891))) (node (node (lf 42334217805837) (lf 105564055797824) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416606373) (lf 92364077367336) (lf 12416606373) (lf 12416606373)) (node (lf 1827031) (lf 860288693293219852) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 120957285662756) (lf 3473693) (lf 3473693))) (node (node (lf 954848892909928580) (lf 9150341744470226436112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026797) (lf 864791188308672556) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040960235) (lf 15838576735) (lf 16040960235) (lf 16040960235)) (node (lf 3162451) (lf 15838576708) (lf 3162451) (lf 3162451))) (node (node (lf 1269911) (lf 927837185984806936) (lf 1269911) (lf 1269911)) (node (lf 59929625468997) (lf 9298023804341949300790) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 765703198936973320) (lf 16846315699) (lf 16846315699)) (lf 837759150552727568))) (node (node (node (lf 1597579) (lf 119857706909740) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 783712102170083356) (lf 129205167055019) (lf 129205167055019)) (node (lf 1794139) (lf 1135020364117311566) (lf 1794139) (lf 1794139)) (node (lf 2023647) (lf 945832893065248780) (lf 2023647) (lf 2023647))) (node (node (lf 9731956875) (lf 138549404860492) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 7822257249148155150376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 14966489108) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 90167738679332) (lf 3424553) (lf 3424553))) (node (node (lf 1269787) (lf 927820694518611984) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1080969471201902636) (lf 1564859) (lf 1564859)) (node (lf 62129722466349) (lf 1004418177973239864) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293533) (lf 909828284765143096) (lf 3293533) (lf 3293533))) (node (node (lf 4362346521) (lf 102259682131992) (lf 4362346521) (lf 4362346521)) (node (lf 1695889) (lf 8855392020763685584954) (lf 1695889) (lf 1695889)) (node (lf 16712130775) (lf 101159096745992) (lf 16712130775) (lf 16712130775)) (lf 107214597963800))) (node (node (node (lf 1105927) (lf 107214061436974) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 7600923335263932383260) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555817037) (lf 1135026961187078234) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249050865) (lf 9932668948) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805715085) (lf 1117012567442522202) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558553) (lf 1080956277062467624) (lf 35737953558553) (lf 35737953558553)) (node (lf 1941733) (lf 1004403882979688484) (lf 1941733) (lf 1941733)) (node (lf 3359035) (lf 91264028999718) (lf 3359035) (lf 3359035))) (node (node (lf 33537050976269) (lf 85768349646872) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 117654187327532) (lf 581699) (lf 581699)) (node (lf 7449927727) (lf 111057050353734) (lf 7449927727) (lf 7449927727)) (node (lf 3285391) (lf 111055641034812) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 119852807847960) (lf 1400995) (lf 1400995)) (node (lf 6241820755) (lf 9150512907644345892928) (lf 6241820755) (lf 6241820755)) (node (lf 8389615707) (lf 6125057699778824273932) (lf 8389615707) (lf 8389615707)) (lf 131954482479128))) (node (node (node (lf 5033271307) (lf 864793393975787578) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260774) (lf 8855392004271011168284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718491165) (lf 101161445556232) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326217) (lf 990873288056537108) (lf 3326217) (lf 3326217))) (node (node (lf 14161436819) (lf 963849490866044944) (lf 14161436819) (lf 14161436819)) (node (lf 16711688377) (lf 981877084186689576) (lf 16711688377) (lf 16711688377)) (node (lf 1974501) (lf 14966784056) (lf 1974501) (lf 1974501)) (node (lf 3260741) (lf 11946328114) (lf 3260741) (lf 3260741))) (node (node (lf 990879889489084564) (lf 95660598984728) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 50033081294923) (lf 1116988373153185838) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194349) (lf 801717702841434120) (lf 16175194349) (lf 16175194349)) (node (lf 3219847) (lf 120954064437316) (lf 3219847) (lf 3219847))) (node (node (lf 56628540153895) (lf 1135024762163740696) (lf 56628540153895) (lf 56628540153895)) (node (lf 64327135043605) (lf 954876376337989708) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 7748398199865981878284) (lf 68727329366109) (lf 68727329366109)) (lf 927848736091652124)))) (node (node (node (node (lf 155659) (lf 95668450738220) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 783712100156801052) (lf 11342766245) (lf 11342766245)) (node (lf 5839167513) (lf 136347495694412) (lf 5839167513) (lf 5839167513)) (node (lf 974959) (lf 76970377838604) (lf 974959) (lf 974959))) (node (node (lf 702640716170477700) (lf 1116998271643877440) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101167016476820) (lf 92365419544616) (lf 101167016476820) (lf 101167016476820)) (node (lf 876645) (lf 909804096918732812) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 828752495953510436) (lf 3408159) (lf 3408159))) (node (node (lf 5838921751) (lf 79169937834000) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860077) (lf 1135007169977434156) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943819) (lf 1004403883919212594) (lf 16040943819) (lf 16040943819)) (node (lf 3211609) (lf 129755928952906) (lf 3211609) (lf 3211609))) (node (node (lf 1237135) (lf 1116988373152940056) (lf 1237135) (lf 1237135)) (node (lf 12249124504285601153092) (lf 9150539923744552026166) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 112434676557187077582389332) (lf 11945787400) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 963877532305375248))) (node (node (node (lf 1409359877) (lf 136350381572140) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064422562) (lf 7084369465202851627036) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510733439179) (lf 9298122900026426048596) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 8707773006888699510796) (lf 2105473) (lf 2105473))) (node (node (lf 11745222795) (lf 1117005970372755534) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 864783492532666408) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925315) (lf 1004403881905946644) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 1062939679798427684) (lf 3391789) (lf 3391789))) (node (node (lf 10537361555) (lf 981863890047156240) (lf 10537361555) (lf 10537361555)) (node (lf 35738222010401) (lf 117653516156972) (lf 35738222010401) (lf 35738222010401)) (node (lf 139104396091627) (lf 4698136636) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408225) (lf 1062950674377506872) (lf 3408225) (lf 3408225))) (node (node (lf 6510092321) (lf 1135009369000722456) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 8855419042361449857082) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 115454224400392) (lf 16577781975) (lf 16577781975)) (lf 107215269134360))) (node (node (node (lf 4765048839) (lf 837769597188259894) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 9150449837458353291292) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 68725718605901) (lf 14965792776) (lf 68725718605901) (lf 68725718605901)) (node (lf 1157563659344281792) (lf 9933062164) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 5570207763) (lf 136352529055840) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 927833888658145320) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986798663) (lf 1004418176631062564) (lf 7986798663) (lf 7986798663)) (node (lf 3277117) (lf 11408998442) (lf 3277117) (lf 3277117))) (node (node (lf 85837127663781805736280084) (lf 92361929850904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 119853210615852) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287)) (node (lf 3482023) (lf 115456506216508) (lf 3482023) (lf 3482023))) (node (node (lf 55528357437477) (lf 138546787221528) (lf 55528357437477) (lf 55528357437477)) (node (lf 64327135158341) (lf 8855392024062220468288) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599019) (lf 738667309266403340) (lf 16980599019) (lf 16980599019)) (lf 138551552344088))) (node (node (node (lf 10403029131) (lf 981886984287633466) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 981870487116922908) (lf 1466419) (lf 1466419)) (node (lf 121510733455517) (lf 6375915528) (lf 121510733455517) (lf 121510733455517)) (node (lf 3457297) (lf 6272640672762163413028) (lf 3457297) (lf 3457297))) (node (node (lf 83418980732527781374738436) (lf 1134986279256260624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 1080956277062631464) (lf 1531963) (lf 1531963)) (node (lf 1876137) (lf 1564740) (lf 1876137) (lf 1876137)) (node (lf 3227975) (lf 111063023042616) (lf 3227975) (lf 3227975))) (node (node (lf 270363) (lf 5100634136) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 9298113871936450363438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 909804095508938760) (lf 1974509) (lf 1974509)) (node (lf 3473789) (lf 8707809069770579001418) (lf 3473789) (lf 3473789))) (node (node (lf 96218610196615) (lf 138546787385368) (lf 96218610196615) (lf 96218610196615)) (node (lf 120960574963860) (lf 1080977167783411788) (lf 120960574963860) (lf 120960574963860)) (node (lf 114852675792889672658419804) (lf 9395798028) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1080953531236483100)))) (node (node (node (node (lf 1204357) (lf 107215269134380) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 927827290380140572) (lf 1400875) (lf 1400875)) (node (lf 8120967253) (lf 1135043453861691468) (lf 8120967253) (lf 8120967253)) (node (lf 2105591) (lf 990868890009960460) (lf 2105591) (lf 2105591))) (node (node (lf 85771370446980) (lf 113262784528460) (lf 85771370446980) (lf 85771370446980)) (node (lf 11946721428) (lf 783718700582027304) (lf 11946721428) (lf 11946721428)) (node (lf 876579) (lf 1062926485121916940) (lf 876579) (lf 876579)) (node (lf 3522847) (lf 90164651655204) (lf 3522847) (lf 3522847))) (node (node (lf 14429642887) (lf 783705506442493968) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 954865381221548076) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 122607492431922) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 129757136912476) (lf 3391835) (lf 3391835))) (node (node (lf 1826959) (lf 100060658843672) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 864793388137316410) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566740) (lf 14764703752) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 89620666875928))) (node (node (node (lf 2483134469) (lf 837765199141748782) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 7084387479601361141788) (lf 33538124898341) (lf 33538124898341)) (node (lf 138003407855819) (lf 9150666041026793046100) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 1062926485658894348) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892968591) (lf 1080980469741125716) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 8855301938875533361192) (lf 135801968418983) (lf 135801968418983)) (node (lf 1597603) (lf 909808494965243924) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 101166210285606) (lf 3162419) (lf 3162419))) (node (node (lf 12550627475) (lf 819740897712504856) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 138546787221548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957302051044) (lf 122609103093828) (lf 131957302051044) (lf 131957302051044)) (node (lf 3514795) (lf 945857084602859576) (lf 3514795) (lf 3514795))) (node (node (lf 105563922071696) (lf 963875879145439256) (lf 105563922071696) (lf 105563922071696)) (node (lf 120410953392339) (lf 963875879145537600) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 1062960569982205960) (lf 2039929) (lf 2039929)) (lf 116561319460888))) (node (node (node (lf 22541666230281) (lf 927848737836482614) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142112669538808283150) (lf 963856087936237596) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725987057749) (lf 105014366601224) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 7748461254658811691028) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 1135043458626453624) (lf 10134659219) (lf 10134659219)) (node (lf 66524279021593) (lf 8855392010868080934952) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892519) (lf 1004418176765280294) (lf 1892519) (lf 1892519)) (node (lf 3440961) (lf 828755797709619242) (lf 3440961) (lf 3440961))) (node (node (lf 86322065875085) (lf 927833887449874456) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 138546787385388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040714415) (lf 1062964968028889170) (lf 16040714415) (lf 16040714415)) (node (lf 3228021) (lf 115454224416836) (lf 3228021) (lf 3228021))) (node (node (lf 10773348921001831055364) (lf 981901273039798296) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7852499029) (lf 8855401031261475225664) (lf 7852499029) (lf 7852499029)) (node (lf 16846315707) (lf 8117306059743079727116) (lf 16846315707) (lf 16846315707)) (lf 783715955829489692))) (node (node (node (lf 13624270987) (lf 1116999922454822970) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 1116978477548699676) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510666338460) (lf 120952655151112) (lf 121510666338460) (lf 121510666338460)) (node (lf 3178773) (lf 765702101170208804) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046451145187332) (lf 702640711807500304) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550665754) (lf 9298239969427482083368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2039977) (lf 13557555274) (lf 2039977) (lf 2039977)) (node (lf 3375437) (lf 557116) (lf 3375437) (lf 3375437))) (node (node (lf 516111) (lf 6442811416) (lf 516111) (lf 516111)) (node (lf 1053955576127045770) (lf 9150666020136072118318) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255348851) (lf 81368424022024) (lf 8255348851) (lf 8255348851)) (lf 3506559)) (node (node (lf 6715398561535624495238) (lf 756690502258327580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1761367) (lf 981901273039798348) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 129751768203276) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1134996726765027356)))) (node (node (node (node (lf 1204359) (lf 113262784528428) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 85768349777948) (lf 58827831877675) (lf 58827831877675)) (node (lf 1549304248956272724) (lf 9150539936938691559502) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056439) (lf 990868890010025996) (lf 2056439) (lf 2056439))) (node (node (lf 5301739535) (lf 119859854393420) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 819747497601056808) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990885) (lf 1004392886789505044) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 1062939679261229092) (lf 3260709) (lf 3260709))) (node (node (lf 1677893641) (lf 7822284257551779889168) (lf 1677893641) (lf 1677893641)) (node (lf 516155) (lf 105558217064492) (lf 516155) (lf 516155)) (node (lf 62129722712141) (lf 105015709040696) (lf 62129722712141) (lf 62129722712141)) (node (lf 3539291) (lf 97861232984114) (lf 3539291) (lf 3539291))) (node (node (lf 2214830097) (lf 1080963973643681816) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 9150449853951027707962) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798647) (lf 97861098684424) (lf 7986798647) (lf 7986798647)) (lf 13086588952))) (node (node (node (lf 4630814725) (lf 927837191689322542) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 837755299040804892) (lf 59927477723179) (lf 59927477723179)) (node (lf 9224371956933029609626) (lf 1117010363385905238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 765693305077186580) (lf 8657969249) (lf 8657969249))) (node (node (lf 1224996691971784716) (lf 1080981571400237142) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 954855485617045544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693605) (lf 1062930883168428052) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 120957419880486) (lf 3424567) (lf 3424567))) (node (node (lf 14698373275) (lf 927827290380009496) (lf 14698373275) (lf 14698373275)) (node (lf 140750441922720) (lf 116554675683372) (lf 140750441922720) (lf 140750441922720)) (node (lf 1957999) (lf 129749620613188) (lf 1957999) (lf 1957999)) (node (lf 3178861) (lf 115454224400444) (lf 3178861) (lf 3178861))) (node (node (lf 352291) (lf 1135012667535654936) (lf 352291) (lf 352291)) (node (lf 8929188018558074372242) (lf 1135012667535753280) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249018041) (lf 6567707499954620760076) (lf 17249018041) (lf 17249018041)) (lf 10939531288))) (node (node (node (lf 9740061028098951421958) (lf 1116992774085738550) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 96218744414351) (lf 1116978477548535836) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057693) (lf 1564680) (lf 68725987057693) (lf 68725987057693)) (node (lf 3383707) (lf 1062930883168141332) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 783705503086870544) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 963862685677174824) (lf 16711622839) (lf 16711622839)) (node (lf 16175128745) (lf 945860936517435434) (lf 16175128745) (lf 16175128745)) (node (lf 3547567) (lf 101167015591986) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 92365419511832) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736546106338197510) (lf 864786791067549742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 202317723713644) (lf 1062970465587028060) (lf 202317723713644) (lf 202317723713644)) (node (lf 3252619) (lf 111058459639876) (lf 3252619) (lf 3252619))) (node (node (lf 1026913085091496068) (lf 1135023662652096536) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7852433429) (lf 1116998268757999680) (lf 7852433429) (lf 7852433429)) (node (lf 2072701) (lf 765688906493804556) (lf 2072701) (lf 2072701)) (lf 864780749122306076))) (node (node (node (lf 1155085) (lf 954870336271843392) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 9298275991627431346204) (lf 12550824083) (lf 12550824083)) (node (lf 778331) (lf 765688908842614796) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 11006345252) (lf 3326229) (lf 3326229))) (node (node (lf 10537312389) (lf 756683907336044560) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078634) (lf 95663954444332) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315742763) (lf 14966997074) (lf 7315742763) (lf 7315742763)) (node (lf 3359055) (lf 950332) (lf 3359055) (lf 3359055))) (node (node (lf 1319063) (lf 819750793317302296) (lf 1319063) (lf 1319063)) (node (lf 42336231399437) (lf 7822284278442500816950) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 747687700647411720) (lf 7718199347) (lf 7718199347)) (lf 734172510832263184)) (node (node (lf 8486322024707295297670) (lf 7600815248872875294748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7986667591) (lf 1135023662652096588) (lf 7986667591) (lf 7986667591)) (node (lf 140754468946156) (lf 801717704183922700) (lf 140754468946156) (lf 140754468946156)) (lf 878301994170105896))))) (node (node (node (node (node (lf 155653) (lf 1116985077504344104) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 8855193845887406506012) (lf 31338833158153) (lf 31338833158153)) (node (lf 135254830145686) (lf 1117012562409111628) (lf 135254830145686) (lf 135254830145686)) (node (lf 1056879) (lf 7453313345080875483148) (lf 1056879) (lf 1056879))) (node (node (lf 81000834017453136196747268) (lf 107215269396544) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416606357) (lf 954855485616783400) (lf 12416606357) (lf 12416606357)) (node (lf 1827023) (lf 76972189777932) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 129753378816036) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 9297915697060171284496) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 100060658843692) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846266603) (lf 1564788) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 950340) (lf 3277139) (lf 3277139))) (node (node (lf 1269903) (lf 954858784151683096) (lf 1269903) (lf 1269903)) (node (lf 51132458639373) (lf 954863182198439990) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 11140382728) (lf 16309182643) (lf 16309182643)) (lf 864780748316999696))) (node (node (node (lf 1597587) (lf 10939531308) (lf 1597587) (lf 1597587)) (node (lf 129204361715851) (lf 7822203199355556839452) (lf 129204361715851) (lf 129204361715851)) (node (lf 104575551798932480008470554) (lf 963886874932985940) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023615) (lf 1062926485121712140) (lf 2023615) (lf 2023615))) (node (node (lf 9731956871) (lf 138551552344140) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730988573316399126) (lf 837761896110571560) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1892547) (lf 1004400583371014164) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 7748542328248197529636) (lf 3162411) (lf 3162411))) (node (node (lf 3959660571) (lf 8855391997673941401616) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 1116998268757737516) (lf 1564855) (lf 1564855)) (node (lf 68726792233005) (lf 105015709433912) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342685) (lf 945857082320977976) (lf 3342685) (lf 3342685))) (node (node (lf 6509830169) (lf 954865381221548056) (lf 6509830169) (lf 6509830169)) (node (lf 16174932113) (lf 9150539925943575281722) (lf 16174932113) (lf 16174932113)) (node (lf 16712130743) (lf 1062950674377408520) (lf 16712130743) (lf 16712130743)) (lf 102265520603160))) (node (node (node (lf 2617319431) (lf 1116988376039227438) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 7822284264148849655836) (lf 59927477723149) (lf 59927477723149)) (node (lf 68725987057755) (lf 1117024657037197408) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050817) (lf 111060607123476) (lf 17249050817) (lf 17249050817))) (node (node (lf 87970662170764) (lf 1135026963804553306) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023607) (lf 1116985074618302504) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876133) (lf 122606552842276) (lf 1876133) (lf 1876133)) (node (lf 3473723) (lf 91264163217446) (lf 3473723) (lf 3473723))) (node (node (lf 51131384569877) (lf 1080949679992307736) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 1080981565829988396) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 115455096930374) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 7785201724) (lf 3375473) (lf 3375473))) (node (node (lf 1466531) (lf 6443073560) (lf 1466531) (lf 1466531)) (node (lf 5704933445) (lf 9298086860234290741312) (lf 5704933445) (lf 5704933445)) (node (lf 8389615675) (lf 6272631652368769122316) (lf 8389615675) (lf 8389615675)) (lf 136350381572120))) (node (node (node (lf 2885804043) (lf 878307492936286266) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260750) (lf 9150539909450900865052) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 105181121531399715726983244) (lf 122607894986760) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3293453) (lf 1062930883168206868) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 79171279847440) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 8855419032465845207080) (lf 16711622825) (lf 16711622825)) (node (lf 16175112361) (lf 1564732) (lf 16175112361) (lf 16175112361)) (node (lf 3293509) (lf 12348522552) (lf 3293509) (lf 3293509))) (node (node (lf 990879889489084556) (lf 100059182366744) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385855918146) (lf 927837187193028654) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194349) (lf 828739301008310280) (lf 16175194349) (lf 16175194349)) (node (lf 3375485) (lf 129750157590596) (lf 3375485) (lf 3375485))) (node (node (lf 56628540203047) (lf 1135026961187029016) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510330785941) (lf 963883575726948428) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329366077) (lf 8117333081340843999244) (lf 68727329366077) (lf 68727329366077)) (lf 963877533110681628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 819740897712635932) (lf 12416524455) (lf 12416524455)) (node (lf 8120967255) (lf 138546787385420) (lf 8120967255) (lf 8120967255)) (node (lf 909407) (lf 76970512056332) (lf 909407) (lf 909407))) (node (node (lf 702640716170477700) (lf 1116999922857476160) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12349489316) (lf 1080956277062205480) (lf 12349489316) (lf 12349489316)) (node (lf 942181) (lf 945860934504169484) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 8707691955289546227748) (lf 3440927) (lf 3440927))) (node (node (lf 12282159251) (lf 79171280011280) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 864793387331960876) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943787) (lf 97860763222066) (lf 16040943787) (lf 16040943787)) (node (lf 3277145) (lf 120960372670546) (lf 3277145) (lf 3277145))) (node (node (lf 1564823) (lf 1135002771930857496) (lf 1564823) (lf 1564823)) (node (lf 12249052438445024641036) (lf 1116992771199860790) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13724936103172250681428) (lf 12348489736) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 107212048171024))) (node (node (node (lf 2483101701) (lf 138549404860460) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 819740899189112860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003542139091) (lf 1080980466318442580) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 909804098328018956) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892706443) (lf 1135020368882270286) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 7822284270745919422504) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925283) (lf 81370236354580) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 93469628776486) (lf 3457325) (lf 3457325))) (node (node (lf 10537361547) (lf 1116971880478933008) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 6443073580) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091621) (lf 129749620613180) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440993) (lf 101162854940728) (lf 3440993) (lf 3440993))) (node (node (lf 10805813393) (lf 105558217064472) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222141603906) (lf 1116994970223116346) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 120952453627912) (lf 16577781943) (lf 16577781943)) (lf 10939367448))) (node (node (node (lf 11208351879) (lf 878304194132918326) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9298023790048298139676) (lf 1433647) (lf 1433647)) (node (lf 51133398229021) (lf 76972189384712) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 801722102096216084) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 138549404860512) (lf 5570256915) (lf 5570256915)) (node (lf 35737953443865) (lf 9150512894450206359592) (lf 35737953443865) (lf 35737953443865)) (node (lf 6912794663) (lf 122606553301028) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 129753781469226) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 819747494782369816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940565911115702338) (lf 1135026961187029036) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040943823) (lf 990902975072010314) (lf 16040943823) (lf 16040943823)) (node (lf 3506545) (lf 1062970465587003452) (lf 3506545) (lf 3506545))) (node (node (lf 10773096719422698307588) (lf 954876376337989656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734814781461) (lf 9150539929242110165056) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599003) (lf 738667309400621068) (lf 16980599003) (lf 16980599003)) (lf 756694358065217564))) (node (node (node (lf 11476770955) (lf 102265520914490) (lf 11476770955) (lf 11476770955)) (node (lf 32439284424723) (lf 9150566931048665137180) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103053766813) (lf 111057050353672) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490065) (lf 91270471270436) (lf 3490065) (lf 3490065))) (node (node (lf 10182981046451145187346) (lf 6198808649475800924176) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 33539064487979) (lf 1116985074618466344) (lf 33539064487979) (lf 33539064487979)) (node (lf 2040049) (lf 778308) (lf 2040049) (lf 2040049)) (node (lf 3293511) (lf 120958627840056) (lf 3293511) (lf 3293511))) (node (node (lf 270351) (lf 116553870049304) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 963865984212058158) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 1062926485121237000) (lf 17248952557) (lf 17248952557)) (node (lf 3359103) (lf 1062960570519355466) (lf 3359103) (lf 3359103))) (node (node (lf 127005338443943) (lf 1117024657037197336) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295908500) (lf 1117005965339246668) (lf 14295908500) (lf 14295908500)) (node (lf 114852675792889672658288700) (lf 9395814412) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1080971123422527516)))) (node (node (node (node (lf 1335429) (lf 10939367468) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 954848888547016732) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510256153) (lf 7896161339924160348238) (lf 6510256153) (lf 6510256153)) (node (lf 2105583) (lf 76970512121868) (lf 2105583) (lf 2105583))) (node (node (lf 85771571798148) (lf 116559171977292) (lf 85771571798148) (lf 85771571798148)) (node (lf 12349374612) (lf 9150368779262130241576) (lf 12349374612) (lf 12349374612)) (node (lf 106994141370981130044981282) (lf 1062972117002059788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 909817289648930852) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 9150368766067990708240) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 102261024309292) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224444023324234301610) (lf 1004418177570586674) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440987) (lf 14764900444) (lf 3440987) (lf 3440987))) (node (node (lf 8191210140627507527822) (lf 954863182198259736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 7600923351756606799930) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023543) (lf 15838576648) (lf 2023543) (lf 2023543)) (lf 107212852920344))) (node (node (node (lf 4630618117) (lf 864786796906020910) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 837755297698627612) (lf 24741897609229) (lf 24741897609229)) (node (lf 9224371956933029675210) (lf 9298239993616737894484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 90169885884436) (lf 8658034801) (lf 8658034801))) (node (node (lf 7600842263877932630150) (lf 1117009268907638868) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 9150449844055423057960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 945837291984273428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 11140562982) (lf 3277107) (lf 3277107))) (node (node (lf 14698111123) (lf 837755296490422296) (lf 14698111123) (lf 14698111123)) (node (lf 106115624272032) (lf 954876376337989676) (lf 106115624272032) (lf 106115624272032)) (node (lf 138554573168874) (lf 115454224400447) (lf 138554573168874) (lf 138554573168874)) (node (lf 3539297) (lf 1062950674914705464) (lf 3539297) (lf 3539297))) (node (node (lf 1335331) (lf 105559559241752) (lf 1335331) (lf 1335331)) (node (lf 133605092925651) (lf 105559559340096) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131065) (lf 115456506216456) (lf 8121131065) (lf 8121131065)) (lf 117658683621400))) (node (node (node (lf 9739988966106397196292) (lf 963877534855512118) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852390) (lf 981870486714155036) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332555767837) (lf 122606552645640) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 702640708586242064) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404392) (lf 9150539916047970631720) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16040911015) (lf 12819185706) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 93463052255274) (lf 3473729) (lf 3473729))) (node (node (lf 121506572230805) (lf 954855485616750616) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 1117024657037197356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8855513644349823500462) (lf 115456506216511) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277173) (lf 129749620408388) (lf 3277173) (lf 3277173))) (node (node (lf 10773348923200854310916) (lf 116554675683352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6241820693) (lf 9150548936441364922432) (lf 6241820693) (lf 6241820693)) (node (lf 16846250203) (lf 6272640659568023879692) (lf 16846250203) (lf 16846250203)) (lf 819744752848519196))) (node (node (node (lf 11476885643) (lf 105564055633984) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 1134992876326617116) (lf 12550856883) (lf 12550856883)) (node (lf 138553297944732) (lf 129749620613128) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195157) (lf 8117333094534983532580) (lf 3195157) (lf 3195157))) (node (node (lf 10537312403) (lf 702640713149677584) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 9298275998224501112872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117024664420122792) (lf 13556768842) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3391821) (lf 13556596796) (lf 3391821) (lf 3391821))) (node (node (lf 778255) (lf 131948911886360) (lf 778255) (lf 778255)) (node (lf 1053962173196812426) (lf 9298276001523035996206) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 945837291111350280) (lf 7852679251) (lf 7852679251)) (lf 10939293740)) (node (node (lf 8486322024707362447522) (lf 6420223628153316507676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5839151175) (lf 116554675683404) (lf 5839151175) (lf 5839151175)) (node (lf 139105067180253) (lf 9396191244) (lf 139105067180253) (lf 139105067180253)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 116559171977260) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1080949679992438812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1549291054145634328) (lf 9298113889528636407886) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056431) (lf 1062926485121695756) (lf 2056431) (lf 2056431))) (node (node (lf 5301723147) (lf 13087014988) (lf 5301723147) (lf 5301723147)) (node (lf 65424633258023) (lf 8855256902879259574312) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 90167738662948) (lf 3309861) (lf 3309861))) (node (node (lf 3825410069) (lf 954842291477512208) (lf 3825410069) (lf 3825410069)) (node (lf 516151) (lf 927847081589604396) (lf 516151) (lf 516151)) (node (lf 62129722662989) (lf 101161445654584) (lf 62129722662989) (lf 62129722662989)) (node (lf 3178845) (lf 1062947375842558002) (lf 3178845) (lf 3178845))) (node (node (lf 4362346525) (lf 1116992771199516696) (lf 4362346525) (lf 4362346525)) (node (lf 13893197967) (lf 9298023806540972556346) (lf 13893197967) (lf 13893197967)) (node (lf 7986667575) (lf 945853783786012680) (lf 7986667575) (lf 7986667575)) (lf 95668450738200))) (node (node (node (lf 10000375941) (lf 963877534318641198) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 8855274910680699322396) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956382669815962) (lf 9150666042126304673878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 97866467393556) (lf 8657969217) (lf 8657969217))) (node (node (lf 1224996691971784712) (lf 1117010368419266646) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 963862685006004264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564549) (lf 122605479559188) (lf 7852564549) (lf 7852564549)) (node (lf 3473719) (lf 129753513033766) (lf 3473719) (lf 3473719))) (node (node (lf 8043618171440365453450) (lf 954848888546885656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119008) (lf 1080980466318344236) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211023) (lf 129757338239044) (lf 7584211023) (lf 7584211023)) (node (lf 3244397) (lf 120952453627964) (lf 3244397) (lf 3244397))) (node (node (lf 417827) (lf 113254932774936) (lf 417827) (lf 417827)) (node (lf 8929206032956583854226) (lf 7822347334334842257472) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754200477880) (lf 666609715228344332) (lf 140754200477880) (lf 140754200477880)) (lf 13087014936))) (node (node (node (lf 9740061028098951421956) (lf 1116999922186387510) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131403384971431) (lf 1134992876326453276) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718556749) (lf 778248) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211529) (lf 81371645575188) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 837748699420622864) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 8855401018067335692328) (lf 106115288719529) (lf 106115288719529)) (node (lf 2040039) (lf 12819251250) (lf 2040039) (lf 2040039)) (node (lf 3178821) (lf 11945869362) (lf 3178821) (lf 3178821))) (node (node (lf 121506840682637) (lf 1080956277062172696) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 9150449847353957941294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657395039200723052) (lf 738667307118723080) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3424633) (lf 990907372917112900) (lf 3424633) (lf 3424633))) (node (node (lf 1368103) (lf 117654187327512) (lf 1368103) (lf 1368103)) (node (lf 64327672045637) (lf 1135012667535917120) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084845) (lf 765688907030675468) (lf 68727732084845) (lf 68727732084845)) (lf 878307490923020316))) (node (node (node (lf 24740957921293) (lf 963875884313002048) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308986035) (lf 783718697226567720) (lf 16308986035) (lf 16308986035)) (node (lf 778327) (lf 12818939916) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 11006410788) (lf 3424537) (lf 3424537))) (node (node (lf 117108525670533) (lf 7895963147455695224848) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078618) (lf 1116988373152940076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449960523) (lf 14765514844) (lf 7449960523) (lf 7449960523)) (node (lf 3408207) (lf 573508) (lf 3408207) (lf 3408207))) (node (node (lf 1319055) (lf 837765192095219736) (lf 1319055) (lf 1319055)) (node (lf 59929625469003) (lf 864791190456238134) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880275) (lf 11006148616) (lf 16577880275) (lf 16577880275)) (lf 756694357259911184)) (node (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 5839052823) (lf 117654187327564) (lf 5839052823) (lf 5839052823)) (node (lf 140754468946140) (lf 7748434228663000907788) (lf 140754468946140) (lf 140754468946140)) (lf 837761900606865448))))) (node (node (node (node (node (lf 286725) (lf 1116999921246863400) (lf 286725) (lf 286725)) (node (lf 1333096278779019272) (lf 9150341751067296202780) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 6510272597) (lf 1135026961187029068) (lf 6510272597) (lf 6510272597)) (node (lf 1056863) (lf 8707691942095406694412) (lf 1056863) (lf 1056863))) (node (node (lf 86321394720907) (lf 1080969474624847936) (lf 86321394720907) (lf 86321394720907)) (node (lf 12013838485) (lf 963862685005742120) (lf 12013838485) (lf 12013838485)) (node (lf 12987084341976450695200) (lf 76972189843468) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 11006804004) (lf 3522845) (lf 3522845))) (node (node (lf 3691192343) (lf 783705503087034384) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 100062001020972) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906726091) (lf 950367) (lf 15906726091) (lf 15906726091)) (node (lf 3293523) (lf 15838576710) (lf 3293523) (lf 3293523))) (node (node (lf 1564827) (lf 963865983540641816) (lf 1564827) (lf 1564827)) (node (lf 59928551661581) (lf 1116992771199696950) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126035163082014898) (lf 93463052107784) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 878307490117713936))) (node (node (node (lf 7158066364012550996100) (lf 13087014956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167022219) (lf 783712103512260636) (lf 129205167022219) (lf 129205167022219)) (node (lf 104576584825608357357961242) (lf 8855401042256591503444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 7748542315054057996300) (lf 1958079) (lf 1958079))) (node (node (lf 11745239183) (lf 963883583041880142) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 8855274917277769089064) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892515) (lf 860288693830090772) (lf 1892515) (lf 1892515)) (node (lf 3260715) (lf 8117477209723059650596) (lf 3260715) (lf 3260715))) (node (node (lf 6107144219) (lf 963849491537641488) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 1135012667535654956) (lf 1564847) (lf 1564847)) (node (lf 110016382146554406048989228) (lf 122607895478328) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3318163) (lf 909828284765208632) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 102261024309272) (lf 4362346513) (lf 4362346513)) (node (lf 1974417) (lf 9298113878533520130106) (lf 1974417) (lf 1974417)) (node (lf 16577880279) (lf 129749620326408) (lf 16577880279) (lf 16577880279)) (lf 107214866432024))) (node (node (node (lf 4764803079) (lf 1116999921649516590) (lf 4764803079) (lf 4764803079)) (node (lf 11068532857727317475340) (lf 864776896805077020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332555816989) (lf 1135039055815114848) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018049) (lf 120956211920916) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 131952334995552) (lf 1204243) (lf 1204243)) (node (lf 31339772715033) (lf 1134999473396219944) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906676901) (lf 90166329376804) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 91264163282982) (lf 3506491) (lf 3506491))) (node (node (lf 85835946946058649289785356) (lf 1116978477548142616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 1117010363385823276) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 120952655151174) (lf 16175194347) (lf 16175194347)) (node (lf 3408241) (lf 945866977925742652) (lf 3408241) (lf 3408241))) (node (node (lf 1351717) (lf 131948912148504) (lf 1351717) (lf 1351717)) (node (lf 7852433491) (lf 7896161332227578953792) (lf 7852433491) (lf 7852433491)) (node (lf 8255135803) (lf 90169349013516) (lf 8255135803) (lf 8255135803)) (lf 136352529055768))) (node (node (node (lf 5033517067) (lf 102265520750650) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 9298113862040845713436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 105181121531399715726983196) (lf 6375899144) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3326221) (lf 8707773011286746021908) (lf 3326221) (lf 3326221))) (node (node (lf 15944596496389) (lf 1080943082922508304) (lf 15944596496389) (lf 15944596496389)) (node (lf 136902151184553) (lf 9150566937645734903848) (lf 136902151184553) (lf 136902151184553)) (node (lf 2040037) (lf 778300) (lf 2040037) (lf 2040037)) (node (lf 3342661) (lf 12348588088) (lf 3342661) (lf 3342661))) (node (node (lf 990878240020267148) (lf 102258474057752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99739700883462732043010058) (lf 954858784957300782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 76969840574472) (lf 1974511) (lf 1974511)) (node (lf 3391869) (lf 1062960569982206022) (lf 3391869) (lf 3391869))) (node (node (lf 88859811084653856798556166) (lf 131948912312344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14765695186) (lf 981897974504865868) (lf 14765695186) (lf 14765695186)) (node (lf 68727329235005) (lf 101164465455116) (lf 68727329235005) (lf 68727329235005)) (lf 89620667432988)))) (node (node (node (node (lf 1106053) (lf 102265520603180) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 864776894657429532) (lf 12416524453) (lf 12416524453)) (node (lf 6510272537) (lf 1117024657037197388) (lf 6510272537) (lf 6510272537)) (node (lf 115457138689183988937637950) (lf 909804095509331980) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 79174300680324) (lf 1135012670153392192) (lf 79174300680324) (lf 79174300680324)) (node (lf 12349489300) (lf 1116985074618040360) (lf 12349489300) (lf 12349489300)) (node (lf 942183) (lf 945832893937762316) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 828752499174735908) (lf 3473695) (lf 3473695))) (node (node (lf 14429642899) (lf 1116971880478507024) (lf 14429642899) (lf 14429642899)) (node (lf 35738221912093) (lf 102259682132012) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250187) (lf 97862910705714) (lf 16846250187) (lf 16846250187)) (node (lf 3293529) (lf 129756465823826) (lf 3293529) (lf 3293529))) (node (node (lf 1826967) (lf 837769590141796376) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601153036) (lf 9150666024534118629430) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13724918087124272316500) (lf 491528) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1116999919636250640))) (node (node (node (lf 4630585349) (lf 138551552344108) (lf 4630585349) (lf 4630585349)) (node (lf 1053944578863022218) (lf 7822239228152575868956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733439131) (lf 1117009263874277460) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 8707809035685718540300) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745222791) (lf 963886881576763476) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 7896071247040891846696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990851) (lf 122605479165972) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 765703200144965670) (lf 3359023) (lf 3359023))) (node (node (lf 12550643867) (lf 756690501989793816) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 131948912148524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063399416036) (lf 6375915588) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473761) (lf 1062950674377523256) (lf 3473761) (lf 3473761))) (node (node (lf 12953329821) (lf 927847081589604376) (lf 12953329821) (lf 12953329821)) (node (lf 102158438002440724053245970) (lf 1135009369001033786) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 129749620391944) (lf 16577650871) (lf 16577650871)) (lf 13086851096))) (node (node (node (lf 11208417415) (lf 864791194952532022) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 927827290380402716) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 81370235961352) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 7453286327881157722132) (lf 3187075) (lf 3187075))) (node (node (lf 5570453523) (lf 138551552344160) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 7896161319033439420456) (lf 66524816023593) (lf 66524816023593)) (node (lf 1958119) (lf 12819152934) (lf 1958119) (lf 1958119)) (node (lf 3375425) (lf 828755793951522858) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663780156267462668) (lf 864783491727163416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953868503918561476612) (lf 131948912312364) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040943791) (lf 1062960569982378058) (lf 16040943791) (lf 16040943791)) (node (lf 3539313) (lf 129750157590588) (lf 3539313) (lf 3539313))) (node (node (lf 10773348923201055662114) (lf 113256140750872) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 64327135158293) (lf 9298113881832055013440) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598971) (lf 7453223273088327909388) (lf 16980598971) (lf 16980598971)) (lf 878294296783290396))) (node (node (node (lf 13624254603) (lf 107214866743354) (lf 13624254603) (lf 13624254603)) (node (lf 63225878470707) (lf 9298140883638609985564) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103053717661) (lf 115455096930312) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522833) (lf 747687702123823140) (lf 3522833) (lf 3522833))) (node (node (lf 10182981044251920580612) (lf 702640709660016656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 1134999473396383784) (lf 32439015923739) (lf 32439015923739)) (node (lf 16712081577) (lf 1826884) (lf 16712081577) (lf 16712081577)) (node (lf 3162443) (lf 129754720993336) (lf 3162443) (lf 3162443))) (node (node (lf 778273) (lf 117653515894808) (lf 778273) (lf 778273)) (node (lf 1053962173398212802) (lf 9150548926545760272430) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2105585) (lf 76973598670856) (lf 2105585) (lf 2105585)) (node (lf 3383707) (lf 990907374527807570) (lf 3383707) (lf 3383707))) (node (node (lf 100616656707719) (lf 1135039055815114776) (lf 100616656707719) (lf 100616656707719)) (node (lf 120960574963860) (lf 1135020364117164108) (lf 120960574963860) (lf 120960574963860)) (node (lf 114852675792889672121417788) (lf 111060070252556) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1116982328255512604)))) (node (node (node (node (lf 1597573) (lf 13086851116) (lf 1597573) (lf 1597573)) (node (lf 25841543503883) (lf 963856087935975452) (lf 25841543503883) (lf 25841543503883)) (node (lf 8120868889) (lf 954876377143345230) (lf 8120868889) (lf 8120868889)) (node (lf 2105567) (lf 909804095509397516) (lf 2105567) (lf 2105567))) (node (node (lf 1171471) (lf 116561319460940) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 105012756643852) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 945846087204765732) (lf 3195173) (lf 3195173))) (node (node (lf 963870385950048390) (lf 7822239221555506102288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11658900734477227884572) (lf 1080966172666970156) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1941613) (lf 122607492825138) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 15838642284) (lf 3473755) (lf 3473755))) (node (node (lf 1318945) (lf 963870381587218456) (lf 1318945) (lf 1318945)) (node (lf 43435743043599) (lf 864793389479493690) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 950280) (lf 8121147479) (lf 8121147479)) (lf 92369915805720))) (node (node (node (lf 2483200005) (lf 878307492130979886) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 7600896313666168111132) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191345281055680184474) (lf 981902372954128470) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 91269397528596) (lf 8658034785) (lf 8658034785))) (node (node (lf 1187857) (lf 981902379597906006) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 9298023796645367906344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852630117) (lf 1004418175557320724) (lf 7852630117) (lf 7852630117)) (node (lf 3309875) (lf 11140628518) (lf 3309875) (lf 3309875))) (node (node (lf 12550627467) (lf 864776894657298456) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922744) (lf 113256140750892) (lf 140750441922744) (lf 140750441922744)) (node (lf 138554371817700) (lf 122609640030276) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162467) (lf 4698177596) (lf 3162467) (lf 3162467))) (node (node (lf 303139) (lf 1080969471201902616) (lf 303139) (lf 303139)) (node (lf 133605361361107) (lf 1080969471202000960) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515448) (lf 129750157590536) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 117660831105048))) (node (node (node (lf 9740061023700435124228) (lf 107214598307894) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 85768350040092) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725987057741) (lf 91265840758792) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 828743703081713684) (lf 3326211) (lf 3326211))) (node (node (lf 12013707411) (lf 756683904919994384) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 9298113868637915480104) (lf 12953526455) (lf 12953526455)) (node (lf 16577781927) (lf 860288695306485802) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 990885382684377130) (lf 3506497) (lf 3506497))) (node (node (lf 121506572230797) (lf 963862685005709336) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834057990151) (lf 1135039055815114796) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974385) (lf 115461539659858) (lf 1974385) (lf 1974385)) (node (lf 3309941) (lf 7785201732) (lf 3309941) (lf 3309941))) (node (node (lf 11342749829) (lf 1080980466318344216) (lf 11342749829) (lf 11342749829)) (node (lf 7852433477) (lf 9150566950839874437184) (lf 7852433477) (lf 7852433477)) (node (lf 16846250171) (lf 747674507984289804) (lf 16846250171) (lf 16846250171)) (lf 878301993364799516))) (node (node (node (lf 13624369291) (lf 107215269232704) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 9150666010240467468316) (lf 12282388627) (lf 12282388627)) (node (lf 138553297895580) (lf 14966226952) (lf 138553297895580) (lf 138553297895580)) (node (lf 3277077) (lf 97867541135396) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670547) (lf 9150287701274697891856) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109995) (lf 864786790262095916) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925227) (lf 14966931530) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 14764703804) (lf 3457357) (lf 3457357))) (node (node (lf 86441664369572614215221262) (lf 136347495268376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688581) (lf 837769591349788726) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679219) (lf 1062930883167813640) (lf 7852679219) (lf 7852679219)) (lf 95668450910254)) (node (node (lf 8486285992611741450374) (lf 7084306414808068325404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7986667603) (lf 1080980466318344268) (lf 7986667603) (lf 7986667603)) (node (lf 141304224653533) (lf 801717703512834060) (lf 141304224653533) (lf 141304224653533)) (lf 92369915838504)))) (node (node (node (node (lf 1204363) (lf 117658683621420) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 1116978477548273692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12691900407449786155032) (lf 981897974907617358) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056415) (lf 76973599129612) (lf 2056415) (lf 2056415))) (node (node (lf 5301723143) (lf 131954482479180) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855654) (lf 9150404808059149271080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876131) (lf 12819005460) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 909817289648947236) (lf 3326245) (lf 3326245))) (node (node (lf 3825410057) (lf 79171280273424) (lf 3825410057) (lf 3825410057)) (node (lf 516143) (lf 954868679756480556) (lf 516143) (lf 516143)) (node (lf 68727060930637) (lf 122607895085112) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244381) (lf 1062947375842623538) (lf 3244381) (lf 3244381))) (node (node (lf 6509830173) (lf 1135007169977434136) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 1135009369000869946) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130803) (lf 1062947375842476040) (lf 16712130803) (lf 16712130803)) (lf 107214061027352))) (node (node (node (lf 11074117765) (lf 981880387217866798) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 9297996768450533867548) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810525) (lf 1080983764853325914) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 101165002326036) (lf 8657838145) (lf 8657838145))) (node (node (lf 1224996691971768328) (lf 1135024766928781398) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 981877083783921704) (lf 1515577) (lf 1515577)) (node (lf 7852564517) (lf 12819136548) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 11141021734) (lf 3506487) (lf 3506487))) (node (node (lf 1286173) (lf 963856087935844376) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1117009263874179116) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 12818743364) (lf 7584210991) (lf 7584210991)) (node (lf 3309933) (lf 129749620391996) (lf 3309933) (lf 3309933))) (node (node (lf 1351843) (lf 116553870311448) (lf 1351843) (lf 1351843)) (node (lf 8929206034056095482002) (lf 7896134310629814681664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 7453151215494289850380) (lf 2056315) (lf 2056315)) (lf 131948911812632))) (node (node (node (lf 1138699) (lf 1135007172595253302) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 927827291588378652) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995575837) (lf 1826824) (lf 51132995575837) (lf 51132995575837)) (node (lf 3260681) (lf 909808493555908628) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 79169937670160) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 9150548923247225389096) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711999657) (lf 14966734898) (lf 16711999657) (lf 16711999657)) (node (lf 3195205) (lf 11945934898) (lf 3195205) (lf 3195205))) (node (node (lf 121506572181645) (lf 1116985074618007576) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 95663954690094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202318730371182) (lf 765688905285599240) (lf 202318730371182) (lf 202318730371182)) (node (lf 3449251) (lf 1062964968028782660) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 1080981565829988376) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995510293) (lf 9150666030031676768320) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732084797) (lf 765688907164893196) (lf 68727732084797) (lf 68727732084797)) (lf 89620667269148))) (node (node (node (lf 42333143965709) (lf 963877535526600768) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213598867) (lf 819747494782402600) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 9396019212) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 11006427172) (lf 3375389) (lf 3375389))) (node (node (lf 14295474325) (lf 756683908678221840) (lf 14295474325) (lf 14295474325)) (node (lf 1126004372998013082) (lf 1135002771930857516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8255266891) (lf 14967079004) (lf 8255266891) (lf 8255266891)) (node (lf 3457359) (lf 13556596804) (lf 3457359) (lf 3457359))) (node (node (lf 1564833) (lf 864786790262095896) (lf 1564833) (lf 1564833)) (node (lf 51132458688525) (lf 8855301946572114755638) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880243) (lf 828752495148040200) (lf 16577880243) (lf 16577880243)) (lf 89619861700624)) (node (node (lf 31338833174565) (lf 7895963154052764991516) (lf 31338833174565) (lf 31338833174565)) (node (lf 135254830145746) (lf 1117010363385823308) (lf 135254830145746) (lf 135254830145746)) (node (lf 139105000063196) (lf 8707664920497642422284) (lf 139105000063196) (lf 139105000063196)) (lf 864783498371137576))))) (node (node (node (node (node (lf 155655) (lf 1134999476013858856) (lf 155655) (lf 155655)) (node (lf 1333096278779002888) (lf 9297915703657241051164) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 8120885333) (lf 131948912312396) (lf 8120885333) (lf 8120885333)) (node (lf 1007727) (lf 828739305035202572) (lf 1007727) (lf 1007727))) (node (node (lf 86321394720901) (lf 1080971125838446656) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416491669) (lf 981877083783659560) (lf 12416491669) (lf 12416491669)) (node (lf 843877) (lf 122604942295052) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 828752495416639524) (lf 3359007) (lf 3359007))) (node (node (lf 5838675991) (lf 864770297587662864) (lf 5838675991) (lf 5838675991)) (node (lf 33539064438813) (lf 1116992771199516716) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906726059) (lf 1826932) (lf 15906726059) (lf 15906726059)) (node (lf 3342675) (lf 120959835799626) (lf 3342675) (lf 3342675))) (node (node (lf 1826971) (lf 95663954444312) (lf 1826971) (lf 1826971)) (node (lf 59929625468941) (lf 1135007169977614390) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867093) (lf 1062942977795899400) (lf 68727597867093) (lf 68727597867093)) (lf 954870333050617872))) (node (node (node (lf 1089541) (lf 131952334995500) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 9150368772665060474908) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 104576584825608357357895706) (lf 9150548947436481200212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 8117477196528920117260) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892722831) (lf 113262784675918) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 9150422822457658785832) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990891) (lf 828743701672427540) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 945846089486581796) (lf 3375405) (lf 3375405))) (node (node (lf 6107389979) (lf 9150548910053085855760) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 116553870311468) (lf 1581121) (lf 1581121)) (node (lf 110016824868412175078228012) (lf 6375899196) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375457) (lf 945857082321043512) (lf 3375457) (lf 3375457))) (node (node (lf 6509830161) (lf 1080966172666970136) (lf 6509830161) (lf 6509830161)) (node (lf 16107815056) (lf 981886979791339578) (lf 16107815056) (lf 16107815056)) (node (lf 16577880247) (lf 111055641018376) (lf 16577880247) (lf 16577880247)) (lf 105564055535640))) (node (node (node (lf 2617368583) (lf 1135002774548742190) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 8855301932278463594524) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 68725718605909) (lf 9298276037806919712880) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248952513) (lf 129752305074196) (lf 17248952513) (lf 17248952513))) (node (node (lf 3422724115) (lf 131954482479200) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 7822347321140702724136) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 122606552907812) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 101166478721066) (lf 3522875) (lf 3522875))) (node (node (lf 85837127537679366701088780) (lf 1134992876326060056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 1135024762163740716) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 129749620613190) (lf 16175194343) (lf 16175194343)) (node (lf 3457393) (lf 990902974870536252) (lf 3457393) (lf 3457393))) (node (node (lf 24741763391493) (lf 136347495530520) (lf 24741763391493) (lf 24741763391493)) (node (lf 51132995624981) (lf 954868680561950784) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599027) (lf 738667308729532428) (lf 16980599027) (lf 16980599027)) (lf 138549404860440))) (node (node (node (lf 9597722763) (lf 963877535123947578) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 9298122869240100470812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 139103053766869) (lf 14965833736) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375377) (lf 8117513229723985657876) (lf 3375377) (lf 3375377))) (node (node (lf 46731190542357) (lf 1116971880478343184) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998273120780456) (lf 9298140890235679752232) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711983273) (lf 1826876) (lf 16711983273) (lf 16711983273)) (node (lf 3162439) (lf 12348604472) (lf 3162439) (lf 3162439))) (node (node (lf 990879889489035404) (lf 105557411594264) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291233316286277107722) (lf 9150539919346505515054) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17248952557) (lf 76970377445384) (lf 17248952557) (lf 17248952557)) (node (lf 3416479) (lf 129750157590598) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 136347495694360) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960574963860) (lf 113256140750924) (lf 120960574963860) (lf 120960574963860)) (node (lf 68726792364093) (lf 9395732492) (lf 68726792364093) (lf 68726792364093)) (lf 107212853477404)))) (node (node (node (node (lf 1138821) (lf 105564055535660) (lf 1138821) (lf 1138821)) (node (lf 101166412513444) (lf 85767007600668) (lf 101166412513444) (lf 101166412513444)) (node (lf 8120885273) (lf 1135039055815114828) (lf 8120885273) (lf 8120885273)) (node (lf 2105595) (lf 945832893065166860) (lf 2105595) (lf 2105595))) (node (node (lf 85771571798154) (lf 1135014321366990912) (lf 85771571798154) (lf 85771571798154)) (node (lf 101167016476820) (lf 1134999473395957800) (lf 101167016476820) (lf 101167016476820)) (node (lf 942187) (lf 990868890211549196) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 990882084149493796) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 7822203192758487072784) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311917) (lf 927843783054671916) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846250155) (lf 97862910771250) (lf 16846250155) (lf 16846250155)) (node (lf 3359067) (lf 14093811794) (lf 3359067) (lf 3359067))) (node (node (lf 1564815) (lf 864791188308672536) (lf 1564815) (lf 1564815)) (node (lf 12249124504285601103884) (lf 9298239977124063477814) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724936101522781798484) (lf 557064) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1134996725959720976))) (node (node (node (lf 1409392645) (lf 819750800632234030) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 9150404801462079504412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139083) (lf 1135023662652194900) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 8707854071681992327180) (lf 8658067553) (lf 8658067553))) (node (node (lf 13892706439) (lf 116561319559252) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 864783493874843688) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 81370236370964) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 97867675353126) (lf 3457327) (lf 3457327))) (node (node (lf 14698127515) (lf 85764859985944) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 136347495530540) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135039063399416036) (lf 111057050353732) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490145) (lf 8707773031077955321912) (lf 3490145) (lf 3490145))) (node (node (lf 12953329809) (lf 954868679756480536) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020455122562727954) (lf 954868679756578880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 7785185288) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 113262784528408))) (node (node (node (lf 91269532598407) (lf 878307492667850806) (lf 91269532598407) (lf 91269532598407)) (node (lf 61026049810471) (lf 954848888547278876) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555767885) (lf 122605478772744) (lf 53332555767885) (lf 53332555767885)) (node (lf 3260675) (lf 828743699860488212) (lf 3260675) (lf 3260675))) (node (node (lf 82814444134824463330082835) (lf 1117024662070427760) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023577) (lf 954855486422417448) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023655) (lf 1004400584578973734) (lf 2023655) (lf 2023655)) (node (lf 3408193) (lf 828755794488393770) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663781805736230924) (lf 92364077334552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940561512599404548) (lf 136347495694380) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911023) (lf 1062972121162809418) (lf 16040911023) (lf 16040911023)) (node (lf 3178869) (lf 111055641034820) (lf 3178869) (lf 3178869))) (node (node (lf 88255274378863047984037892) (lf 963886874261880856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241820741) (lf 963875879816708160) (lf 6241820741) (lf 6241820741)) (node (lf 16846315739) (lf 7748371178268217606156) (lf 16846315739) (lf 16846315739)) (lf 89620667007004))) (node (node (node (lf 11476787339) (lf 1080966176089964602) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 1080949679992864796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138553297944788) (lf 122609640030216) (lf 138553297944788) (lf 138553297944788)) (node (lf 3391763) (lf 93469494558756) (lf 3391763) (lf 3391763))) (node (node (lf 10182981046450943836164) (lf 7084252365015470014480) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67623924949035) (lf 9150666016837537234984) (lf 67623924949035) (lf 67623924949035)) (node (lf 1974441) (lf 1826886) (lf 1974441) (lf 1974441)) (node (lf 3244363) (lf 12348981304) (lf 3244363) (lf 3244363))) (node (node (lf 221199) (lf 119852807585816) (lf 221199) (lf 221199)) (node (lf 981897982089117834) (lf 1116988373153349678) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990771) (lf 9932275720) (lf 1990771) (lf 1990771)) (lf 3408255)) (node (node (lf 100617059360903) (lf 1135043453861691416) (lf 100617059360903) (lf 100617059360903)) (node (lf 14765695124) (lf 963886874261880908) (lf 14765695124) (lf 14765695124)) (node (lf 114852565098911132447113276) (lf 120955675049996) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1116999920441557020)))) (node (node (node (node (lf 1138823) (lf 113260637044780) (lf 1138823) (lf 1138823)) (node (lf 32438613270539) (lf 981870486713892892) (lf 32438613270539) (lf 32438613270539)) (node (lf 8120967193) (lf 8855392031758801862734) (lf 8120967193) (lf 8120967193)) (node (lf 2105535) (lf 945832893065232396) (lf 2105535) (lf 2105535))) (node (node (lf 3154255887) (lf 117660831105100) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 7822239234749645635624) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 122604942688268) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 990882084149559332) (lf 3227941) (lf 3227941))) (node (node (lf 31337759285257) (lf 864770298393133072) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 1135009369000722476) (lf 532543) (lf 532543)) (node (lf 68727060930667) (lf 105015708975160) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490139) (lf 828760191998033970) (lf 3490139) (lf 3490139))) (node (node (lf 2214830105) (lf 100062001020952) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339946054) (lf 8855301948771138011194) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121147447) (lf 97860561813512) (lf 8121147447) (lf 8121147447)) (lf 10939105304))) (node (node (node (lf 4630683653) (lf 95668450983982) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 7822257242551085383708) (lf 33538124898317) (lf 33538124898317)) (node (lf 9224371956933029675162) (lf 1080981565830070358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 93468420816916) (lf 8658034753) (lf 8658034753))) (node (node (lf 1224988445433233416) (lf 117660831187030) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 927833887450169384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693637) (lf 990873288258060308) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 11140644902) (lf 3359031) (lf 3359031))) (node (node (lf 14698111115) (lf 85767007469592) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 963886874261880876) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138554573168868) (lf 120952655151172) (lf 138554573168868) (lf 138554573168868)) (node (lf 3309923) (lf 111055641018428) (lf 3309923) (lf 3309923))) (node (node (lf 319523) (lf 1116998268757737496) (lf 319523) (lf 319523)) (node (lf 8043744303020015894674) (lf 1116998268757835840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130745) (lf 81373255860236) (lf 16712130745) (lf 16712130745)) (lf 119859854393368))) (node (node (node (lf 9740061028098481635332) (lf 1080971125167358006) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 1080949679992700956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53332555702301) (lf 105014769303560) (lf 53332555702301) (lf 53332555702301)) (node (lf 3482023) (lf 81368424349716) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 79167790186512) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 8043744278822639026216) (lf 12416639145) (lf 12416639145)) (node (lf 1974503) (lf 93464864260138) (lf 1974503) (lf 1974503)) (node (lf 3522881) (lf 1062942978333311018) (lf 3522881) (lf 3522881))) (node (node (lf 88521223348365) (lf 981877083783626776) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 1135043453861691436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1657395039200723052) (lf 122609640308818) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342709) (lf 945866977925742660) (lf 3342709) (lf 3342709))) (node (node (lf 15369314469) (lf 1117009263874179096) (lf 15369314469) (lf 15369314469)) (node (lf 5704818709) (lf 1080969471202164800) (lf 5704818709) (lf 5704818709)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099)) (lf 837759151358033948))) (node (node (node (lf 13624500363) (lf 927848738507571264) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 9298239962830412316700) (lf 16308953267) (lf 16308953267)) (node (lf 794719) (lf 666609717040283660) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 101166076067876) (lf 3293461) (lf 3293461))) (node (node (lf 14295408787) (lf 756683905188560912) (lf 14295408787) (lf 14295408787)) (node (lf 855786745484361882) (lf 95662612267052) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315742795) (lf 14094426194) (lf 7315742795) (lf 7315742795)) (node (lf 3490125) (lf 15838576700) (lf 3490125) (lf 3490125))) (node (node (lf 1319067) (lf 138546786959384) (lf 1319067) (lf 1319067)) (node (lf 59928551710789) (lf 864791189114060854) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332403) (lf 81371645247496) (lf 8255332403) (lf 8255332403)) (lf 107212047581200)) (node (node (lf 8486322021408760414342) (lf 756690504405811228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839151127) (lf 1117009263874179148) (lf 5839151127) (lf 5839151127)) (node (lf 1153060609606910172) (lf 801717704049704972) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 783718705078321192)))) (node (node (node (node (lf 1335435) (lf 117660831105068) (lf 1335435) (lf 1335435)) (node (lf 102816082649227) (lf 1134992876326191132) (lf 102816082649227) (lf 102816082649227)) (node (lf 1549304248285167640) (lf 1117005965339394126) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023663) (lf 909804095509413900) (lf 2023663) (lf 2023663))) (node (node (lf 5301985295) (lf 136352529055820) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 9297978760649094119464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 9932890132) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 945846087204782116) (lf 3309863) (lf 3309863))) (node (node (lf 84626873552489231146975240) (lf 1116971880478769168) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 105559559241772) (lf 1581247) (lf 1581247)) (node (lf 68727060930605) (lf 945860937456959544) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277149) (lf 101159633649720) (lf 3277149) (lf 3277149))) (node (node (lf 2214797329) (lf 864793387331960856) (lf 2214797329) (lf 2214797329)) (node (lf 1974479) (lf 9298086856935755857978) (lf 1974479) (lf 1974479)) (node (lf 16712130791) (lf 97864319909896) (lf 16712130791) (lf 16712130791)) (lf 100066497314840))) (node (node (node (lf 11074183301) (lf 95668451147822) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723173) (lf 864776895462899740) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332555817045) (lf 1117012562409160794) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050873) (lf 9932603412) (lf 17249050873) (lf 17249050873))) (node (node (lf 9731956877) (lf 119859854442586) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558569) (lf 92365419806760) (lf 35737953558569) (lf 35737953558569)) (node (lf 6778560549) (lf 1004400584444756004) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 828753594928267302) (lf 3277113) (lf 3277113))) (node (node (lf 33537051025421) (lf 981870486713761816) (lf 33537051025421) (lf 33537051025421)) (node (lf 565315) (lf 1135023662652096556) (lf 565315) (lf 565315)) (node (lf 7449927759) (lf 14966227012) (lf 7449927759) (lf 7449927759)) (node (lf 3342701) (lf 7785185340) (lf 3342701) (lf 3342701))) (node (node (lf 1368227) (lf 117653516156952) (lf 1368227) (lf 1368227)) (node (lf 1744981) (lf 927847082797678656) (lf 1744981) (lf 1744981)) (node (lf 8389615731) (lf 8707529812508821061644) (lf 8389615731) (lf 8389615731)) (lf 131952334995480))) (node (node (node (lf 2885787659) (lf 1135014320695902262) (lf 2885787659) (lf 2885787659)) (node (lf 855780147877691534) (lf 954848889352650780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725718556701) (lf 122607492284424) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 945837291111743508) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 954842291477086224) (lf 14161240211) (lf 14161240211)) (node (lf 12953526441) (lf 9298122875837170237480) (lf 12953526441) (lf 12953526441)) (node (lf 1892521) (lf 12819300408) (lf 1892521) (lf 1892521)) (node (lf 3227973) (lf 129754318340146) (lf 3227973) (lf 3227973))) (node (node (lf 720662262378037388) (lf 1134999473395925016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 1080959575597350958) (lf 1663051) (lf 1663051)) (node (lf 202318730371180) (lf 9395339272) (lf 202318730371180) (lf 202318730371180)) (node (lf 3187075) (lf 115456506216516) (lf 3187075) (lf 3187075))) (node (node (lf 30239321546759) (lf 1117010363385823256) (lf 30239321546759) (lf 30239321546759)) (node (lf 64327672045589) (lf 9298239982621621616704) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926889558125) (lf 7453250294686092181516) (lf 70926889558125) (lf 70926889558125)) (lf 107212853313564))) (node (node (node (lf 42334217707533) (lf 981891934036115520) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929061901273685835922) (lf 864783491727196200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 801717705861644300) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 111061680865316) (lf 3391773) (lf 3391773))) (node (node (lf 14295408773) (lf 8855193839290336739344) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 837769590141796396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181262891) (lf 15839256684) (lf 7181262891) (lf 7181262891)) (node (lf 3539279) (lf 14764703812) (lf 3539279) (lf 3539279))) (node (node (lf 1826977) (lf 95662612267032) (lf 1826977) (lf 1826977)) (node (lf 59928551710733) (lf 9150449851752004452406) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 1062939679260966920) (lf 16846315731) (lf 16846315731)) (lf 783715955024183312)) (node (node (lf 22542605918217) (lf 8043537106642709839900) (lf 22542605918217) (lf 22542605918217)) (node (lf 122060220809366) (lf 1135024762163740748) (lf 122060220809366) (lf 122060220809366)) (node (lf 140754468831452) (lf 828739301277106188) (lf 140754468831452) (lf 140754468831452)) (lf 963877533915988008))))))
set_option maxRecDepth 524288 in
private def p23701 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x986192826084cf0c94133439d89060e72113c1c1044d08ae0e0822a84530704114443388fe10ca1b7c34706dd0db61a3836c856b0c8c15a42b986460ae215dc32305750bfe19082fe85f30c8417c42f786420bda0fbc1bf03ed07ce0df81f283f306fc0fc422d838208b21dec34907790ede1a483b683e306fc0f844038902100a200c48108010ace19182b2856f0c8c15b4f8586423e1213fc1c304fd08be0e0822e86e30d1c1b84373868e0dca1ddc34907750ff624083fc87ff12041ff4335863e0cd2199c31f066510ee23f843a886f11fc21b443588fe10d221cc47f0871411e2628feca063070481844b18962411a83dc1ad202d3ea62408fa89f5f0c8c7d74f9d837e3e7283cce8507c239ea3aec0c704de401c077467b8eba19ea83bc4d103ed1a263448174a0eb00dc1a8507381de41c680e83508d431d7435046b98eba1ae2837c58d20db0d44835c6e30ea941a60638b7ea0cf06b419c50658cee1d52831c04b20c207d212ec62704ba064a2e3c1c30b9a171c13f5061815a02a40124351867e0d4282fc0150936024a82ec3c507b20f5472f505b8b9611ac2fd43b986920ee282cc325014a3e8a82bc1bd09a23fd400681f6a0ab066c181812302911a160ce873302921b643424a958b9a0be24edc22105f1263e20a8411080e276a2a3c5470a8a12ca3adc75d0eb5252e4c78a95129a0b0c4a54a95859e0b2454a498f85a20b1c166898ea0a713442794e2b86ee0e1471550518c2218642fb4b7f867e00dc076901d06a10ee62c183b893372dfc4cd504f86920faa826c4810b52100a787cf031c920f2c78743b981c20ee2825c88b060621c2824c3470a2212ca823c4a3003607da17dc32105f52dfe5bf82cb05822a725bfcab3058a2dfa4cdc99b12ba0afc4db504581ae0eea821c27f004a087c09a82fca0831354269862684df06ec1374ba394c62e8c1818bcaa07f090c6e2503d8b9a0bea7e4c6411f910cde3218336a0770d241dc5039898a024a32fc7250cbd40de0df84d103e53e5e04b831b0a7a18e47eb855d0d5b3e5c3564257812e095a17ec32105f940d619085cd05f940ce0968162a063144403b822c84cb0c94132502f863e06b4199502d9bae379c11c8df0a0570984814c54f0a9a12ca717c3f3083d0d3619f834c9c3706e402f821c9c3340a470d8e1906ee38ba70dd02920560dd470d502b86f640a67148e2707023852813ce3d0232362a812c0332041408e0dc80650439408625b83528dc71c94371501f9f4e03b233bc7250ced407637286798d9619e280dc4c109a2076280cc53d063a025c12a50178c860ce2197c62f062e06a4187832ea02b14f428f855aa02718c4196501188ee18e4242500f835e0ce27dfc4b500563efa806c4b50bc6149a805c6a30d2540262ba83d9018e03b413790078d6219c2802c1d90c7e189a801c5b70b72189a800c11907b203b2358c75f0d613ffe7ff851f0a42302a7ffcb2b0a3a2d4274dc1191c813a6674c84bd09723d8a74cce99096a3a6a7fece7b03fe3ad27fdc0e107790a7e18d829e9ff3196c36e4ff7880a10344de4ff58986024a7e6c3171f993fce016834e9fe3101420689d89fdf130c7f6c03d01253fae036836e9fd3120429b80250252064a7f3c6cd1fcb1db4356414788ee12140a38fe38e5219fe3b3867e83b317242e384b2812706f40ec408f811e003c04941f5837e07d27f0c06d06e10cee18f864505ba0cea7efc50d06e20db400f85cf09653f7618f833a9fb704942134fd98a7a15727ebc53d03ba095a7eac06d06e53f4e26085050a613f4623b81a91f9a12147e7c6d50e5f1cc43974fcd83520cc27e5c03b01a600927e4c5450c4d059e05281af018505960b2817702cd3f1e1f080c701dd3f1616582c516ed3f0e265804906b53f0602a86958d2a196e3b0865a9f7f06d411f81d29f7b19042fb41d1836a07427ddc73b0d2d3ee62f083df0b1d3ede0da823103a53ed6044815102ae064a7d9c6df0e771d6439d4fb18bc6163a328c6510ea6163a7d7c5ad02260ada376c6ed0ebe1b6a7d6c4bb006e0f841a94fab879a03240774fa98b5a044c2004fa78d3219d63a086749f4b05ec0bc82650c3e0ae27d1c54904c93e862e584369f3f01ac0444f9b868e3e6a7cec4d104160aac02681f69f37144403b8370800b00140018f9a81a7034c068819284c70c9413145ff890615441ce45fd8bfa183c2ff4f9b8aea09ba7ccc69f0dd71c943754f978eda1d0a373c75f0dd9193632686e69f2700140018f928deb1d2437a46a38ebe1a8a7cac37b1dfd1c0e32887029f270bac2ba82708d6719443594f918c5a157212fc32504bd3e3e0d1847700a212147c6c0bd1f171cb4334c7490cd114de0868111004914ce29b84970a65042e087810b00490ce618f83389f13172c09784369f0f025c05d4f85835a0ce20b8c17102de170c17985ed1f071b043b687628cb30c5c19746578a7a18e423c8097034e1214393872d0cb2195c38786690e8e109c05c837f0ab53e066eb82411d953dfe6e28e831efb08ec7374f7b8826104420289de9e5f05e40c0816297fb271c604840d17f93c967bd8f2f070a3c927bdc37f06f23ca27bcc17b0306058a0e7c1b5039d3dde30b860f025a0bea7bac6170c2a3dce025804d0325399e1e183cf1ccd3dc612182391bad3dbe11c823f1cdd) (q (ReplayFast.packedGroup 6 0x431c88490a4a2530664316807d21e1449e04c8199224b431c7c5cf8b017143ce31c81a721e507be05681ef04c91a2e34580b8a2470ec420051178aa2445a890c19d218d447e2e085ec8d8b1b140a4511d8226100a885c451221505c61098170a14b18bc852511ba0c2099288cc349068e10d288bc0b104c944560968160a22718b40cc851f00f64002888c6870dfd443e16d8fdd221b184430991068d8b1a0c362510b8a3e18bc83e902122131cb43038fda9f3f00ec7cf501580a24052179c2f3084e1b2c362510783ce09940c482b8a20b0ec47d450438162410a332c6650dc9437619090dca2070c3487d508d83524232880c0d9004942a611582270a2242a287fc3ad1f16432287ec7110e5143ee32c814b21f31a0c36a50f7813202e287ad0b306a143ce29d8099200143c628e90cca1df1cbc1d6500f8c8e403a7f4c0871fd1430609190c08d5b1ab42ad412b825204ac01250c18616430280bc1af202d1a2e334868aa1db1c4437d50eb825a40d239fc6650e7d43a6318830f216d439e1098ec8a1cb0de478050e38b4a189a870c36121bf150c1cc50dd8ba20bec2bec57d0c4d436e0d690d98c8e0ce286bc543043940ce0d69032a1ab184c13250d38066020a868d0d107060df477e50d19dfe0de478350cf8baa0bf2866c0970a7a4002865c3110c62196210dc199218e0c2c10d50c9812e02e2863c4590c5e0eb2862c61b05f9430e09190c18b860bca85fc507045142f631890bb8cb217b485cc7370d9d42de0d2807f2155157e04a816f0abd408631c902120f942c603d90b0a16b097c132854d045942ce34e86e4a163025c10980b9203242be7f28666a0ff17141b084269f73042c15c459988b214922a0c5d7087514960ce807b20fa41fc396816f0cd202e210dc5c302460c6422c862f033a11dc39387290d8219fc39b82f305e205240a585ed0bd63ee402f84f90aea031c03e85250e721a8c3588493043609bc2cc85410d1d42b601d808aa157196484b80b884fb1744098827d05fd42a609c84388d03052c34080b8a14f18bc22a8523214b40841d650a389a207d2850d0970cb1423e09784389f773eec293507f833a423a3b1c5c30ede14f410987431fca1b0483f821c82e3170c2f681710ec63f9410e509f8272175c21c455f85e6084413145598abe180c2ac509d833a0eb284dc19b213318ec32c50978cd61b5284ac48107623e22849c0a504c5424631e8658a11f41f47f1814aa11b18f432c8fcf9f9e0eb2845c7410ab94226091814aa10f41ac2c8508580da0242841c6d70e9942061ea8ee4a0ff05bc1795077875a41be397874aa0c7152413150438aa2098a787d05d1e1d40fe6c783d51b2919b605d866d0ab91a063348680a0571c0c37050258b821092810c5ed0e6e1ca280dd07d202b3e2c05d468d835a3f72329c6530d19404e26084f29f1b3e3483e500982ea1a42800c0b90ab619b6336874c9fe712ec8374fdf9cf612ec7424fdb8e82156a7e8c54904c13f2636387329f8f1b041784fb98bd612d42f64fb78386410a12ec32504b93ed601d8fb48caf110432b4fa5837e41da4edc3252055266e0dd9008828f06740a3494b837e418a3b8c02920011dbe31690148edb12d47dc476b897a3ec23b3c3171fa11d9619289da8ec30e1481245c98b923f223afc23f207d095e18e82568eb3252c4cd4753837e406a3a4c31720251d1e19f90208e630cfc7f9472588f23f6a38bc17d1f491b6625e8fb6890b0d1c7ef4331806e3f1a0e5c63f0bf506d60da81ca84ab0c5c198421d863a09520dcc1b90439086e0dc821a86d30d0c1b443ad88ee12121adc34106b50a8618d82a083cb06dc0f24251863a0942151c31b05450a7618d829c84a70c7412941cd836a07320e9c1b503a509c60dd8270865b0c5c196432b862e0caa1a7c33f069d0d2e19f834a86a70cfc1a94345868a0eb21abc34106ad0d661a0835886bb0d041ae43ab868a0eaa211c4790845109e23c8426873311f41cc46878db21a1a36bc6d90dad1b1e36c86c68cdb1b6433641758e6205d2341c7310d051bde39886f68d971cc438b466b8e6219aa005c6cb00151a76365869c8ccb1b2c33246618d961982329c7250ca51c8639287208e1b1c9438646638e4a198a382c7250e091d063a487468dfb1d2437e46af8e921aba355c7490d55033e3b380ce8e6f1d9c3b247118ece1c42379c7670de51aa63b386a88d1f1db434746558eda1952387c76d0e1d1be63b686f88d831db436046b78eda1ada39ac7410ea51c7e3a0871e8e171d0438546c98e821b2235fc7410d7d1c763ac871c8ddf1d6437747098ec21c22249c75f0925192e3af864a8e031d7c380460d8ede1832348c7710c191a3e3b5860c89271cd4249468d8e6e124a0bac68f02e91a2e34681748d0f1a440ba466f8d1605d232ac68702e9033e33780ce8017195400546538ca6002a327c64f0015192e325800a85e30c6417842f386320bca212c47908490e5e23e839686cb0d0c1b2436786860d9a1b1c34306c50ebe1a283ae9ccf0f5c73350578412415a54ac32115293e8623f8fa0866f0c7c19b50498382412281ec321207941161a49044a0fb069c8084fcd8c7a3f32811c4ff20453fae1a38fea9ff7160c7fd4fd5868e3f527d6c33f1f593f861a38fe09f870d047e14fa3864a3e8a7c4c46b1f11) (ReplayFast.packedGroup 6 0x1b4a2f5d0b90bd50ede240847f01ae0eda68cc575018e0d4436d86e50dc21ac433c8d189ff70d247fd51db8bae04e417e50bb86220c2c4cf400589761d3c3aa86b10dc600141a850078c62170485d45778aee170c1384927818e15d4076900704e12496492892683cb01240f251d989a2466a382c7050d69475e11e81d2a3ab172c21951d38a0e14c28e8c50506e146e64de841717e546c62888372a33b04bc21d4fab808a0d62640cc8102821d5433b8faa9c3713e411d8e1aa3370a940fb51938b9a17e28c8c70721f719e407650f5870a0d3a7d8c6190c2217e26aac01d012134f621490449a4700e48b24d1f842a0a4268cc73504e20cc4329c30b0b1d07860db81df03c2194a68bc19b21f533661a986e50d3a074a66ac4bf194b00e48ce4c9b86ee13dc2934009801209c258bc311162d018e836858e808f06dc0318047001508be7fc8056842b08bc10a8cbc98af192c3384215842a0a1469191990502340c62b8d19194a347c68b803707c241b46404c579a0608541428d23233233a464e8cf719c603241f080371902466c3aa42159a0633a467f8d23232646641428281042a326c66c8cd5006e0f840648d3d01da045c62b4d3d8ae60f8433b87550b1e17644bcc5690a65085666f833f193a33dc01b83e10ae6032464e8c51036e0c8c1928c590086045c076897d0ce246443258963042a25e2691cd03097633a2117c22f097e12f469e4c95803a00440464c8b80220074045422f99d208bc64e8c7b1a0600e48cc8c9503a6322c67b4c95a32a334c1188ce2991715cc1e680c90d261a6c34c87010cee1cd41a280ed081e1632640c3cd17bb15cc7d8422f99d20a0c6288039045e1d5c34e81d103fa337a117c283237215bc8cc822f1916325464083c917b908be14191b9094e46646aa91d1045e348c87a85b319a943d687a85b31a2d43d601c90f50db1348e01c8c512362348a117c321064a08ba8e8d1991aaa00e462891d1236307f48d84d5587aa0f0c6aa51d1850646e42b78d230b1a0a0c8cc8d230792347a8e6c3d706a146fe12081ce999b007413f4c51999a0c8c1929037041246fc67491cd007200b462851cd86460c9481b8209239a32f28e7c5691fa5473625f8323064a13440fc8041206e07ec0e8869b0cbe468462c51cb823a46ca8e4cff906a1471e0ae8090a38b00e487a81cea38700b41a88ff900a9470601c91b0a37f0c8c19290370416337a8dec2c9059e2c028d2c32106460c9411491a5044d19be35c866ea377125424f8530a3730c8419191b781aa09fa8dac5051fc141a61f09068a367011402b51b1a1ea0742117c06b045d46be2888077045d2ff65fe8bfb01be26fa8d6c9c7235746ac5c24bfd87e22ff4205840f138546ae16082c9176d30d620b8c348caf049c2e286569257005c0464925881e105c4924927924e239c206892a8d2b1a540e751a98cea03b28d3c11900ad469624f801703f1468e00b808aa343047402b519f80c21a6c3318082a33b43d40e94fd588523f528cdc677023603b2585c30b161546661908323232f03842c1827e97bb16cc2c64b7d97ba0b245be497d86420c9418f899f12fa084c4b3519586420c948c54b0796460b04583519386420c9485f519185860b0407690650b19463e02f8082a31b0bac27c8e1aa31701ac113435b808a0d6a7d3c03501da3e9c0e851898af203341a246238c2e188c2dd518783a616348c2c7350d31460e2ba858c86330c642e1868ea3031adc366517f8c7642ae0d290aaa2fb00e41a5917ba166073a2c0c1c1037e09822bec5810af945e62e185ec836b00d40da51778a0e14b286fc09f21bd45d639786cb075a05a421351738056080c25e917180ae1a540e8516f9ff20d328b6c1390bae10da8b5c63f0b7545a605080a30049425e84b825485e3048c2e182f0a1ef18bc22183ac9eeb184c7ba82648b37069c87b41098b360424150515b835e455e17291469f0b099485a86131f09440618982132185059e0d780a502ce456c1314167a2ce0b540d79163074a02940b3915d22aa0ce403581af063e455c03580a5010e4404096822d092e414a8b3c1af0665459625f8350a2c70b848a3c6451fb9440625886150c1e3dd40c981f72202451a8b0c2d50665457e085802504ea0ada8aec26522b7184c19c51598a6e100a8abc091001a3e927e5c06b03823f2a8a7c06b012116d62cb82c90b693ffe8a78fff169945560d782df0665454e16481050b2e0a828a8cde5048239da8a7cfff188a148c603514d810237c2880c1c1043e440417d4c23881e1054611514ba2962d2c2228a1ea297110c22c8a16a29340c40e0843b00e604cc11684a90049451e24f822ca28b04a40af40df882e2ff206dc0df01b6064a8a1c40b12794506290851d16ad29b622a8457088229b289fc9770a3a25ca89bd1370a4227b289ec3b107f944ee89d845508b224da89dc9c908ae251a89cc0fd02bd44de291851f138944d622a8457089e2992868d135181138668688e18a26b270c20a8bf29753170c2e08ba8a267003400b8090a2630c840968192a25f04b417e512d8c72147c2e084430bd91aae73c8de704663b22353c53d0602084c12386a70d563f94369821d02d64262848c1a9212144ae1098301048e1a9c3558fe50da608743018658a2133f943668254a18f118428e862d033a))) (q (ReplayFast.packedGroup 6 0x47d45c552dba5b61f121dac3b508e94ba622a83aca5cf119c2fb52e581fa0592971c6af0d754b8620b8776a58303841dd527184e64b0417d4049809249c234ac69500ad2db62068b6c96d7105c5b552df81ae0f92498c935058624c296ed2af05861e8296dc88b0582216a7fcc12d1ff20bea96cc27705150cb631b832ca5af035c0804c3b98764b6496b89e4a5b3105c2078c36a5af102c4ee4e6386f2398a96ac6350c6e2f5a5c6c0a3009d26664cc82c313692df65c68b7c80ab0ddc02a52d3835206740d18934a407480c8af524182f249028acd1bd22b14b464d98197148949860ce9260a59f11842268c00a59b14241b852cb80d2019c0c952c98a1608aa963c45715714b160398192a587054404849cf8816273a960c181056d4afe1a483e4a57b003c11552bb8076024495cc01d02014ace20b92b29f0744047c19178a56f040c15d4b6b881e2daa85ac017015a42d295ac54925454ace20a8bc6a56309ec91b52af8f520b2442752ad837e06f4107460d88fa41fc2e2860c83eb05e4200410f856e0ad408781f4a52f04d4115528f82ee0ce2939d28f12ea49cc5a7528fa51e4a5c59c52ab83023e82954c5010a5d4a9e0df81c305694a9628591ee8d8b186c30992a48c1b1c4430642f185e20c2c09186c4a54b17e4951c5010a614a8613d82faa53f0054010809096130b04584529d825a40f294dc2d703ce09dc15a51bd86920ff2583d1bd160d443e0e183490b0612ca38bc2db221e079c38b529985be0cd294bd28f24e625aa94ac7970f3212ca412c823104a12ca949c277056d2d0e2068b42a5232a24541841312914a3e20a841112e10ece1d983fca507100c94183fca1db41fc87690e0a51b105c561528b86222862944c41712d10536073814ca11f11ac847508984e63eba089c11305753f8e7f19088a48f491c85a46858d0a0eb2943c1a3033e23f256ec40d15b91a7e34f81e4a50b105c5744b8d859e0b045c65283821a0eea940c41712b549fe139903d24fb060415d527b820a483a844c19d060e42220a7c63d029d49e616f923e8aa7125c24a8552984b1034612527780720d4a93ac0d3022949ce209841716793c967cd8e039e4a381470083771c0549c6265835ca4df0f54936c3770e8d49ae09c8131077549a608982b8a45f00e40e84fcf80723f3a0f2c4cb03c93f0e7e186eaa2f7066c18887489f9f45ec90b4169a45e25ca0a7cfcf065905360a68169029d499e30d86130bf1499603e8a80a4c72a244a484171519498622c91211fc6053a61dcc4313d6103461d525f809a07da54dc95b15620b0454d525d80da0232927d24f1861496e4ad8ad108262ba292ccbf50a3e2fe292bc51f1771495692789eb1862104c6215253936e2f642098bcaa4a3147c2908ac4a48f02a492351818c6e06848c0524fa49e279420889d4a49f105c20a8c2a8aa70e842a951a3801a468a926c971081625b27e1c417081e2d02375c975169e10345a2469f8d3e1bac7e1524b808a470a8c0d15323020cb2924c2c312c5491e035825ea48b3f740d6808ea48711b404752418312030a91fc1af1fb901560228054a47b15441d3523b81b60ef291ccb5712ee105c5a84ff98506057a02ac02d00aa1cc67fc8730a46f04b417d5235951e1474540523396422c9428e8b18a463029412f522f882e2d4a916c06b01193dae5988b0d060a2c6262bcc5701dd3d8e0bb8183018538c67b18f6b06f238c2915c2fd225e04d404852298356057a913ca8b1582148c578522595e20c3c55852238aea031c13849f5956a0c4c4fa52218356030a90fc0c704dd487654789f1062229fa640c4b519011d8e1848762a40f0f5490a44cd899a481a61cc98f187147f60d391fc99b312fc66c51bf806246fa64dc4b71935463611c918c9eeb02b47ba50e1813e438283fc12720fd486e0d290c88b330c4c2cc4fd7863a3f5a90bc4bf242d480e0879202a4330c3484d42f186160bc2865c19b21951d962ea87648ec30cfc3b04f8988fe3e2290bc039069d485625d8350a42710a41b9511d8b5a4472908c4cd099e189a904c4692411483e2cb829ea41b130c107520b80d6019c1315209876204bc21b52078a02130425952058c3e0444201520383da0ae2900c2d905c607ca7bdc28302c11ed662881ff18b11ece3d987b5096530e67bd89e71ef6102461c51ff8a2201dc2358372a3fb025c7c5907ca207067431e91028ecf18f43b34cd9807233628fdc06b045947e6220907ca3ef0f641eb8d3ea3eb0b0c16089e684df15d413751f3888627228f8c11916fd47be035822aa2e3010c8b84cb5996a3fec651518f8bf211ca7c6c1a71f192a165448a85081a2522888c50704590ede1f183b6a18729642228c08984744441cc4703874a14c2332d18f0cca1d1a363c48f06cd193e20b8c228aef01242658358884b1c0c32740478aea19e425d833f0662031c2c7858d032e04942bb827104de1134212830b020a1c4c38c86b90d8e1a1c8a98047218530d6240847f081e30d2328c6510dc147b607686750dc20d328f5c4a7077943ee87d86e4a3d30e541c990088c07180c1d651e7890211fc7fd51e581da478e832858ea3c303f40b050d78c3a18542fd50b9813e435a384d0b9075903a680e80e88dbb1c2436e51df82ba023a845d08b04a9477631c907d217341bc2ae508ba116) (q (ReplayFast.packedGroup 6 0x9293ad27503252e76255849d0a692c365ce8b31060a2c325cec30f06022e72583d2c1051528be5178b06a70713049bf852ca70314842918c3296a745045a98523188d4dfe24f849709e54df6251849b09e54dee252849d09e54de6254849b0a594dde58c8b2f059e25a299ec1c126794dd630d82fa810700bc0a08082999b129c6664a2f864e28ba9b9c4f90a4d4dc65278bf908b22fca9b7c03f1fe94db62b983aea6d7025c345536982f23f7209bc5a107f904ce09b8132a03f3ebc9608fa8836b06d401a80c7203d4d9e09c85d705f504ce09980248ba7172c21d4541827215022e7c5cf0ba612ca815c4bb20554ae600792b88b4b133c2d284b2a6cb0f4469b535b80664d6c376834e89ff11f423c806509fe0da2687cd0f0506346a9b1c01902013efe6a892d51971349e7df8d26a6b711f423c935aa6c30f84001535d8dc21c2c9ae4d3d87c634f29afc47908ee4d7a815c3c906a240ac1d5c47908f615cc1d5535f8bc2118a1b1c47d08f213dc1b1535d8232106a9adc06106c94d660228356a6af190c19a535589ee0d9a0a7c1a9029d4d4e19185a30c4d0a862c9861f0542076c13251b180ee46c29a8c013003e02327b9cf7303f1402e80581d28e0b15247d1870504c1461e25e9186a69f07dc7d1457b8afe15ec313534d8152098a382c0a904590d160cc831300f6052a137c575019a09bc3828344a6970c3c32c534981e603e483053478b3e167425953458c8a0b843465097834a014484b80baa47f191491f534389b613940ec53418c7e17da02dc5a10805016602d800100b119961c28664a67f3c4c1e78f02a67b06fc133533ba062099a99cc1a521314ca60d28658a143428405e4e45a6523bfc78983e11c893c2e77f8f0b0796391299bc5030a5d4cd623685fc81e3135c27081d881d7136427181d8800703c400180eaa667130424f8503200613ca998c17b1f45265e16582bf132d4cbe31c862f17bd4c061f08cd4a39b00a48e64c81805e320296ac15d26014b4e28a92d2a56318cc96a52998c864a62949c5a725254a6e2d3929aa4f70b2493d43b38b4a0eca903c02d240d46fe25c91bea4d31744958508f8b96423a926c5ad24d1308e23e8c229f870b2c16689d68dd71bac7e1924ca1873bb477283851bc93e068618c0c9ca339449978f81176d4cbe16682d11355430e60384171389300e8618c029f030b2c4e34c27984e30b27bfc41708161eca5cacf7f172a3e041198df0a65b25ac59c840d166d4c0e98192db87aa0f5c7244f7d880a104c4b64dc389664a54412840d103908d66e182349bb314241b64dc796324b6c5074dc3848608e411f8dc2846b3df46e382351bb13df61208f7ca6572bac56c840f12b130966128c2aa30b184c30d85fa8f7f104c3df5045a08a11ac96b4e71a30a1642734c181086d1c7638e86de9b83370411b8e689bb739c4118823d1bb541b625d803707c241b42c85329a65239241ed8e40a6530f7c1ee8f02a64f0b344f344d389a607ca5e8c40d17a12ec64d5840d1761309661289d513bb10144ee4c2588263092992cb7b058a26ca97ad2f517b12b7656e895d0816255256ec41715b94c6698c92f6a64709cc54a5321881a2b6a98fc40915b14c7653f8949059e2a325cacf7f046a3e024c7c98f17294c6e5578a01061a2a2284cd0992633420c2ab5317939e2c82738ce71046e372298acb1d14260c0c5884dd3847a08c46e94d5d84623572986c1af066d395698682e695772aec206894e9ca3253c56182cf1551393e7278e55079239426c1c2031b054c4e06483cb16fd4c468599216a61f0a4c986c2a505214c2e1008e6aa61300640fb53079e2a0f847234fdf805a3fca6cdcfdf097a12fc78143cd879a0f841e58f30879b3cac1e68f269ae715cc2ba8d9a9ae34c1c6b88d73079235da983d30707c20f2c6d953079b5e0f346d452fd83fe4bf2982c00716fd4c0e78183d91c814c0601d83e325ad35560088d54a5ff04e481e47098c721c2297ec0431f814bee309861f0b753f060158fc103a14bb601b83e11fe53ade02280431d6d3eee1208fbaa583160c96052eb89720742969c4b71d312e565ca8a44909721c4436884b05861d9a816d2d31edf3dbc76582311d05154e30985530c3617e27b8d02d1ee23b2411d8ef69ee308dc7b88ecaa5a34bac96852d39d923bdc11a8e78a5130b3c4e14b07960e259a5cacb95060e2c7a924c1bd03aa0092517cb07249225d2498c931145d1b0e9448b2e8d5f1b0c35790b8a4a7494c959d2b325d94b4696992d0a5b70c0c1868b0c94770c1c5c849cf939e286c1808a3a92630b3c49851f58026007c04847b9835206843dc4b8ba3ea2e2c1678996a55f4abc96d460d90aa229c3f3889b10da22fc2cb844b0c194be60eb8530a5ef18ec12a52f5979e103c4d94fcf897e3f3a979c50125e14bb697689b2a5bb0b0c1678990a55f4b7416792ae8aa7154c280854925e3130429850778c7241dc2ad45538ac6154a977d06f0ab1154e28085530a61222644484170f4d4bb620889aea5c70a84971825294730b3c161879e931f263c51c83011431155e31d8556984f309c20689d6962b420c84c49cf861a0c0c58a498f861a0c0c589464f8c9e263c4e789d2a52f2a5494b903ca5d74b4c0d0819b1281430607083ea945f28bc16089449f9344847e490c09717) (ReplayFast.packedGroup 6 0x39c0108015011606421ccc60f06710e266b28d5d1ab5097601084a90c3617341168262832316541c4849b0952166c2f485310c86006c251843303220e6435d90d923364cc20c8c0230036008425484a30e0a08b409d81f720c605ec0c881891fba0ab412e4433804212a42e6822d086643622f4c347069247522cdc49b095214d22cac3471c320e243ef83471c32417c40a85ad072701ec6f34389868e0e241c9849b09524a6429a443382f6418a1c9ce1909de22721c4c3890aaa126c254853107250e66321928f20790e4e1a38e192532228a1c4c5552772126c25483470bb214bc70c881511221f7c04c853b2225039e07385492781039e4418785277221dc43a83470692069c219843d0b3621fc2a088630712039c447862f0b860eb4394867f0e6e0e641c985951116180c3ed846910f2161c2f483771ea9180e03e814a8b2b13ac9e04399886610f43c293b910ee069c073888f0c5e0eb43938349068e166c43f854110c64f0423e831922320d242cb8595109e3ea443e40e786920d1c2cd887f0a82218c23f8433087a1e1443a93c1064a19047c485cb08ce1f6c313887900fa048c1cc888b0c6a051c07387a887331684202887c8713166c43f8433087a1e140d393b910ee21d404c8021002a0d1c1a4839907120e2c301862f0de1180e3c293b910ee21d4219843d0132069c1cc83890716166c43f93c1004200541a38349075a1ca433f86030de3223c7c48467011621e41e18e248c070d241a3854110c610f40a587db08d221e4275841111150e269dc88770f0a026443a81a7086610f41cc859b10fe4f041a3834900fa1f6c8478469233a223c43c85bd0c5e0eb4394873707120e1477e4389868e0d241c485e9079215a47b4459b886610f43c281a7277221dc43a809906c2166c28a83991f920e321ccc6f10dea1be439686030731166e9dc887710ea0d84219843d0f0a069c9e083471c4e4f2c1d6872d0cd2204403f8e290b3638329e5c635223313ac4454e278042005404644338f0a21d49e08021002a02349dc8877068e10cc43f844106c2389c7e4c07f102110ce1a383490a824ed488c843310c61f6c0c185cb20c6223c1088fc8a79309cc145459b8486166a9e3c3ff10f94f163a5866b016d4f0e1859178a7834ee41d353bf86c221ca7c6c07d1f194ee62a893b8a77b218c2e093bb8a8221fa9dcc34701620e729dbc5a123794ed60979118912b0d1c70c8894a767166c85790b89167105c20693b31166168445653b3881a46f445645ff816217fa16ec2dd066904a609480f302c14ec60d68160a75f147483b445f88be2952844c2d9211110c6313843107754eb62fa85f30c4d0eee2bd83baa75711640ce90a49c2b38546e680331d25385601880391c294ea622a844f15a94e9e28085030c4d4a069408aeea74b1144562515d82f206248ae51c5897e4712942c41125094e8e2d1916aa74314042839092a73f25645758415159d4a164a99117882e2b4a79fd117259a3cfa361c6c316552f464da8bd117ad088e111854d21253cfe7cd8260986f104c61b416982d22d3272dd28515dd395e79f8e5707aa396a79fc3d707b23cfa9ced1171f354cae5008a05082e24b256ecadd26554a3655f928d129d4e6e32191929e4f3c9c1e28f2aa73311d4239906988520faa4d7c5072731094e25d90688143029c050837083eb18440fa41b984a626ba004c2eb001206e29ccd111045201bc13251c1897e47029cbc0a504c94e560ce844507594e4e290845720ed41c628391fa8ebf41c400145ad8ebe3a0c11e8df0822716b4089539188524b028d0c04323414e3e1c28edca34308048d0442f8a1a10bc1b9439ba362410c1b7407180e20e6c1b7468983ee40dc0258262819f033c344536d8ae6461a8c8d19126d942860d2830d00f64282337c1050cde49ea9c5c19900fa43329c3c2c12631052e091830b0295438e24090e2a54315f413f5279893214b2909c3ef24260faa8ebc4bd23ad05ae0d58160817b2df44f540b7816e05ac05e517f8636041434350fd83020bea68bc631024a113468b4ff9813245fa7edc44106c23e561d690fd084d27461bb8f9484a7094c4eb87698c8a0b8419a4253937a094c46f876913aa25ac7fc893b13a614844d1c45727111da61298ff911be24ec4b5807b0332274c3b4872d0cd2166c1cf89ca8ed318d49c383ac8d77191c19a43378ba24a82129c96b02ce4e344eb825304223fe449d89830426268c80791db13aa2744319853d066e27649c583130a3e447c7ed8768866f403c4ea853d271a275c3198253042206bc32193230b9a2a5419b9279132609a415e895303ba165c2fc829d0a2a3f6c35d538d835e458a124c0810a460922129c253035e4582129c253202e2762129c25312d54e2e7fc938b1275094e4c9900f13aa45544a9851f0c5a059c4c181dd0a7a1ab4129538b88c226f27fccff9268a275a7fcd07b13b225ac7fc89a3061216c40d6833321b60b7c4ea851f27063bda7fcc1ad0666436c16f812d12d616c483d89d9035a275428f90670c1e3ddc4e9912f1ff23dec21e938911be059c9bf91eea7134bbc83e50ef8c7243ba962c22700de4b129c3c41708ae26f29c2c1dd012e14f412b90af017542c60fe81ff1b15360e6c18eb09c9f066485843cd879a393a439c87510e600923d6c7ad0f56)))) (q (q (ReplayFast.packedGroup 6 0x1af435b88c111521e143f7889f11920d8412e4785a76e0d241ff8347237a060430c843b11821f142c981030d3e0a7c35e872f11921cae20981a3116611b487b88d08d6f0d241ff817903021adc20b84110f621b2c89c87928d9710f409e82a28d6f0d241ff8179030210f43dd8415115e44e4151469f86924edc7d487a110b6105c42a432d857a1e1212ec72f0d960972151c2a306920ffc0c48347237a187c1ce81810c3210ec7d484ad093612a425184170fce215445f88a7032e049418d927b059211e433786b7013e1b3442080e7065a0b1e186882485470d241ff8189068e46f430f839d0302186421d81030b264edc7d483f10046006c01080150f6e1e843e287af0f261eec3d6819d024a18d41b083ad1fb61cac39386070d721be490782a321c20e5c163869e8ff34edc20a841311911fce0ff8d888fd73a3476882331c0d1f861a3834920aa1f84433854111691f860cd812502911f7e3db840d117d1f6e7a883491c423a7c03d8cd48fab22cc45747cd897e48ba3d4c5a305691e1e09682f68f0b3f749574731897e45f238bc303029519a6073822a8caf154c849461b8036128c2f4c20903ed174e13982b50566186487e459b897e073a258c4bb23850f9e39880568323186430785ba82970644011801b004200541d0887307ce21fc0a5888f096206042f4846710f2220c1a48405278d0f9e43b88830296223c0738835004212a4220836121c243b437d86f910c61c44393825d0fb608ac875425d8e4a18049ca41919106052c44783e70bd221fc0c8807901ce097444388350f0a008c00d8021002a47f4220887287cf064403c825d110e1e140738835087a47f4441419191060974443878501ce20d40c8843d23fa1e140a5888f0692166c43f8f8907cd166e3c2859b0842039c41a825d110e1e1421e907d0e4e3f9480c82110296223c43a84710cae43ac431459b8296223c23683e790ea01f43ed419184ba221c0a5888f069217a40c8887f0a2a0f9c21f83e510f10976011801b00420054439825d0c3512c61a383490ba509764418785034e039c41a83470692204403f90c92766199c10986f910c643849dd414b829621d42918810829721d4258888702961f6c073883504ba4ed443f859b0e4e1be4870861b873e21da12ec5d904ba1084237814b0fb6180e07e904e8b37220c22a862f0b360eb212ec88310ea115412e8347069221fc2a088630c06429418488108c07220c25888870b37069c1d2878482e30c240b844b190ea220c258843d01ce20d429e93af03461ea2258c5551106052c3ed85d9276a21fc22193791e210f9e07388350a7a1e1419dc1a720ed09761a383490b864ef20a5c5d904ba4de41cf814a84bb0cec0a5825d0746221a0a5c883033a18bc43a846101ce20d41a3834910ee0eb439387290df219fc39b90e121be21fc2a0886302960dfc9e1433b91060674317887508c204f42ec8021002a0d1c1a48785011638641d684730e52150433f860310c5097643a80e7106a44a41d0878481cf039c0b3825d0fb64ee443b80e711060674408887508ae0e94443853b0a4241da12ec0e7074a039c0b38811277221dc24d84a9110e097443a85310a420d1c847887f10ea0d84784425da772039c0b38877110e2044011801b093600842548015068e0d24447852f0a3e3bdc784830910c615049df887e83230d1c70c887481cf039c0c8825d06760f9c86d87e70f26105c27587ee87cf0a54258859b2772186c1f387e10fe61fac31686690fbe1f32334c2df0fce105c3f7862b8c8a0cd21f3c59b087a4d140cf82950036128c1a4902f20ce161c16f86110c2607dc8ae8265080202541f383ad0e5a19a405d87ff0816201205dc19f00a202ea30dc59b087a4ee43d787c10a7647743dd44b18c3641ec25887928c37190c00d84a306724a640bd934e8963166c21e93b90c860ce494c84b08677097407381910b3610f419d862b0c86186c38b93b905aa1e1c2588fdc8c570d243158fa90e2e0b543c387d50fd622e49a2840f119d1f569dc87d50fc222949a2840f11511f563ea87df205e1f323efc19f00a219b23eac6290c5a1a343f944b1833e06b43f087cd0fce12c43f5478785aa1aea315c19f27721f54428885f035a4d1442d862b205e0b7c3fc80510cda436442b466d813214ec33647058a7641da19dc7a104ba1e4c19d80e6855b0ab40fb461ba0f61f5212ec0e704ba186a37ac417081a22a49db88a48de311f43d7461b8b36186c378807d10291bc69dc8819105a12b424d84a90946449c412461b827a008400a80890b364ee403d861b0de2233230dc07b027a008400a80890c3622ac378c3131bcd186e03d849b09520d1c6f68de9224e228c29a83771be10976073825d26ae4a64170937c8963026480a907c84bb1aec94c864306721524192817b02fe09747d18627055a12c22cdc78b25c21da43c6459582ee3f7219dc1ad22c106460c8878b0eee104c95f87868323039c19d81908b0f161c4648639119d161e3198635118d0f9e46487bb081e22da19dc33b069203f41f34433835a451a19dd07b0b0e4ed40d6801b094616540fb833b086516560d6833300423e140c181ad0952419c7bd86131eee08b41304587a76a06b483d91570867126c01084a9002a0d1c0468535112a386444c88a3113e111c2c38f128323) (q (ReplayFast.packedGroup 6 0x4de2067c00b080a08d4073849b09520cf429680cf06aa0fd2067c2350016039c24d84a9067a14b41ca840d081610141f8843d0616119c1b2877700fa033a1b2c3a10f5e0e5c3db435588da0fda19ec00b046a15a4073425d8c76157211ac4910015040e301847281cf0d2408180e7046a0dfc12e8e1682070d24081836906f238b41f98e2284bb0fcc7094235868e0d241aa40e7870a0ddc073410386923d741f98f5281cf0d1c1a48e1f07e63892005c235276e002c04dc0230036008400a809b0f590276011801b004200543d693b70137226c20b889e801708d48de861f068e0d241ff8189073a060430c843b0d3e0c6c08193b71f52032c21e833d0136161c04e825d084a04f40cb847301ce232446088a9272a0d843938e150e1e002a073c13d068e0d2421d8269082e229c463853b207a183204ed3b706c9026e065823506ce04f48de861f068e0d241ff8189073a060430c843b0d3e0c6c08193b7087a0cf423883bf084a065c04d88c9118222a41b08e1500161c5438786fd0e4e437c1d688450c7a039a04dc103068e105c45f88a706c238540928479032e0c6c19e800b0e261c5438c86b90dfa1a1c8a990df0132076c42090590f15002e09281bb0e4a108c30380cd2312308c383809b013a002a212c1bb067a0d1c3dd87c50f6e1ebc3788635033a04941b093951c2a1c9c38786550846026c04e80cd084a46221b3d3b704ba0d963fc87bb054310443e2425da37a187c1a3834907fe06241ce81810c3210ec34f831b0206164c9db843d04ba1eec3c987b10f8a1edc3d786f10c6a11b41b087c90b8245d435e86910a861e7407382c305410976134825d082e0fec3f3425da37a187c1a3834907fe06241ce81810c3210ec9db843d11921fbc46088a90e561c9c387907f05f621c211ac8b7046a22b4256849b0952128c09f4235846a0d9c45d42358c061f8c065843d068e16c411a814b04ba22f423388b7116a225c1cb863d114a0d943c480a70aa60e7212ec26906220d241f5828b01c60af43f090f922f508d62d886030fc60c9c322825d117a122411a817705c23f72244c62f116d08d630187e30b620c9c12e88bd01ce20ec0658269087a0084254881f04560c4c17b82351f06219a12ec43d08ce22dc45a83970e21032e12e80cb09121f8c0a4c60302911246011801b0042005444d840d0f59122614f80cb07ea0fec20687b10196180c1fa43fb8c0622ba1fcc05127090fde457840d0f610fd63f3840d0f250da61a383491ed20fcc7b240cb81960da420583af881e1eea1cac6b707ee0de43334369819609741b3c4ad093612a425188b7082e1eca1b2c467116a049421e807d0f42051a065c25d01960524185c29f115e0bc645987b0853f101420487ba829312b424d84a9094622b445b813f88261eca065c25d087a0d1c1a4829f019622dc45a819d0a82119c43388bd0f420bc2065c29f077e0c2c06583f7019f00842548349019e0fcc6e78e1719aa0c3411880e704563782067c0210952384c6e58cd504620c343348ddc81970efc1a383490196033c09f814906ab3d5c1f98f4e827f0d1c1a48e9d07e63a8a067c0cf07e60efc09f8e911eaa08f4018936c827f01840198379069a1b6c37383670912123c7f98ea1047a3292067c3bf0692033c74f81491ea1033e0308141027e067423d834907f20fec067862f06260d54019837919aa0d3475386db1fe61b9c363435580c20d2474a8d331ebe00c42ee91d7230e1a4c24786e723d20da2067c349019e3a547af8031097a39c48eb40cf80c211ec19e834900660de41a686db0dc21b9c39a836706ca1224247849106aa0e542c4864b1aa6033a0a4c23d19a9032e0ce83bf087a0d2435b80610cce00cc1bc834d0db61b8437387010e6a0d9c9aa8489091e13ec27e80cb214a16247a440cb833a11ec1df843d07e60fd41d78d290192032c0a4867d0d1e3d0c31785888ccf0d24333430b868e0d2445f854108ce21b444d88cd06161adc1fb83790ccf3ce41f98f34853f097423c81250df20a7c45b88a7062f4ee4420831d0f76041c0cb83a10f16025c32a889b0cce01f405c429f8df2097421e8785062e0a7c846431784ba1be43c2840d0f1a0c5c3d78685a7721e7218bc40d087a0c5c34286fb0f5e1f6c05387768fb70d1c1ce861f22d60af43b346858c7a0674092843d0d0a1e86071904e87ef0d2470583f31c1d0c5e04b863d062e06740928479077e0fdc32a872727290fde1a483f707f61f6a3c6c63d033a10f445483a127721e34422889f00fa43fa3c2c43d01ce1c4420680230036008400a879d0f5e0e843bb839f0f5a1bfc3e0471181ce20ec45283a10f120e7c44b88b90dff01f48fe46fb86221f2237cc125084204f412e843d08e60e5c45b889b058e039c42087bb032e1bea163c3610d6e12b424d84a909460b1a35bc34706923d041f98f44872f04940ce86b7095a008c00d849b004212a425180150f661eb41b086fb0f3a039c31e83ad1f2a1c9c30386f90e1e0e5c1f984228df70d8418e90e10a86027c37d8c230e220fdc21146b7833a049423c8349081a22ec44b83eb01c61adc073814b10760b84870809f27461bfc8bf88528d6f0674092863d0d0a0a7e186881e84bb10f41a383491f5246f41ff93b70b26184430c861f020606040bc818908760e74196869f053e) (ReplayFast.packedGroup 6 0x3af20cdc1c303820bdc096819b0f9d085e7c986d8833702ec0cd8311101d066e0e38217033607743fa421785b6202a0cdc1bf037a39b40e181c11d5a0bdc09682f90b7a0bfc17480bb101e1fd441087cf057e11340cd8d1706ce401c01884bd2016386a05dc0bb042e403c251937a85b7070c0df81c105f20bdc30c927c842f455405dc0bb039306f40e1828a81770b7c05d413f838606fc16d81c88177085c0e381bd093a12ac0e0813f0a5e40b43fa882b0efa209c31780970a7a02ea09fc217027e0e262c384a3082e20a209fc4a909fa191c0e3813f07120fd42a0858903ba14b4403458990ba0c244244541837a06fc0e08d79046236021c4c1bd003e070400980890a820e241848578827f071c0e181bd003e06fc0e080130f0e0be417b80890c32060409f82bb0b12201c0ee885c8b13071c296831303ba1f4a27ec1c3038216243be878f0b1a0c4c18484fc8b1b13ec3bd4589842e16243ca84a3082e200a2c4c0510b0e13ec3e3831306121e440e181c10f0e1e8a2c3c4af093a12ac25292948af31f5c03d87808a8320ac3c781bd003e070400980890fe201ec1c4452d838607043fa831306121fec3c387ca89fb1e043c38778842f232c10b882303860704189830910d61e1c3f24217842e208a27dc1bd037e12b673c8eb303fe363210bc8cb042e2314254c01f0026436c044826a842f127425585550a3e14bc77b41c7838e06fc0e09231042d128e0e181bd05c20a2a24dc791082e1fb214dc7a90f8502ee2ae874b0f2e19ac05d4217838e085c24d83a685330bbc14c829b2011126e0df81c11fa1124644087a7081a21ea244c459211910d60d49076884b0c1440643fb87f61f3c181880c87f70c0418687d68733209c442830110dd09b61659096842f02c42a8933c838f071c40481bd038209ac10b902c84d706f40e086aa842f127425582170a61071e40481c710660c04187883107f6211a10bc1c71066070c00f84ab042e1f4441b8b9d26a24a5c1d18831107e20e41b8863d0352423c41e81270b8a3f6a10bc13d23e9078622b908c838f20243cd8425038e1fdc0f0882f086a070c00f81bf00261914172915b0efe1a343e8808900f637546ff82971be9071e3cd81e1105e10d41cc88310eea0b140e382e1042d08660e18eda838f070c0de81bf03823a1c78b8ecd038e3afa10bc4250f35078616a81c3037e072615a82b30c224da20e3c219042e09b413581c9038e078221ac399106220241848307108e41ec3e844259086105c41f43998386070417b817707320be217fc13905fd0fee0e181c115290fde2f886010bdd0fd616a868c87db1864308859505f50f9e2ba80050b190f3e005934287830bec17b83af8a1e47ba1cbc2df205d0e560d4853b06790da60ae806d215903a601b80e906a10d9e31885eb06550d966b98d9f0af236ca1b0c3d5078a3d6a1aac3d1079e0f047af42ff838607042eb82fe869b11642f64349887610d42e58474868f37b477e83851e110cf631d908a865b13042964317834e4332185d0b11b050bc62d182b8858f00b41f342a19e222744783429f8c3217ea11ace311c563d641bf8e1c829738241ba8e0c8293068497b413f9ba63702073c553272d032e23683ec8137191c346402184e60a3200dc17705f9002e1a4800b0042006c1f282f08037008400d93b7054100861a4801b00164edc3dd88c9082a0f943ea401b8036008445b40239cce39841e08e5e8043002c95f830a8037002c95f813e802b43bc3a5400b81ce026c0a4800b0046006c0108015029610343e0829f0742032c3d682350f310a7e3e08079087a1ddc8fe8685074d052e04d8149053e002c010801502960fec045414b81ce231c256849b0952128c1d080cb0296209411ac09b02920c2c005849b004212a400a8521012214c41b4846906c21f7a0a5c09b09220522073c09b029213ac073840b0469032e45386f50f5d026e1a483ff1f5246f400580cb02ba187c0c4809b04ca186c7ce8292813746f430880cb06920ffc0bc8fa9276e186430f8189068e060421d809b0672052c010832d073a10f4254822b225e1d9c4258841117e43b445342a39cee3f3c77241498292032e94f800a813b3c9c1ea83c31e61002e256849b0952128c065809d1efe0274065800b117608d620687c4819f0c44846400b819e002a04ed1bd0c320d1c1a483ff030210ec9db80cb0546105c460861f03120e7437a8fa90c2205e41968235001644e43f7809d06c20fac14382851fba3c8417d904a854746f430f834706920ffc0c4839d276e05e430c8181087608d406587c50f6e1ebc31a91390f2602740ce86cb024a09a47ed82fb0b8a1e9211ac0cb046a0bc4150c413054108d606593b7027f12b424d84a909460c2c09f88ac814f029c1ce41038dba0d32065c0cb116e002c3dd840f1192033e278905e8197032c005843d068e0d248de83ff276e1a7c30886190c3e06040bc818911921eec164843b073a22fc453889b019e0d84466846d0fce0a8c134903d07d621b41438f211fba1c5a067c5d9019646f41a3834907fe18640c0843b0205032e45780cb116e4edc46484150f75032e14f88ae8017002c18580cf0016032c073c3af1191032e067800b046a032c13480e708da119c45f87e7024a11ec18b828b114e0b84163814a81cf002c11a80e709d6))) (q (ReplayFast.packedGroup 6 0x1d3c35186b10011018e25f80390792018a2f8c4bb07b60e042f086510e8d17be03d91248bdb0e1c78045eb88aa42322eec2570c2214b22ebc4570dfd173e1d883fe868b19fc1a245c184261abc88045bd8ad22e522dad32d1efa25c42048b408b4b193c61c8c268b37139426d82fe8b2f18e484e459588aa40422c9c07b2155163632185fa80ef01dc288822a8b1304b40b545878a76148484c4579815e00922abc30d2119151e0bf83388a83021c9144537a266030a296c3b12246119c9554517834e406a000c001000e03b2034c069258513f60ce939289f711549d744cd8052469a0f2cf9903c912ce28280fd25ca0a4c01e92f92071002e005911a895f002c2e744a980161692099c00b026512960058fe88257002c09540eb801603aa251c00b268d127600593488937002c7dc40f1801603c2248c00b2491109e0059202884b002c26643fb801645a21fac00b22bd0e8e0058fca8733002c81443898016252a1b8c00b0a8d0d9e0058fb686c3002c4ed432b80161d4a18cc00b2009076600581d88217002c0854317801614da012c00b00490bfe00584b285df3e6c1cd8dd926990b762bf842b07790a760e181bf05b21ea214dc62d21e10a661e8836084bb14f412e426b86f24d6a12bc5cb25cd094601c859a849f191416e42198f6a32f210bc03123ad06ce0d292f682eb18f4997413f8016092c0e39060808f11e4023410787c6411205dc327126102261858e6b1cee08046bd401f87ae1d7a009c1c70382041c00f90e7001602240838013017612bc24e84ab094a208c40990db101e423422784411036208484a8dc2811305d441381070112203c41190910daa1cbc0d4849d095614c440990110882208400980bb08d617f2044c3190111007e0e181c101762a5400f880d020e4d44135401f8386070405d8a9510d6071c0e181c101762a5400f886f0632218429e8865020e06a484c85211019007e0e181c101762a5443281070026007c25583a3201e21ac1b88861211e21a4220908c820f06cc40984ab093a04fc2aa85310386070405d8a95101a004c08381c70bfa10f4235882121da0e8440b41fd9e3a4e3c6fb41b3827e15540bac1bd093a12ac0e08531205904fe08380130386070405d8a9520f60e941cc41078432093c0fe81b30602085c23c8127034a071c04b831d038606fc3fa813f0f2e20a431b82cf04aa1b540ba8105020e202c089881c842f08640d9830101760224320801320b620820d9c1fd03661ff4440813f111107f60d98219038e085c12881fd109909460e181bf0226085c0d98490842f070c0df8251057a0b2c166829b042d094610c8301049e071c04482991f9a1b4436a86cd0d7219ac7f282510ece486c21e807900263cbc05d81c3037e15a482882bb1015094604b81dd04a2095c1758609053907f60ee81fc853308641808822849f06cc10c878306021df210cc1c3038202ec54a8781037a2034432935100fe078e6eb82311b89022600980bb20f602220e4c07f0a4240020d9c0bb20f6004a0cdc639062d04fe0e181bd05c60a2a044c0130386071c0de808905220a2c07e82bd05c60b641b3819b027e22043c187fd1f2e21320cdc8c50f7e22c209fc13f038d022600981c3037a4dec148828b01fa0b5c92981c706ce4954044813f8a7a0cf2044ca3903362162009c1b30386070405d8a95038e06fc009880d0f9e208c091819d03c6086475982ef049e09340e4880b0112203c09f84fb0fe907260e3824d049e11dc18e81dd05321fd431e81c883c7070c0e080bb152a0fec1c4880e811311dc0e3831d038606fc31e90910daa1b340ba82ff0d1d004e0d981c3038202ec54a81c704261f5c0de801f0026078c1868231046e218480b80891b89078e8fa826a83934a6440741b38176007c00981c90366405c3be80890f9e07046eb807d102506ce0e481c3038202ec54a81b3101d07260e181c101762a540f1832b03922182195c1c3038202ec54a801f00260c6404485791bad078e0e081e3060e3b2218cd0170175078e0f180bb038e0c643f4853d06560c043ec84a3261a0b7c16a87910fda0af43e587d303ba04142cb92e28657070476443198386070405d8a95201e06cc3ec41e3803e004c04481c903c61f643f284a309350bb629e86390d5a40620f1c30704d507260e181c101762a540d9c3fb1d9102ee05d81bd03822e74816419b85820b0c3e140bb8176070c0e082ed1056066c18c831105ee04b43e7419b839220ac176819b095e127425584a5252a0b5c405832b04320b8c41482bd0c621dcc0fd81c7036606843a486d10da61d6c3a0918103c616d42778575097a209c0e6853d0aae1a4c28b8492865706f473c42ed8176203a0cdc0bb0336203a0fec1c3037e070475582eb1d5d066e3fa819b017612bc0de849d095606fc252882b101a0c643188eb319ca39e40fe832b0daa1b3417681a125290d9e3dc888103461e9a18cc425101d0bb60e3831d038606fc0e08eb31d923b6c0ee824f049a0bb4405831902ea0bfe2c992b685b73e2c1d6421785960afc3cf419b8176070c0e082ff05f20bdc16d85bd024204b40cd888d100e217446187f1057e085c1b38427089622821b3c7190dae3f3446542178336201c16d885d05d2071c0ee81c3037a06fc0e08eb31cd63aac75790230d4a1a8c3598693042e) (q (ReplayFast.packedGroup 6 0x3f8233acbcd0626290a306c65d0cea000a074c3d70232473407486e5000e1832240c06b090242b23bac9f5061a0c3c503477380761a7c03486dc890301ac2408157009a0e8a3afc4a306311d6e1ce83a68ea74e8429847498c4202323a3c5e10bce3be2395c1d90bed02f65be899901791c968a88eec8e330c5c1ff45bb8c8a16ea38bc13100491bfe16082cf17091bf60eb85348dcf476c96043ed84e60fb209ac21f026a431413146dd809a012c0c946c787c2470235bd24d07711abe25d907486630f84198901d24291ab60398192884f0b5c213469f81820e8a195c4c106564cda33ec4b90399011e02393a68863011c21843bb808e0eea332c0472759194e02392748c9f011c9624627808e4a82310c047259515ee023857a8c3b011c7b94615808e4cca2e4c04726a515f602392108ae7011c2be4547808e44c21d1c0470745036e02380da8967011c86e4481808e3ed223fc0470b910fce0239040876f011c8014319808e0c62069c04701a50dee02386268327011c0c9426f808e15ec91d418d88da17f4847905b0c8212ca0c3c9b3080a26c20bfc17f030e2b3c2068acc830f104c98f417f92a625542028958829f29b434f40cd8622053a031c4cb0925011e0bf8063057a0dec67e86150902188463a85bb0b66169406683b7008d03360bf8c7518de1bfc2b980cc82ff018c0bf8203030e0efc08e91c11a7e018c0bf867d22e5061e3108063057a18542dd872a82ff06346298063057a185424086210b76332c61c86e70b663f7c663406380c63172066c18d18a6319c01c8724808f063462983bf18ce00e48b286e10e6a1b6c35886e51892313c1f583a90e2e15d41298725008e30d2031cd0700c60fcc14180e302fe061c0c684811872169407e826f0d5e32fc6638cc3019a00b49038ff309761b6c37086b10e021cd413891890ca6103c205894084df0fcc0c3828308fe18742a3848118720b9c14a8cdd19de09bc67c461d890230e40fd91c119d90fce23f818709020fac2d2426f87e609ba241c11904a511fe23f837b19fa0edc24181191941120e650825319d911fe8f38cdc878b1264279417f830e0634240847f091615bc37385750ae6120c35b8c3902320adc0bf83bd018a2dfc327417f9a263344152861502fe082c19c82e6830f063430e818705b20b8c1e286ad091615bc37385750ae6136c24186b702320adc3638d1319a2070c8cd92010b360064332827e8d8f120423f91e7077a4c2466746b7890211fc65a448386f633f41db82831a250f161e285b1031a120c66546ad8b621ab2357c37b19fa33241db8c988d5b06341e28fdf198e120e0158482878b0dec67e91f7078a34fc65d83c3076e355a1e2d1f706f633f41ea83c5195a0edc69a4483890211fc68387190aea15cc36e406380c6063466086b71a3a12fc9898d2123ce34941298d0880c7018c65442b7805607fc8b840638c2a120431086ad06f633f41db8d21031a330423f8d251a3a15cc03185d901fa11ca0c6c48319c206342d98d06831b188424186150b763174357818d090205fc23f811d13be3f74677875907e61b1c15b46af98ba047435784830c42063410482b90c2a16ec51786fd1a0e0dec67e85b3136e279c846830d061e251423689ee8d5f120c357472b8902169237fcc7518de0f2463346fd8906185424086210d59183633084cc890708342414337866e0bfa241c4c31fda05fc143818702be120c14084c30c2a0ce41bd8cfd0c3a063430a862108fe0b9c15d90530ad2463a241c61d030e0a0417d8287057a07140bf82e11fde057c67393030dfa16c4241848b0e560d4437087350c1a345437f8c75018e47c2306c48b0aea16446518c5f02321832395cd3f0aea3442241c6fd0b62120c392872b195a321c08c8141126a250449c84eb072a250a395c37b1fe61bfc64b8141023224d43b389408e4b319c7f98c748e3333b47f98d068e2f120423f8c5f1ff631ba38ac241070a3f3a389c3c323891c4610591d88dff1bfc65d470791c6238420588e68dff34941438cca8ccb088417e423b8476199237ec6fd006e00b462746fd995a00a463345e989a217a237dc03723d9151e30a85468df300dc3af46e78ae615d43738cc88deb08fc0e686990d2e1cd439d86f18b1e123c80646e7a3ce32fa36ec6c719b91b667d6803721f51b2e3e684bf216649da35bc1190236318a356c5bb0b490dee1bd843d02fe061c86b91e10d590dee35b837a8d8f3fec67c444781fa4ec221fcac508862af21bdc37b08fe10fc6008c0b088e2fca35ecff7137e104c5f746b7887a435a21fc6b708a210fc60246b797f2110c5f846b3a3e62702357c61502fe3f72356c37b08fe1a7c6058c01089a295234fc68f14b6110c529468f888a1164602468783524262333c4a7093214c21bdc66706f51a1632f84cc86f7120c23f837b06da33d233ec04519dd0dee1bd85050cce33d2334c00d1255199e1ba8cec8c9f15cc2ba8d3523ce34421bdc64f06f6353c1ba8d3a86f70e041bd8d308c9f11fc2418feb0c9d195607183e88c9f193c69d8387190d193e1c08383192518d622a87668c371104808460da17624cc1828934869b18b4189851f06990fb616a83ed24e20adc30793688c1318244c1841716cd182620884131311180e9cf928515a6104c4ae46018aea12d42f184f90b1e) (ReplayFast.packedGroup 6 0x227c1ea8f00913f0ddc44f4885868e221444f8f00914b28b4521893b14c2185451148a38aa61992450d2cd085e0dea44fc37f1bd122763fc86ea9137078c93947c18f82209a41bd043206217fa162c2c5106d2116590897305962a2a411c823030e05fc4cb82cb057e10144ca42c5908a2c041628966913322644ee89e49133102461b45e79662179c3b348978ff21b0a1e2c4a1078922560c1826291230c145514823904621a45bc82c50371223e7778e3d07c23b921e8c3d1267d22368408eee87a30f541e88efe9117105c52a488987320992280c50125e1221e25392788fdb01fc3f68346910b335473f8cd506f23712441c883110a3a5c1be8dc8910b0dd41bc8dd09107373474983831d491f867b886ea8f3f0b742d2475382f2057a240d1a509011a7e1d287528d1f02fc34f4593861a164a30ac1a10c2917461d2879e866300dc198458188ae1a3a005c581001509261898248847700cc11d436180260d82100c20119bd04d62e887e0815302a409a48818026009243fc01305fd0fce0ed83f28cdf0c6c33746158a7a4e1a21ac53b08691406280861487eb4a9c1fa486790b6219c52f40b38166064a43ece331c8e09046db483990724c7243dc4030dd521e61f5828d232e476c7fd437180260dc243bc3eb07de11a41de486f9f8a21ba439cbdb1766116c5e3480f9772116451f43dd901e21ca1e3c3c707ba3d7a43acad315560b3c4a9480f901e0b2c1688bd890e72abc57582cf12b1126e953849a8f4f2e2c3d3487190ce29cc22d8a5e81bb03740c9420198a2080462c48239046254a437c9ab057e2642436d3a9185d21ae67f838518f521a616582bf13250fee00983fa904f209c4dc47c18f82257a433c45d08c230ba432c27905ed1f8613d82f88b0b11cc1f184af0b09133e253850f099e0dea1b8c3710fc1218e2288bb890c3068c4d5485f90be35a41bb8d6a90bf0e141bc8db090bb364475c81ff1d01216e89a885a85bb0b741f7442b88ea10ac1f5485ba6e211442298a5a90b3115422b8a4a90af11542278bcc90ab11542278c1a90a725c45a782cf163d1efe3df837a907f20fc4b34851861639da41ec83d163d213e9858d7a80eb01d41b7484d810a021c012484b9cf233647784835906a259a424c1110949211e20b8960908b0b2c15f896290870c0c58b47fd8b9a1ff2420c97708aa25a241fc977060a259241ed28b16a120ee07980f9004920d64bb8311125d1f5630c87d4906744743754407906620d45a78407168120d641a8405168920ce59e8833167120e641c8b23059625d241cc2cd05a2259a41bca7f12920b0453e43f398a20fca41ac4111067102c59b483192d22ca42068b2a905f374411b8e72905b08f41188de29057110422b89fe90530c041868a329037115440d42339daa38441198e8e904f2ad41628b80904b256455782c11531208e55582c1152d208656f895f081a2bb240fc81f13ee113c4fd481f88a64b1a40ecae10896280240dc461140120667678e0104663a2240bcfc11cf5127e7fe8d8e892b125424f92bd0125036e06980db07d520568dc8bf690270f548e048058a1e08a23ffc7ff100a28c41848a4a902301140218ec2901f4c9c4d9480d9dc639dc11f8eec90173d3479e8e5904a63c6a404c4570ecd201e7638eed04723b8a2d7cde51dda090c77142dd85ba0faa267c4cf0b5d2016180830f1479200e5868b9106122ee23ffc30d06260c1c5cd47fd8c8217e23fdccd3047233fa355ccd3046232f20f1c6ab03c608f411b8e6e8ff316b473c8de704823bda3fbcc3f183e2eac8768b6e8fe30fec91047ef806e38ca02acee700aa3ba23f6cdf106ee37a23f4cbf30ece2eba37fd1ad0dfe4b744d546ff8dfe46aa3f3c11b023a35ba3f2c1891f3a09923f1c64724891b661f086d88fc3144c17f47d78fae083a3efc94d081a2ab21dac3b508e51f6e4c38b6b16dd1df626886dd0ef91f6625d84bf25a63aa23ebc4d10c3915ee2bd83ea80d300ec034425b84b6083a3eac51309511f4e07b80248b4f18642d3452f808e14ba252c0850949169e28985a68fa318840484115802e04523e6c17d031e030a3e5c0c1017e064a3e4c5a706f507de02581f68f8f1af45f9401f806e007a3e2c63f0b911f0e1d285328f830b0454f43dd87ba008a3dfd0e30b520bfa0c3c18703722f142068bc6830f061c2098409179d1e9e5bd87a717b11eee08e811b1ae91ee601e922c8f67036c81d46ff8dfe1eca3dbce631cc91ed66dd8dbf06ee36f23d9c2c916ed16ae26291d28b4f16ac2d382fe8e0f249438347b1895e1ebe09984388f5b14341bd47a984420bfa24bc49723f509864d78260822b007408a407380e644423d3c2c913651e9618989b88f47004c0ec87808f4315341cc926904591e7e2a992a88f3b011c29785530f091e6e5238307172d1e668f180ee8f2f0ccc19a817b21a91e5620b8b648a6b011c33285348f2716bc33247919ec648a22eac2fd0baa0cda3c7c06b0782089a3c6c07523a11e2e009864101e303c42fc47898026060c0bd849d02bd0ab626a82ac8f0b1d7c297478383b631442b982b1008e0bfa1a4c34908e11e0631f85f88ea713143a9477f807a453a19bc01303ae0cda3bec1f70256042c0c9477b830605ec0b0477982b605540c946758cea0c3c1868a648ee703043b94777a6fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6206ac41f26fe006c07b84d120a6130c3018293051640b401d80d523f60e24139848122ce1d62301d05309861fe220fc41f1fde03dc05c830b083e3fbc145829301aa00ec009801b017208042688389205a01ac012913302a2055c3be441f803603dc05c87f91fea4dbc00787e70f4618ac30187850519040e081841e8fbf3c0477882431bd11e167b8878504e621bc1a38f3f00ed1e163c28f708f473dc430190570b46093c0c892710f0b40c41a389c91006271428f8ef68b17001c37d430b8616213a18ccd931af609046af401b8172006c4588fef0402064497d801305260a2c3e3803b01aa129c283853324561f1413f401b9162130400980f70172080426d819125f61e14283858b1fea4dbc008828d003614cc97d819106321f142d088791045162e00980b90402162a00dc5070c8a3f74023801b0c4d1d7e01680528b174bec3c2850703c503de07b82931fde162c71e8de51dc63b944478eef028212ec37c468d9c7a3b9477782531db1188e49289c48c1b147c4f7432fa23a239a07bd36f01ee0cbc40640f7a6de03dc40646038f0218648b5458b8b16409a2ddd2571769167e0c182668b174dbc2c5459196a616422cec0d904fd162e2c5880c8b233e0428f8c108b170cbc81380f78a66130405c820122d64bec30c859d0b3e168c00981cb05161d7c06a850704fe03dc258d1db225e11c2197c851017106ce2c8848b0b1503de8b585a1274621e48b5859d274617640c883bf0b6203dc07f8ff5051609fc91588190fd6234425d9087240d063626d84e50f4505263068058817302e40c692810c062b740a481b3065e4a34290868d11aa4c341eed11d0eb10cbe4ae85b325024e0c4af851f1e2906ce0a480b9031a4a0430183bf036622c494685210d1a12c20d9c0b9029206349408603077e4e0c4af851f251a11549c484b0829302e40c692810c06105c0d18149023a046c458928d0a4235d42ac80fd0e9628143978457202105260c680b902924a020c6c95901722bac3018add078a06340d985b307ba0b2408e811b1aee190c54c80ff12663ea408385fc836702e457489590293180c458928d0a4205220c6cae915d64e0c576851f029216cc08e8db482930efc6d181191ca603fc7fa8e8b23823ca205cc0b90292063492d895b081a064497d862315b616848b5837b15e2191454d8ab1244a42248828faf065e2a945d48ae304d21b340938fc6831b05240d985d922d616840bf88b30a4215643a5874d0e5e1b5c2dd868d11f64c343ef81a92432186c0c6468d8ab21d2c397938923f2115c0c6c957031a24b22ddc1a3081a404430d8457120506ce27281490172494429985590e961d3439786d70366257c890832f125a4d144a641b3882604743dd8dad2382252c6bf41498172256408e8801157e06cc2dd92fb261a0f3c0a445bb95d22afc29085331b2506ce574852111fa01fc9e2855882931f1441240b9829202d41d392fb017206cc4ad894f0a424e24227844108ae11544a98957125a06344af41b3881a06cc56d85a122d6489c2998eec8367104c20681b30a424e24220845708aa240c2d0916b10da44f457341b391662ae42d0916b227a494421f9388817302d44ac8ae9157e4a1c03f85210ab21d2c3a6866b0dae02e40d98095155e0e74322868d1fa6023c7024149829223ec1d085bb12b6253c4a8853b072a13f44aa45bb881a104c2dd8adb0b4245ac91389628b77104c20681a30b7614842ac874b0e5e404430d859508ae240c2d0916b12c714cc258490382fe2b5c410818d13f916ee4598ab70b420e542dd8aa891f723fc46a88f90a42068c206855911f61d2c2d0872f22d61654481414992b22ba447e8abf0a4215643a686d7029248fc55744b19b463cb47948f33008a12c24aac94d086624b24a5c03f01251f4e07f87d29273243420b88d68a2f110c87b85170e4e05bc387902490a321448094933a0263f740bc904c802b00542ac4931881a24c428e8b4692632d0c5a6492b8dba428a492c51f1391239e92f805a89ab3ea41fe83ff09aa497a428c4d110a1238e36b832e83e744740f881f302224132470d251244d23466be8da1047a358a38bc2f905f6087c38b48cfa5ee09549588c42919b171c2fd48cb8c6e442485c48c98b42154c31f83cf06f5231e5e08b5b17aa43b45cc41239432048c58948c5963a1d9c59c47c78982136c3c244098f8e1af45fd8409138519d633a8b3f163a0c4450948c3985e3fc461448c184ee0a4245fc081048d22f64d8840b136d108e09284228ea706043a9442d87de10b41f54899826610ea2d3c61f0b4d1ede8e28e408f3700dc83940dda05a1baa06cc0d901b90f1e4e7879b262d008e785802307be0f1a3dac7b50f6e0dfc1c28e5c8f5b2264612436d8f5a0db244fc3eb07de484c21491ea885b10b41de45ed913e37a42f68efe913f227c1c083831be1227e78883851bdd08ee11d8ec6868f227c1a3450d8a724c62284c5090a1a0edc9bf48bba0d20fba3d6c5090f5912169668484917326b42068bbc8633004c18c48b781aa43021dac3b507d522d68e9836091672aec55f48b1a6fe4bc2023c3230b46011a457c607217922b69838f008f930c8c3e442bf85960afc4ce488d9dca39dc4468cd4915709cc97f48a9a506169244fc89f21ca37c2242c48506f5229e1a38235110a) (q (ReplayFast.packedGroup 6 0x2540bd8189031e15e42ea874904ea22dc8a292b10afa22944b58593037117560ea8013030605ec0c4818f0af217543a488b7228a2162195c1a30655219e9ce8076905b20b411948638882278a225ca71089630fa42ccba314c62f2c61681e117ed214622b8f8c8113414c044484f88ae1104535481da59e2072422c53b0a7a2602269c5ff09a52056008827e8f4b0efc40a413382661e92418c3d519d10ef61f28831077909f61b0827d105120f674d8d8e90733a1475e81ff1b292076605844b18811f6e3ed8839103a262241cc7db16d62db2418d2df07dd20a609f825e904f2bcc57584591409208e79d83791e8d207620584171309206682191b10bfd1fc67b187f12451205614886e71e1d203e42c880e85573f3c77d40b38dba0aac0594803930e014454848019b8a47146f447f181ea03ec3f847ed827e098a269c1f109a6012c1ce4579815615e23f5c82b10390a7e308829e87f3067c1fc461582b2054c0c9457d91be246449189150c2a243a1c1c57d20250d560ec85fa85330d5414c437d86fa0e0c79b47c78a76306a2bfc7c725ed0f0e1738fa90b490be65768891155d0bde8ed92c105ed0a6614c8f6107863db217bc2f905ee15fc93547e3874229322cfc44f10c504d6009813505ee0e642cf47c990ce4dc2006c00d26c50c7618e936a8f8f420c2ac46e78dce465a3e2d2c105211f0604780f902ae1d223d2c4af08751e8e55f93a515711e7e4148a3b147d1d663ac883c8f0b242c03e8a188efb247403d8a548eb31d645ed831314891d66187830d14e517be0d385ee88bf216c22f8c0a8db33bb47728e770e2a3792356c1d90bf11a3606386d880df01bc356438989660e22344c6212159128e34484a312691a2618687a48c532da41098ba48c072e241608bca85930b241678b7881d703ac7de45bd92ee2c24592459b97722e1c16089c88b0b2c641608b02890312044b8457796a22f6c254c3011759128e187894689032c7c1608b04883f107c4fb807b11f1110e77c8ef70bc23bd20f2c1e50aed02ee05d8a29126a0b24524442d920e243416788d687eb2d641098b908767283403e890680eb40d48ed807487372ecc9448c0886e70a3406c849086d7200c7b5432f86120c3c5c9432b834e067446942d189de003a15fc9e113d2102c4f740d581aa26e4184899e849f205486884130822271a111cbb71766080620b89aa83e7060c02741ef90ea3f0c0dc82d11795064614591b70525043e91a8a8a8207209c15f87c081b70dd478440b1887a1d9a013c5510bfe02c499d401b8b4216d2007c00f0036009c06d810326de043c54285b50402120429993a310f1040e01380db001e040c0c881db0656314424092fb07ba1f1429941bf9af633546c7419180360224542924d058a2232087c5a122d614ca081c02701b6003c260801b063e093c9ab864509024aa429783dd0b42022454240db9162003a013c569001f006c06d8fef1fea4dbc0078011004e16d4418889f068d009e0f984db065e0fc406d8ff5004e4dbc7f781f30b62006c926805b02f2458c16290c31dca409c447810281b707cc275801b06e62a142da8201011206fc0c892fb1062036c1d985a3274617243148645021e49047b192930b360dac0f7822307e90dae542892b111a17b40ca8845087a0dac4b882cb163d0dae808872d0e8215647ec893112c1043e1d988310b6a06fc27284db09d60e9c45385ed021e410c1cd8292821f4e8c2d181bf09b6428c0878017003209dc44f859b01fa0dac23943b3906216d497d81bf09ca136c275903707ba0a4c1cd923f07420b14792439b81fa0e9c41b85ff0bda088482491b108ce128c13d858481b74bec26d84eb0766168c22180bf0182036c216839b04c510b6087892b04ee01a42164443874e023c33480fd004220dc85143b3a5f63e941ee804b0cd20e6e3b9829286e707cc26d801b0b4245ac02d911d026e0cbc0bc808922c62a24547929114fe0b141d88a8708861d9a0f9c01b0dd649cc1d9937f26f607cc7f78ff50986003c254913d0d860dcc1a341f38036498c93986eb011207cc26a83b1223a3e940068017052603f41f186c30736024470c43b3803649cc1df92630dd644741d985650ada1b0c2de8fef26de180c41c90c28c0740bc9ab8fdd02f20fbc2e784728b7b138426b83a501123e941ee800d209248b444245679272242a1fac29301fe0fd2240d2fb0382141c3e3441f810201fc47542678aa202c41334389a19e0bfa185c7e7204d09668e08d7a80370c2c12c8fef003615a47b8430b80360e2412c841f15ba08047fa801126de3fbc26180130f3e16f418584810ac2159c28387c88903135c2d285650ada12042bd90488b7b15a42d7441f883e447482b441f9fea003c9b78fef0986004c20f8cdf204e16bc34685610ace141c88882f50f7d107e926830a87bb1344344425984b2107c1c4801b00260f7427084d70b7a0c2c30192d905fd180e283851109030e9438387ed17f90f7600d841f07124474185c6bb0eb1096620f838900360e941ee8add061619a485185d304b2120414945d38ad240b21eec3dd074a1f8a20fc01b0ad220321c4c4eb003503de89d908c81ab0c3c18089a881730d1c5fe401b81ee02e406a801b1fde0c2a00dc0d5083e4dfc00d80f701720c2c7fa800f1ee208b411585d30f2e) (ReplayFast.packedGroup 6 0x18464d873f21a5187e80f85a489cf004c3f844dd802618fc26e84e70d59186e02181ff0c9d186638e835284773bb46f2823b1dc9073e00988491e5d00c6018919f039d141e018802b1abd0d9e0c8828b04f20bd41b343bb88060ffc308861908720eea262cb1f17660204522444b8ece22e4382875e84fb112c6014071874a01c2130ce750fe63aba09ac4c5026a4ad4130413584fa04d4168803f098a141a2d5c1cb0155141e146827b116904d626282810b5604d213ec4c504fa141c30d85490a61186e262827d0a0e40e40058131109e40f437e4595898a004c823803d0c361654838850700d6173430f80e70119187e0f481eb0e2e0bfa30dc03d098a186c9058533074a023230dc5492551165601e84c50cae325495a87ec83bb24bc42f8a1d09e2187c50d8a1903ba287c31781a313e2186c50688730daa1cbc2ca8a0e8c37187c50d8a1903ba287c30d8857141d186e42f938d1439077643a89f11432186c3e78417081a287450a863f079e16842e4837b14160c9462881dd141121d650c841709e228723ccc575018e1e62439c2cb04a9186e4978a190c3e286c2098a130346103430d8a148c3f217c2758a1c8c37283c31c85390c3e13ec50f852d142e1574837861a90c313c4007485791da115431781a7075a1cb43a087938a3a1562398cb1504b91b9e3738bb30342270a373c1a910c11ade77287311ced1a561678b24839f00c40e7464f80561a5230ec6b70dcd16ae2d583a5008d174646682908b7740fc0df45378b76148c42b40c3a482030c052864e821f238408740a3814614da297c2e301a509661d8814e81a721cc069820b050e07ec1d280b50506187426085d1272e14cc2978d9b24e60efc12c461d90e6034c1438876845708ac113850f246d0fee287822a82c737cc1c28f02820306ac0b180f301f20fea069c873050e004c01d81fb017e030406988750c3a1e4c05a8101077e205a30ec0c1017e0b5c1d280690ee614cc8dd86570c3921d606080bf10e6004c01d820b10ea1e4e07e87930b4921d64398287226621d4347902c90ef1fe443ac20b041a07ec05a9273077e173c12c4873841a082c0fd80b52606205e6cd825980ca3adc12c881690df1e3c096918a90db199c13f485f882e286242cd38124b1215e2908bde909f007413c9110906f2f9c85c8b5c8fb3105c7ff4623874a44dc1d28622889709bc225459f8b3e1f6451a830114811f66183830d17251e4e04284a5062e2e323afc3a517a102e60c080b88e8f17943a38f148eb73c442f18f128e932c2c59246ab9ac24e3c6ce46518b0e1d6a1fdc3fb0c29191e33391bb0f25078e25c8fbb237d01ce3fc807303c50dfe42f837e8bab00f43e845cf8fb23a622cfcb1b14220c0c587457b896a149c7d98fac88e700b48b7875e889b1d7c01691c8888b1114881443b8baa45da215c3cf0f010ed625d865086e30e545f543558a6646ec1aa436f8a4622fa15dd14b089909be4278c0283e73c048e08e8281e32ba455f851d15d902e621d81f3113102ce009810b01660aea038c39f008e03c427784eb05ce4474038828701fa023c44e407185ce0c8c2b6856507de15ec038846910ee007464a836f017101c61f583ef05ce0c8c2b68565011e06c41b8825704de01c405c4371811e4e6405c40f18c8e011c00980f105aa191c16f82e1063e0e7c02380130aca436c86c808f02f20dc414387f924c61b0c1da83dd1f3638641f184d50dd50ed637585cf029e11cc42e43718aca138426b83ef07d615ec9cc847305fe0dc41d884ce86e3135c27083b508e610ac1b8437f9b5a369c1bf8d668a5f17540f1433f811e056c3a4432d8d56338a12cceb7238502c6439885701622eba0c7c84112e102c62cf887280cb09646c74047906e16dc2dc8047106e004c1e784eb09823f4c95186670162063c1db404789d613042d8832d110e14bc8bb8505008e0c846288ce9036e0cfc6818c5919a633c41ea84bb0086481c01680650db61b843258735018a09fc8c18cda906f15a4055482d867e0d047a7481b903620b45034581823236320a7c581029e2954539844914d10ed61da8474905f25048a18944905b115c576481d932e4c92400d13b12811e0e0e087828deb178c37a45818b02207203acf9b00e91f5600988888c0308e430045a98b520ff23d0c63126951e761d2879c8857172c2154773a34a1dca340c1990d011e7e30f87d4899f142c26747838f424b220e1c1c30f051bd625a86f487cf12ec1f3471784f61c5a226cb511692113450c478589be0bfa3adc9cb182a105c60c423d8a762d8a119c82d105e08ca07dc301146d03d607d80f5004908c63cf8dc68163004c212875a815f08f46ed823106ea377a055c8b10162199c00984251fa61e140ea83a7073a062405580af0af21f4c06b83ff0b491e1605880130cce10947e98785011e13048e983a700260e7405580af03c61f4c9394785802603e407983a70af21d6a2eac507252e42fa1b0c81926ce20da058c8b106c20834058457d992a023c875827e81630a441b082df05ae07ec15e80b1019713048e940b1a606032c04781e30d8620049398785076602c41f740cb8cce14cc875919704fe032c64a889a848b47041224361801e14cc94c83a70526199c26291d304120d8418585310a0a46ec951828d0a2a4c0c0ea80130eb6))) (q (ReplayFast.packedGroup 6 0xd643528d670282090c017831507be36146d586c906fe020c6d34359806e0f841da402f805e05043cc4199892e1d6a062c28106ca034c143820d1ae206642f180c48333034c00080c71b5e12dc3cd81410d4a35b2062c4b50b1e1d5437183d31b5232047f78d66800306f40698281041a1aac0008d971dc236647f7848e800300041408edc8003034c1408ee10d5600040628d0b1a1a0f8401484b506a21b8438586db0c9a3c64022835706b614fc24684c90be20ed42ef85db0d22046400f841b0e5e11240cc83ac818b034c1408ee107c200a435584b506a21b6c00086df0e761b8439a864d041a178c1da848d06b603147f78df8818b0e142bd40018502034c0148ee10d5612d400f811908924c4c1f083510dca19e40008771018a3b6c05a83f105023b8406983e10d5612d41a886db0c9a178c0a083b5091a15bc3528dfb1bf240ec1ac839100e20e9a355c1bd05023c741408ee10976034c0de82811b3a083400f8fef0e71123e1f085e30de23584355848e89ef0f6408c80290e090ef608c83bc8107090c27b8061201a1cfc04147399e3605046fe457b848615ea064c0c923211bc66b082431b391a8e25a84bb1e7915ee2f184b50de1123e351848f0af51a3677c8edb0d1a3bc238ec3210462338a1c3c575076906f61c381bd008e0e943e6850086fb0df441143b5876a485238cc14119c50e1e1069046837b011c3e6852e81a7034c0de820d098615a41c341bd81a6130c14381bd0b6e16e402384db193a1e72069c0d3050e391a1c3d1bb09e5034e1438e490e32178c39c80d3070e0f54351c4b50b1e41ac3b04387850e1a946db40d38d4a0a1c6dd873d0e3a1c6406982871c920a041c38601a3624d9c81843878bc61a8c71c8387062a1804730813d077e417421484708e7b0a1c1408e4a8e730a1c72482810aea38ea38ec6a5050e392438c85e301a612d428a82810f6a1c7424785750a4e36e47268e4b0e7a00cc371926e8e3b0a1c28a86a50f6a392438c85e301a612d438e858f0eaa1d44371873b0a4e13dc6de87611cb91c761438e41050e1c72351ce4b1c7200262f184b509f24dcc39c86a30d6215d4004475b8f7246542978fec8e3b0f5472440638682018a38cc2871c7d034e1438e3f01a60a1c1218fef1b6d034e14382430e320b8c64e8db701a61ee238cc2871c7e08e471b43319aea36746da83311b590bc616c82f089c7138c2d14717874a029c299435d86ba12343b64705818e15d48f2462388da11ac96045c5827a023a14ec623074a44fa116c29d0459049e2e281268d6700b48d046af834221ca2c5c6470b151ab600287c086df0c4c1b7468f800a1a3a1fdc3fb215104c609888648d3f191c9164689868620b2323c3a501950dce1b98292815f071405746299f9a233a044c1fb01110e260098388894b06ac2524617817e1dca2eac0050d11168e00986ac8897128c41a444987ae12dc982844c8887067422b80811fc64042116c5a3084d01be114822d0fca01ba20fc41f03ba499447b443f89d21e120c5c18b087313c4127418b801e15a445885010316016c20443db8c5a1aba1e0c3b7001d0e8e2128a8e811b00ec04641f5866607d419a400b811e0544142800b07821e3c143815d074617f407e83da8777009418b920507750f6e81783d1084a2e945e68b3f06020f6a005c287001e0a14009820900150e8e143815d0ad214cc2b4829f22d602aa005c0f302ae0544002803b093a002c1d18828884b110c3a3875a87b73b247788ef91dea0f6c31440db8702036a1fac0d5107d002e36e90b526ea002a1f9c6b308aa218a1e3c4b7058d0bce0ae85fc800b340c4188079042a33a41798c51078e32f48ca8d030976336c6718cd30aea180467f8533050e176466f858f052e00121e3cce9038a08648e042f38ad213bc681936f197a0e9403c8cff19d2085401c8cdb0aea17c48ef8cfa824f049c17941018f223d8c9208100877b000c1c1d06523050d561aa8aed08922afa1aac441087d073e77283bf016a073c2e7800f1b163b9c0fd924a839f25e40e1c0a706aa184430786170c7e190c1d286671fa613048e981c30706034c97891bb017e03041f793a100d210e481a87cb077a04440e7911d03f21f5c1d28fd3078e3bac7748ee31dca0dd411843c7874a13041d091d30dfe1e9c05d845707e90e0e9208f63080610e41de4355874a130405392f109560d520e1c3a50a02003a07fc4bb0b1d029e1d285f30bea004c05381db07e63144260838325e24a8c007820909e24e84149828b01fe0f8c0e1864703f2005c38c438383b631442f985f5074a082c1c185b71145029e1d2846d08ce10f428a901725a2109422584f1241a083c8e992a31fa6029c2ea83c707ea3b8a1e3c3c7131d0fd62ea869f202e0fd41cd898f0fee1bf62d98ef887eb175434f901725a214541d286fd078e3b2477c908d07ea16cc46343c7878e1c142cf45d5864240d40bb81810baa3d8a37eca2f249a1baa225c3bf03f602d41068816884b11b480b92d1074a199c009843d0a2a003c15e88b11fa6109428080a70642062c671805b0896263a357c53d0a3e05c2343c53b0d0d0f4e1f086ae82870f4c0a1800283a312f4015820303a1162e838808f253a14ca239c58b08e51b2621491b0803f046400f46a5841a3fba18ad18d05d61a9436483148c9f) (q (ReplayFast.packedGroup 6 0x97c1d2832703de18a43698741030e1562190c52124b10a361d2813713aa0b2c02981c718561d9c92a843d001e0a3461983cf0c7e0a5e18185f6851b0e9431a8bf484bf06a40d089d284b704dc0298a8312d60b2c1d283a116722cec1ca8b3284730e9492a9273030f148412740fb83f6096a029c187026e071c07d80530471096e8e08ee484730c9c1d283a1060a4b44430925524e6194412740a9982a161c5f94053814a06ac0549221060a021c92381e703d20a34426812b03be0364029828e81530294096823903d202a412a4239814a097c9cb854d0a9e04b4182833704b503ee19380fb272e039c2a7854d0cea0a5c0968337060a08e214bc3270cea0294923922081f702940ed81e703d203ec14b808524410a5e0d5883b060a0a5a12ac1ab1076150403080d9004903ee193867501f6173412a830d0cae191c3c0927284ab0c9c33a80fb0b9a0e94530893b145a18ec0d082c104aa195c36886470d721e048a98a6281f70c9c98a830d01f508e6052939704b6097a0dcc17d0b9608e20c3cb6509e2182209bc1c7064204dc9c6818707420a440dc8bba8647147c83b41b9874a2f2429d8bcd03722f1c0d184fb175d0c860dc92b302ce1e52106c0a503ce4a6c16b939704be1f54261825a826f2f2c0b38b66821b16842a884030bfe0434106813680df17b48ff8346800b0014037431f800a167218ac005077504060028100860b001429740c3800a030a181c0050a010ba6002833e8167001405942c9800a1852161c0050ef10a5e002837281b3001406c4291800a2322146c00509490a06002850884e300143d94251800a1212126c005114108e6002836c846f00142674235800a1efa119c0050fa1089e00287ca8433001436e4215800a14d2106c0050861078e002866483bf001432941bd800a189a0ddc0050c41066600285728327001423f4185800a0eda0bec00506f5057e0028192829704942224141a2460ec4734412788d616aa077c32f173e0c045e140ed9e3e3a1c3898f2281a71ffc0ee88430e91033677b8de7070a3bc2064c0050781031e2a484b309c2135c3d48388818b068c0cb8a54815f1164066408b89b215a432084e2810737a40a08ef080c30a44000828c80bf08248294059910608cc057837d0295014e1048fee80633bb411c8ec6805f00bc1648993058606e2017c60313ad00a62a4923c801308a46668226800b338c0048c5103b60c843128029135e00bc10a8c5106420c8c6698c7b19b600141758d1f193a000466f8c59052e045c4c6402f99d20de48e78cf080530c84192802f00f200148c582151a3e1fec628832106460004669802919b500be004886b19d100260048ce918a20c840be818506460c946718cd3235e33c485f91950452089c67f8c7b09ea129c00e84b7048609fc66d802f052e337c029824306420c7c1438219197a00c40f18311161500be121832106460c7c57f8b0106060c143274009801200bc02c8ce3193a000466f8c59022e25f4194805f12d231441268ce3064208dc89589a080bf0c841928961060225ea02cc02f042205f40c28d1f065a0162017c21119d20c7c002802f04320cb465e8c7b04a2017c34d866321a604f438e402f850a001462883210646338c63d8cdb000208dc014c2eb19be0a5c57f40098422145401780051ee200a41428ce31a06002466d4029805e001410c8ce9005232f2017c515042205f40c2802f1a3e40b402cc07900a7057c0ee8719193900be0008c9d19c6337c0178cdb2332085467b8c811a0500be6718c5106420c8c175829716e900a638a8c7a800306f400080611e010006029805901a60004017802907c212ec68c406181a600040178059096a014c2f184f680bb0e944ad40599e06014c069802f0052000406381bd050e0164983811916fe1bec076848b090e19c432686b104e20bac76b86a5046a3e6c1c88fab1ecd016625b802f01a60004063811907ae2dfa029cef900b20d7c02980d3000200bc02e81bd0d46020c2418029018e06ec1438f350682011472b879918ae04642f0805f124e3cec0938ed30d92022a02cc0d3000200bc02e848300a600a406381bb050e3cdc1a180611e6a011472b8c5680a7017402c807d01a6000401784830052031c106811900a61dc202cc0d3050203143464053933619cc14a865b00b2014c0ef80411f4a3b02045c0c91e71020e01781bd01a60a041438119101501760de805d1e7a00bc000848301a5017601780d302320834041813d096a0004069802f0052031c143819905d21ac490f8295098600a406381bb01de022c02e42e9818e16c472b838301d9022e014808b0cba395c8d441998ce2395c07640ef84a6382202ec03d00b9022e05a83a520a62044029405d8116468c02e806d1f4a1a24408864a818b00bc08c80d28107020c10884f9018a12d4000857501a600bc01480c703760a1c10684c31cae3cd40cc875d01de0d0414a86710926018c2638ec109e615941ee41998b62395c1de40c5896a034c00f802e8107034c017808301a600bc0148001018e031407786710d62488c1748e0903323b4a062c3d901a5020e25a801e805f00040de80d3005e36d46d280831b0e0bac91186b50dc60f4c6d64083837a00bc6d280d305020a1c198813d02821dfc6b5402f9b1a00040de80d3018a36542ba84b50bc6) (ReplayFast.packedGroup 6 0xff42d2415580e6012405585fc8097012c00284dd00960bcc99a82870ff249ca039c2e3000900460a8812d00e50016007804b0022001400087f901fa02ce0c6927280cf1e2c025c049008d0046024804700c200140b2862308da1d4c00087f91f6210042da40058092012c0028011007600f403082930b8e011c3c0907b05cd00160258049001e019c03080b302b6055402386410092499c7d887fd0332064c002857c82ab019c03080b308da003c00082bd0096012483d8155087a48b481687a5118902ce0338061001e000402580490bfa02cc0aac69f0cce15f2059c641192a1742033c00f009205b2025c049002605540c1817b031205cc059804b05d20582025c06702ba20ec14f804b093502ce0b9815500ce05ec0c18049002609540ae80f30506127414f85790165095616c800102aa05ec0c1806111820584154846b08da22a20b9c155031205ec0c1907b007600f4030930f02c20a4c31182f108da0f0a0aac00f009205540b6c04705e505560248061054e0b0c02385fc80930e940d58101010e021405f8155002601242c4816d0bfa018414f82930cce0c7c213904682db0c141d28155009206ac094816d116217f20b6c0010c7e0b642e8404982aa0e940248305060617f2024c101010e004c0a881ab02aa04a4426821901fa0e94007920d0bfa0a7c333804922d6423c4544155820202140438013017e0b0c085846d02ba05541d2825500c205b400c85c70c8e12c4436416d820205742368085010e004c05f82c302160c5c0aa825500c200642e387810b4903be097844680931414381925c806f01fc0ee40339a0a00dc019936504d600ce12f8049006e03bc6828033005a0a3412d817302da0bd46a68375052d0bd601d925c82e700dc019825f005a0a34024825b007603bc6ac817324ba352a14bcd0509760d4c370871f01de11e423b816d08c61794695425b806e00cc12f802d1a0a096c0778d05196e05b465c4033809200dc01980ef1a0a11e423b8c851a7234dc2f082970e360bd214bc033190a34140778d39006e34dc2f0804908f211dc14b82f58b8a119214bcd0501de34e40198c8504be012439187210d3a1d5414b800b06010a5e682864d01de34e401b8d3704be32ac696847d08f601141ae425f98ca34141ea803718e203bc6398d0509760e049af871f0dc20d2a024cc5b009200dc12f8cab052e03bc69c8d05006e34dc2f084b505ea1d543ab870d0d3a0c941908d1a864b11ec23b85b3023a1072190c0ef1a72341400083019a4e331217ac58f036615d42d98d0e852f00dc12f93651a09097e12f829682db12ec0b6425f9a0a0f5468292070db61b84326871f04be35141c0935e852f03bc680428d9a0a12ec01980ef1922323c0b6c3810c324d7a024c0e3006e11f423b8e4507de0e8460a403799d605b4682828d052e00dc01d815d25aa42146358d49005a40aa01bc2971a0a00dc0248c6b04b632c201bc02d006e3132024c3a51a0a0f5423d847720564854370870b083216cc024825b1966329c7ea830505010a360b68297051a31ac1b48049989a34141ea803708f611dc1e9902b0db61b84636864d0e1610a47ea84191fd616cc6308c6900923154105839f05010a36682920704b61b6c326825f05190a5e68283d501de316c016825b02e640ac7df428d9a820da4657416d80663414642816d18ee312c12dc3e108f611dc9ae920682e7096c376926c82db00cc0b68c8d0066320c68283c907561c043a7803301de324425a8bdc82db00cc1f1817302da32220b9c03319060f8c23c847708521b249c88c7905ee31fc1758ba682db00cc0778c9108ee0ddc1358bf2809311f423d8048806733ac68283d502e600cc0778d05242a1b6c326816d070a351c12f8c7282db11ec23b828d07420e7c0b68bfb07622fca146c47d08f211ec5f18be507622f82135c3d51a0905ce6828033205603bc6a8828d0db619346a1825f18d903be0778c7d04d61414978847d08ee0e940b9839f17ce01fc490426b9a0a0a5c25d826b19e50a5e23e847b09823194696804506ae1ba4377856923a63f4c66b84ff1a5d07262b585f50a65049e2b192a281df03bc8da83a1024d03be67581271a0a03bc299847d08f211dc1d081c3183a305484783e12576327a093c0ef0a66023c0b68fd3211d03be1d28127011e339486d839f08fa11e423b91b5166a307484791db01dd049e2b490710c8e023c2c5853302da0bd4093417388fa11dc1cf8b3482db182c23c816d02e6181423b8c01169224a40e48c3c851b12dc87a425f88fa11ec9ac425b86ee0d8a0f7c1fb057a003a0c3c2e126ad04de31f83cf02f902a627880c880a7014c09b825b0152254c56781ef15aa061c186830113f62a842e690eb0c8e1e0488b418792a606841d28ad11572161c0c341ef959e0e94568830f0a3e1a1c0c3c3a1158d02a612d8137051a097c0c381ef185e0c3c1d080a883df061c09b825b051a0a5c12f83a106420c3c3e381ee86434234343885517c10a5e1d2832083df0e9418789d905960c8498c4187830e04dc0e3805304b60a3412f81ef0a420a5c19483a106490ca615e93a310d10c9612f93190a76304c60a840d13950a5e31f85a1079e003c0be82bd0a1907be0c3863f038e04dc02983a5064e26f416587e9087a003c1e78296830f04dc029825b051a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc89691db138105964b489c3014e27240e189c5047623742cc80c50a3e05944d083090b86408421e83f3025e442c22389bc82cb092c4bf89691386029c4e481c3138a08ec46e8599018a1eac12a821f04ae10f42288165206626f433480f484af25a44e180a71392070c4e2823b11ba147c9c4425592d2270c05389c90386271411d88dd0a3e476c1f99388849725a44e180a71392070c4e2823b11ba147c29e82ed0ec60cec10889a123b60fca11dc0a71392070c4e28969138608ec11a8397018908ee0b3894f014e27240e189c512d225fc3b787630e8626847f283a11376027c7eb83ed132108d6189819d08b2147c1918607275508ce05389c90386271410ac51f12d1080605389c903bf0c3c4b441c78b4214b20a5d04312fd029e0538969038627140ef89ab0c76270c37381c711ba0014062830d2432164c03d85250daa05bc0a5843d17fa093c34189c1028a0ec432a41c79386029c4e38969038627140ef89ab0c760014062830d24321b543978411137a2ff41d081c7272a14542ee89c083bf077c94c894e83bf078c0029017008e25a40ef808f000216b20f1c1fb001d029e00280a7202e26ac05380c5038625a418681e30a2a0e840e340a7814e268400280c50b9a270c3d5842b0396011c21e89690aae4d5c4d540a7800a03144e180a7137a114c0e189c50f5625a4183852511ba0a4420440a7938603143d583cf03c625a418381cb12d2070c4e2843d014e149446e41e38f5610aa0efc0c511ba25a404783928387070c2758071049d070e00781c3074a237416f9299013625a44e189c9018a01ec893839f1375070e27589ab138613bc3d58e5109ae13843b38bfd049e10f42b481c30c82077a0e1c3f3038644ea0efc4e109ae1caa0ebc201176d072622f87c8838f27144dd89ab0d0e270a0c4c3a5031101661d28058830b142c2878184838712bc90441bd8c6e18cc59041b58702364a0d6c0010ff103ee07d9206822b14f404b8f87215e087207dc6e50cc21aca01bc07d006d03861f58ffb00c1024604881150465006600c85e91cee038400c80fb1f49066625c8f2881c300642f4828f01c20f320c9cf9d001e08247ce81fb1cee3b948e083d51ddd062e7798ef106ee3bda0a9c63f04ad04ce84689870e622792093c355157a054c57340d98526018406c82a704fd041e3d180b9a7522bb422d8ace80b3003c27884c10a62141429986470172041c0e182930316016400292ba80b301649394107817214cc14f84c10a62141428184ab0cce001400784f103aa041c89981c30f5e22a2083c00f09e249040e184030b4902e605c819301970c1418140b98326191c0c4871708e2476c26085310a0a049c0e482150026199c8dd8533001e02e4006810703aa032a083c1070265032e007828b0196064205cc19303122184007871709820a4c32385310a0a14cc2f9805f002611c403081d50c3a02e41a441938156011c4304189800a14ca0c1c775243905ce2d382b482db17f41d140079f4e1a6c003868482cb06b488a416181564e6a061d18b0185056e0fd82e1001d053e253818103120c5c18f822505f905060d2819f12cd04de40e8824818b24dc44587dd14b229540b08a570c72059449b80c5081a104c5288a4f029e27dc09b874b0e9a1cbc36b90110d5e050451f4137826e29540b08a570c72157209bc13702c2295c29d87e2829f04dc1828164826f29640b2815b14aa058452b88f1126e031431c8051026e19b45264137926e014452a816114ae29642068a510b42104c52780c50fba44741fe8a2b07520ec41fc8a531442145c2a8813714b5050632284e50b420b9421e814109b60c0c3954141887a053c0a083b10b5212ba0b2c86114b105860b086bb02c20b8452c416182c20e7c526416182c213b452c4161874a23c404c8a55147e18f44fb826d126d056e17189f682b33c044e88efc82ab0c14107415388aa2b8207cc3a501f104ee09d815e826b04640da40f9800a023a075c7250d6d032e15482b1041d02ce12581c70731022e7198e47047e38fa037c2eb1621019e356877a809b4bd445e840d082e2f4a019c0330639012e019866e809300cc34540358432083a017c0290fde39ea014c039006a390200dce411c860ddc7234005809a00bc0ae846d0052006c00287f91ee20a14037929d100a1e041274005800a0124033804d0bea17cc2368005002613b429585290b4a158c11a401b809a012423680b3098215a495181e3003602aa017c08b0096001414981d70d8a00bc026863f0c2211b4030862302b500be00284f1005e012c026846d08d6187a017c049011602ac024802920f60134236804b00c2188c787813d232617e40de8805192a00bc11d408b81160012026c5fd009a00140248066809b0014009856901d500f60659042805300a400280130bfa461401e81d70b2a04d47bc81eb04c607642fd864123a500f602580050052461414f91070bfa0124149828b01e6171c0e585fb0c8202aa014c04900520014026803d0f1209940f39056809b0124014846d08d6012c002801305262c1c026849d02b2054c308910d1eea0ff40ef404d85260a2c24e80f9059206641328263009a079c1b3403d807a32542ca87b9027e499c1314073a0860bba033c4f10155012e033804b00c201cc024815508da188c0558fb102b7) (q (ReplayFast.packedGroup 6 0xb2c0728bf3175e3f3436a866b1b1600046bd80331236011c6c980b704822c9a019c3a500b200cc5fa40e597e63f34368867b1b1618f405381a30b62224c2ec8005018a0b640008d95170635ec25e81b3020a1d5c08f86bd0d3a039414881d32142246a06dc24f01b6061c5fc40db849e4e3427580da81df093c55c80a700a2246c077938d175d03be55c80a700a2246c1d28bf500a60804369874104b9036e2ec891b15722fd405380510a6600ce0198d92812b105c053407180ba3f842f640678cf20f5c00140078972046400392ea80bb0a8406d81588043019c574807115e218bc02e88ff034e0324560810f004201fc0e180c70e52280c3548737012a091c88f917904222b8c8ed8aa4818f11640b04095a68a4892038cae900ce18fc009895b079e03bc99040679cb6256a02ec067156206bc02e833915d219140794067801e0af45748ac100421d9a026c3a500ce023c0008569009a1e2c0388475036d019e86d80010ad2013427784eb049501363fc902d009a47bc8fd83a5002615b4047812d018d013681687f90a8a143c033804d09de0e942b6817d0cd20ab2033d02d0a1e06142a287f909de0e942b6817d011e0aa486d82e6809b1fe4816806b074a0134115808e809b1fe407c85450fca3e8c3fc83a5009a019c047404d887a3e8c0bd90d9012a1d948168511030a0af427783a505ce044c5fe804d0e0e062c3b390e90aed032e023805980b20e9406541098a7a4262083c347112d03fe2ba85e301fd03c600281dc819325cc0b484f1169a03c406484f11516136c272801316420b2c3b3843d001e2cb418184550e562d52064c4f10c1e184c06440f182b62a2a077c5a10f0208540be40b990b621c40e4409993d618344ba403d90b200f2024cb53029500f659d803390b22cfc28e8b26804f239447488d711b60f6c46c4021804e001405c8027004210f407781268043009c21e8033007a11540938021155e23f41cf8ac9013243a4544402195d203c447e80fd0042181c0244021955e069499c931905f20af4010813680932abc024830f1511012607e8049154622ec84f4049955e18c447e8aaf15d24ca436686c10a7a2a4429c8a890abe42da01ec027087a049c07e882107620fa2019c127020e009c21e812f03564782013c81b009205fc013843d0fd6117456780332636023c01e85690b963ef201eca89155e23f403e8ae90a4218ec7fc938b1be22b2401e8a90809305fc01387eb08ba01245674033809225640cb83a515d22abc544931b2136020429085870da21b543678ac90d721a0c35488bf0422072c0908139028a2a8c07182131522154c13381db021200cc10c83e88213172c31f81c70b922b6409b81091531072e4ac85cb1f4208640e5803284330ec42078ad882ff2804013c43d08ae20ac40f85cb004e4d0499540278ad224b401385cb081a27f41d8843723aa0e843c640279406145449688eb083e43cc0cd89f913e6009c20689fc804f0ec426a916d004d05b61af85fe82a314ec38440f3882e00ca068d1590dd5023601d80d124ba002c046800509de14cc07e80f305c6004c0ae8151007649cc2d2902d00d60c52068c305011b004c0ae815102ae00ec0b6808d0002089c002818901a20c5c012821902fe12b442e874707a203f4461417f81fa05fa046c08d02db0214035800b02da08cc2e988b1205908ce0b6815703763e74042800b00da0574119856d0672092e41982e6846708cc0198949082a03f4541423b99aa127a119c8b1093e217406d86c282db055c0dd8f9d010a002c035806d002e004c0ae803b09d60c0c27284db031a1ec4816842502da2d2c5a88b3108822172031c57500c500e601680391af506de2fe84250bda2cc2031c1b700c5087e000800e842b1584979405f8986017a100c63b0d5d077e18282e682df11640624165806e243404088f482971644597403380662baa04dc8af213100ce546809b0066209c5798a0502962bbc1d2890102c317bc890816f068a1ca20a5c03315e6026c5028a8d0626431c5614033951a026c502803308ae2b0a019c14b0066026c50281650aae0584559416580662bbc04d8a0502ca1ccc2cb41658dae486480b8ab282972a9c0198aef013628145468443158500ce04d8a05151a2b0c22b8557156600cc572895d0092104c56940498b96119c2c64033874a24045618a8d0136281422b807b024a00cc3408099073e2b2a019c09b140a049421083a512022b0c54684570aae2acc03d819d060e2a9c1f6895d153a0c6c082803300922a4c04c88191595026e04d8ab3151a0014579830f03bd026e0a58ac301362bbc546852312ba068c97781c28137059404d41df8bd62b0a0e1c62f25d1059686d800515e62b0c15e86351565052e0028af2814f029c4e489c302ca26ac0a580c52276033a0a5c0a7139205944d581df029605944d5908d1385052e05389c90386271410a81651356029c4e481df014e27244e18451137a10f40a5807925c9052e0b289ab1386424436786a90296084412389688297080410f823302ca1b9c4d589c30386271421a89bb20ee14f40a5421f814e27244e18451137a10f497242018386271405389c9042a059437389ab0386271410f89bb0a76080484c421f80f2059437389ab1386029c4e481c3138a410c4bf8969061e1a9c3d089a10d9e) (ReplayFast.packedGroup 6 0x8441b740698eb2291458f8bdb177e13144d98bb30c5a14ec230855b0e961d1434186f70d52017202fc019004a017c03492d1010e026c0508b3108ae41dc3b3853d0b7a083457e40a1861a1a1c0f083a117d9026e00c92d1004a017c0348087128e105c53c82e310c1021e04381dd018a0c3c22a809a810f1164188809a80d30e940ba92d1101e0eb483b87290c0e14ec39b806900e20d34042c3a1163501c61d08a4080d30e845e1405f804a07ec1d280c9003201045238bdf136a0c4c89084590e522ed433f86a90de6020402ec38f049205348e04041874a0324020830f211a1164027c455018901061d2804e804b00641d28041004a0324024805d009f29dc02781e1181d01761d280c90a460c3c0b7908c80930e9429b4025809200640ee8041004a147422c80cf1631009601280411662105c2789140809301041d28025082e13c42c84041874a3ffa00dc3a50896250c4f28489136900661d2801b0032010400280251ffe043c17184170091010600c80010196006c09e81011d06364c780808d097e03a4723402381fa2f3200cc019000a006c81787c3004601040808087010a017402f8069031e3c42034c019205e00143e180230202021c042805f0036010403482c509e228ba034c085010e00143e1810b044e01a43dd405f874a0324002801b004a043c02f822d0d86450428e869480bf017c2de405d810a021c05f83a5019200140ae82c3062e042c2de805d004a017e28e858480bb120400287c3003604f43dd896d1b26391c202807080834ab43fa4023820240bc00c800500360e94043808500be0104011902f0032364c08e8f011b26017c0e08085010e02fc002801b035604f405380d524d2151c18b80a11c8e057430b886700b9028603883bf079609c47864071816a0522011d02f0032008c02fcef7000a0e947ff802508261f9c07e885880470214043800500360e940118041821e3ffc0128537082e0b041878591045a166c2908b8e8047004c7b78085010e02fc002801b035602d401181291e222134020807100be028407e828501621e1c3a384a8814344543dd80d480e3029c1b587bb050a1e1a02fcf111e02364c22791c3006312ec78a40238026057416187bb062e03548ed912f02620b7423740198032008c77181890061008e8178189074a03240028eed1dca3ffc77180230bce2c62011c51d07021d9c5924019838206ac1d28005205e0064061812d020221bc1138087075e4a948f78273029e02a4324823680330014323801b074a02949108eed010a043c1068019272e48343c14019810e07040d581930c2e07a400c805e803707ec00780710036008c0428087017e0fbc161846900260c5c070402389ce006e038879103f6000400d80710046004c05f8087010a0b0c18b8408804705ac09787c5004600ca00dc01b00e30234080401b83f6006c06583a524420d1c14080a08037000406581fb074a021c042801b26fe4dec038816720ce47bc816861101a1006e00080cb0b7216dc2d88005010a02fc2e781ef027a0e8427284db04a2017400d82c3032602e441c849f20da007c2f18d9280e3021404380bf01960e949bf82e726f60e8408582c300e10426084823d2131045680b81de820b0e9401287d9009102e677b8e3f0b020092049c259017102265da8b5f17d230340d088ca80ef18ec0de8b2280ab362c77280551dd9017e09f812b02bd013e1d280c914ee0c345ef402781121b62012c29d014d00761dc828a801300043b4805f09860cd49ab8333205e459c3cb86110c1e06540bb817902f60024142800b05f6007400580ab1ee221ea00ec211087608a403b81050d12100c3758c3b0fb61c1c2d78115023a009a004c001066605ec0bc8177066a183c3b4805f0f2e004c030800904f20bf413d801d26fe08940ea804f00490076261843f092a0bfa004c0610ed2017c00083350c220ccc0bc82b90f2e00243b4805f00020cd4308833302f20ae4030919722ce40bc9ab801d04fe221c0478f7108021baa00ec76900be000419a8611066605e415c8061012607548b3902f003a322c0558f7100260342049c4c3078a205404940298052074a08fc0511501044e0ae828881cb0acc0bc9241018601b40b940af8a7a0792013c82f057e009c22c80e51399009e01380af13ca261c4a08e4f134904162a5839c815f0cac08287bd11ca250c4f680af134d0416422870881f3046471e40f3834a06a448540efa4ba0172072c941134a27a44c385c112e1036643e81190631031e25f8198813f018406c8275037604ea029d24f008e30ac04f8a6108ae031c04f8a611856115c029892300fa039401082e113aa3e3c317935718650396278924e81b7115c072409f81b6027c02989231856069c19385d91792011c61981c30e66238c06440e5834e0b6a04fc09f1791031e5e48557167502be063821a813f4d149274053819202bc02c804713aa014c61581a3000a30cc42c83a10c5e11541d68c171e221c9c2a1809f08de3f940b8821d174208448ed40af93aa02bc0728bc905960b3c01084f11861039606480af057a298402c8047261a30cc42c8461062611d47a540af815e2f249c69254815f1eb40578c2b13aa004c1488417186102be6158a61015e30ca06dc005186502de96d91c0808f10e4019c0a701de093c55c80db175e))) (q (q (ReplayFast.packedGroup 6 0x4d8200fc03300023a0c6c98e471e023c5436381ff1d76173c08c801f04a604f476f91330e2100ce7238d931dda045c05380319e0200c474180591c8e01bc0198067229901be74193011e29019e019813d009d016678a8f0100623a0c90386e50d3a0744776805b008b37c410b8ef680633c04018800b068e17b40228f15240e1b8438580671e1a1b241f180591d963bdc7b882f700de3b7a033c0011dda3c1408e85b31c5d01161ea8f148063391c01880451e0900c60188f00808b013402281191e0200b41eb83510dca198402b81fb089a000477691a11d7601b405d809f2086428c033813d226502ee7808df100fa007a040c03b01760302038cf01005a3c5425d834f0dca198402282c70232472c1ea8e471dda0a1c0f9404d809a0b42034ce831cf2178c742405b811a013a00cc07f003202048468070808f011c2788222808f2ecc023806d014e105c2758bb6808f2ecc1cf806916b217fc0538417176e2ec4209805b0b4244740238111227a46c47d2826680d3029c5da80691766088c5d8911d16ee0fe42788aa8810f200c04340778aaa01da062c0ab031902f686180ea80f302f40628b2f00f601e2055c0df0ad202aa06fc4f10196003a06ecde91bca37cc6f58d5f09760474022801b005a08ba06ad30f206d03462aa806c80bf029c08f805e819f00140274055a606471402a40cd8f6e38ca02acd8f1d6a20f430d401980320152063c0190acd030e00c92428183006407740bf803203ca05ec01902c9004e009843e8017006400540bb8032477a05cc01301e902ae00c80aa816b004c3e940b180321752054c0190ef9029600c83b28147006421640a180323e7a04fc0190f71026e0098316812700640d8409180322392047c01911ad022600c8904810f00644884085803223a203cc019123d01d600c891280e30064477406d80320e9a034c019122d017e00c890880bb148402340598b0634f202ac037010223ca027c019011d012601d91c6808304741e34033897e007a012c0190586023a010cd91036a363a00dc02d06a1006600c8033003600940658001002610ac08340198036009406580130856006400d8025019617f48998001022a008496a868f1f520372010c0210036009408a9017018202fc06585fd1f62000400c83a51caa2304073927f26fe47bc04f911d205a119c20340338036009406585fd00420e94019806d085e1e041d087768067006c01280cb0bfa10f47d880010026154c00c83a5074210ac7cd807503722e5432186c301924b44066859f02a2263a012c00f0043006c2a9802100b213a426f84f10032004c0ec8025264644740198d552266037416b909309d20164104849100da03942898277087d00ce012911d0042016427887e0804b006c010805909e200949208f710dd63ec4201402589be13a400d801303b2154c010909300b200640608d55226607e40aa81d509220244036879f0a260ff488785fd25aa0182010c3a11f360844278805922aa006c00c83a5004a00cc010911d0dd630ec0fd85210ab21d1435483471e0201e461c824480674b441d287a7145e02f405d86ff08ae0052012c3a11f3601648aa81fb0036154c05a8025014a08341329057041639dc0638054804b084427883a100320e949688025006608e4929857f24a900ce1d08f9b00b200641828e030efe073a00ac521002900961d286c3018a029c044802503ae105c1b840218d860314053839b0042075c45582cf04de155a012cbb3106e3f9c90c4021814e08c41cd81d701be093c20b908d220a09f200dc059074a006c7ff80190042059c0124021874a006c7ff805900320084012c7591ded00861d2801b1ffe01640128d931e02006405a81af0146003c00082d500823a0a00dc025003202d402e8033003606bc0b380210a3e0ccc065800105aa3c047418d930146010625f92fd03e23aea010c025074a008400d81af0066017400c80a30092010410f8943062612b2024c167035e45840f840418346016401283a50042006c0d791630066017400c821f093e104c20b8f81020a00e478a8a751fe615c418990a6803700cc02e8019074a010411a83132242116400d87290aae1bcc39b8049176a4eac1fb80810b7e49841c7841725d9010696883a50082291c06284fb0a7601c2020c30f009e4232019c0250032017c03480410066251c52582cb0ece10f4209840d14ca02145334041874a01045ef40338032017c019844b01ee26e2019c05f00ba009400c8413081a0e84019845709fa155c29d8bc280672ee40198bff0aae10f4042c09307c901a60c18a07156a0784562405f80ba06bc8b1801900be251c20b8a7880bf059c1d2805f00d227b202fc167035e458c02f841716e614f427e8c1080bf06bc8b1805e80bb009400c81dd010a2a3c4bb8087164a06bc8b1805c810f25dc165876708ae2cc2042c01903ba448439986d721961cb43a080871632077489087330dae432c0ce83a5019213ec29d8084810f0e9406481af22c61e4c3614025a2aa0092034c98b0a7a13f4053405f874a311c20b89ec80bb105c5ab402580324b440fd83a5004a017c3ac80690192311453789e517ae1e8436a86cf0d061bdc3548c070102118402e40698742006402f8759004a4b440fd80690c76042432c90990d9e14e429d86a9212629745f38c21166a) (ReplayFast.packedGroup 6 0x152005c009000a032c0e285cf050607ec1058054800b001400580fd00122184939400b861600ca002c00f038a0a4c00480050156002c01b803e801707ec00481c50526001405585cf039a1a6435f862b064e083c14a81ed006e13a401382d300164ae41df91c50089002e00480b524e500160e28293041e13440fd8009000a07e400683bf09e202ac8998a2f017900160e28293041e07ec0048005279209dc15780490156173c0e686970e76002c018800900ee07740fd80930162004c36c84f50146214c04b80230032149a024c1fb018a02ac04980d3006202c46f387151de100fe3b4800504d2071401f939b009208443b480c9018e14f480c8fe50e863e4491c4049972a476c06481dd018e0aec29e91dd160a2d3c4b88b49024a012a01fc769000a09a40e281910942129c24c803f045200cc5ca80c903ba031c91c8019160a2d3c091804a808f46cc15b8ec480833ca43b58f2a807f190c2d1403b8d9607140188f030dea212a01ac0ab007603140049262800b001401a804c800b00142788040806b00d40048afa806b0024423400583f6001401a8b6f007e00d4023804900f626240288052808f02ac01a804700f5014e42880bb144d012601a807503f6001201ac03f009207ec0298035082e021a029c04900a20052026c00915f10126005803f01560024018808915f2147442880f115f9011e057803e800b00140ad8040807f002457b4005801602ac0188009000a147457b4005800a002457e4005800a2d74062809516c100160628005003a02ac0048041008e01245128767087a00fa024c01d00820024023880915f1011e1668afa8083002453d403d823a03e201dc0cf0061007601d80c5003a002458f401d803a00f40048411163900f60048b1f0076011c055803d08ce010201ec03b008e02ac01e8041800a00fe02785ec807b002c01d843d08da4b44384853d0186011c0558009068e013457a403b92f200240368030806f013c046902e8067029c00ac00b001225c401a803300fe02ac00a80af12ed00ce0048035034e00544bb88410a3a070c14d872912c21bcc1c6835f0bfe034200ac005015600d4019803b002a1474290897703ba25bc2eb8961006e1bac2ee9272806f02ac0a9863f021a16d200ac03b006a013c01b8033033600540ee896108ae165c39486f302da0e3200ac035134602ac49f8015087a200422785cb12764d044a2803d07523e840c0840b07fe24f201ec0ab1c5a0ec44174015806a069c00a403b806a069c220803b002a077201dc03523f21ca43798037088247f431c8125028e00ec2908961007e0d7c01e838a807f17fc019403d8a3647e4393870f08820ddc9898422807711049c480358012023a011c07d01b500760048b22803314f422c91dc80230024939400b8192002600c89790082013c00882bd027a002400e800b01160efc018805d096a01048168019004610f423480a523621d9c01980c100ce0e5c16a806f019e134c24f84170df1008e00e800b07dd0046004801d0526002e0208009205a01ac00580590022055c05c8035001d00760208009205a01ac018801d007a002c02c8049101a40bc2128299003200fc5e682cf0045007601e8041001240b4035800b0076016402480d7003a00440ab888101362c1c1fd80ad02bd00f6018801900a600f202ec03100123be411f8e8480a7002404580311cae08fc83c400b80121fe4050902c8013002400580408013010400480010156027c403400981560022022c5b31e05002601882bd0082087c00c830b09e2026426184df00120184981803f07d6443c37e801907ea128c096809f219d0106029821f0032011427881fb041200044bc805d00820a141a386011ee1010601885af0fbe01046af82431b19010600c811d0082026402185b31d7901767248d6f1c8238f407d8e3480a70064029404580320114029c9790ff1011600c897900ba014c00c804480bb038c000830a808b00c4022807f014d014e02987f90002379408d8031003237cc2d988610131014e00c8978808b021428f8090807f276428f8052803302ac2fe803f00ba0004430803308ce0efc00280ab009e037c968843d0062003c0fd881901ba090c03c80190152011420b80d880bb02ac002804f0ff100fe0558031007e0174029403f800a4c0c02784710b96001400680ab0ff23dc4142803f26ce4b5c8a440df835a4d5a05dc0050175008e0028023017702ac05d803080470af4002843300462f6c16584f115d9008e06f82bd0866001420980230fcd037e002832701be13c408140df85960014278911d104102ee05d8c10815f147401840738a7602ba026d1b100e50026026800880a70134029403d809a00f204cc04d0131032602680c881b301340994027809a009a067c04d021d03060268536817701345a940a5809a3ffa048c04d012101ee0268b7080e30aac73e406f809a033c2c8404b812e067c025406d809a48ca033c04d05ca056c0874045808e00640524033809a01b2018cd9300623c0400f8f0500e200cc776805b1e023c1403880331dda000474192170dca1a740228f148067080c7418f15240e0f54835803280b3023401d800b229e40b2019c01f097616cc8c182851dbd007e01980011d0622b478a8f011b26391c9808031003e37c406c83d30dca19e4980847300f6)) (q (ReplayFast.packedGroup 5 0x4d5c91c800900060014000800b01561bac939803303ea0c2c1f18424801700140008860800b000c005800500260144019400b8006002419a8611066605e4315887a800f1da4001c00f0006002c004824a8007003c0008019001a0f5400480c9003a02fc15e92f70da21a8405585cf0b62001c00f801b0dc21cd400181b2801f003c005c0110002032c0fd820b003200340058013240e010c3728661099a005c1418014802321840fd802100223b941048eb1015600c425b8eef1dca362c021802d001203241ea920723861b6c37281411dce1934330807309960d6c02b833d081e2c8a010c03310c200245178295023a004c6c78d950fce40fc2d9828507ce362200ac019001a000c00a803907aa0e1a001c00300d1007e00182068033000c73d4017800638ca00ac0031ce9004e0018d7a8023000c73b400d80063a12005c0031cd5001e1718034800b0b7c01a40038156000c002800e8007002406480310972001c15e8003038a018402d8507036e074c34c873500160b8416c85b70b72007401982010da21a84006849f1072098425683d501fd003600480050006076c81b8fa5040a0d8400b805f049a0d1a005c009000e002c0198051018d002e004800a800f00d4002c0ab001a00140038d8b000607140048861009e0e5c089802126ed003605581fb000e00c46c787151abd002e0e285ba800f02ac018800700160204005800d005607ec975869b0dc6481c0b1400d800a071401581fb25d61a6c32f886109d2009c8e58efa801700ac0fd92eb0d36197c0e28005001200ac0fd82a3239601c2003c005007a0054002803d014d00160658031000a016c005800703f600341c288131ad9003600581fb000e363411f93110cf9002e6c78007800e07ec17191c1077e0042003c00500b6002410581fb00564bac34984b90196000c064800703fa14647818eb500c63bea003c009041607ec01592eb0d36197c25c82e30196011c5978415007500160fd80b71b1e00240fd80031c823b749818134800700240e2800503f6078c06582830b9e00a434d86770dc64c0c0038d23037e127c7208ef11d3613447ce8143000607dc77f80250105001e00281e3038a0a0c9818009054a08ea002c009038a00140658283005e4c0c00f8065000e0332002c00f0012071400280cb0506082c2e78054800b02ac0e28005041e07ac00584e90019002e00281c5041e079c8cb8009001618ac0fa86ea801700140e2820f03ce00242e781cd0d321cd44308a2f0015003613d887f0166088444a90ce801707140c891970ade03b404e91c50081001600280cb038a0a0c2e7800900164c0c06a8cd5093e) (ReplayFast.packedGroup 0 0x90002001c06340018012000c00580050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23701 : (runProg 6 (evenMask 217) (s23701,get4 s23701 0) p23701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h44 h76 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4238 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z978,(R Z5069 u112 112),Z978,Z978⟩,⟨(R Z2238 u108 108),(R (R Z5807 u102 102) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),(R Z6972 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z267,(R Z4538 u112 112),Z267,Z267⟩,⟨(R u90 Z1316 90),(R (R Z5199 u86 86) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6054,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,(R (R Z7211 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z507 u76 76),Z4782,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1502,(R Z5341 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2727 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3697,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z747 79),(R Z4958 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1941,Z5607,Z1941,Z1941⟩,⟨(R u113 Z2956 113),(R Z6764 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4294 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,(R Z5093 u102 102),Z1064,Z1064⟩,⟨Z2295,(R Z5834 u112 112),Z2295,Z2295⟩,⟨(R u127 Z3258 127),(R Z7003 u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4618 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,Z5251,Z1366,Z1366⟩,⟨(R u113 Z2531 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,(R (R Z7264 u99 99) u122 122),Z3510,Z3510⟩⟩,⟨⟨Z618,(R Z4879 u112 112),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5370 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2769,Z6472,Z2769,Z2769⟩,⟨Z3747,(R Z7635 u94 94),Z3747,Z3747⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4993 u76 76) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5690,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3050 127),(R (R Z6818 u68 68) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4356 u112 112),Z88,Z88⟩,⟨Z1095,Z5140,Z1095,Z1095⟩,⟨Z2350,(R Z5865 u112 112),Z2350,Z2350⟩,⟨(R u127 Z3292 127),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4704,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1400,(R Z5282 u102 102),Z1400,Z1400⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6188,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3589,(R (R Z7343 u94 94) u98 98),Z3589,Z3589⟩⟩,⟨⟨Z688,(R (R Z4917 u76 76) u112 112),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5404 u86 86) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2824 63),(R Z6571 u99 99),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3823,(R (R Z7697 u94 94) u99 99),Z3823,Z3823⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5024 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2137 44),Z5730,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3127 63),Z6901,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4470,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),Z5175,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2368,(R Z5983 u68 68),Z2368,Z2368⟩,⟨Z3359,(R Z7133 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z452 65),(R Z4745 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1433 90),(R Z5303 u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R (R Z6356 u24 24) u88 88),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3637,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3637,Z3637⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4937 u76 76) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1873,(R Z5479 u102 102),Z1873,Z1873⟩,⟨(R u116 Z2886 116),(R Z6718 u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3868,(R (R Z7765 u98 98) u122 122),Z3868,Z3868⟩⟩,⟨⟨Z926,(R Z5046 u76 76),Z926,Z926⟩,⟨Z2156,(R Z5789 u102 102),Z2156,Z2156⟩,⟨Z3194,Z6940,Z3194,Z3194⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4254 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 Z1000 116),(R Z5073 u86 86),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u44 Z2246 44),(R (R Z5812 u102 102) u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3241 63),(R (R Z6982 u94 94) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4546,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R u90 Z1335 90) u94 94),(R (R Z5204 u86 86) u112 112),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u49 Z2510 49),Z6071,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,(R Z7228 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4790 u86 86) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1509,(R Z5351 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2738 113),Z6404,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3726,(R (R Z7544 u24 24) u88 88),Z3726,Z3726⟩⟩,⟨⟨(R u79 Z751 79),(R Z4964 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1945 u40 40),Z5636,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2986,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2986,Z2986⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4306 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),Z5116,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2326,Z5842,Z2326,Z2326⟩,⟨Z3264,Z7014,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z340 79),Z4644,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5259 u102 102),Z1371,Z1371⟩,⟨(R u113 Z2535 113),Z6124,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3528,(R Z7292 u122 122),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z645 79),(R Z4894 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1618,(R (R Z5384 u86 86) u102 102),Z1618,Z1618⟩,⟨Z2781,(R (R Z6497 u94 94) u99 99),Z2781,Z2781⟩,⟨Z3759,(R Z7650 u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z768 15),(R Z5001 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,Z5699,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R (R Z6842 u68 68) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1102 u24 24),Z5146,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2356,(R Z5874 u68 68),Z2356,Z2356⟩,⟨(R Z3316 u112 112),(R (R (R Z7094 u24 24) u88 88) u122 122),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4716 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R Z5288 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2608 49),Z6212,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3602,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3602,Z3602⟩⟩,⟨⟨Z694,(R (R Z4921 u76 76) u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5408 u86 86) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3830,(R (R Z7722 u94 94) u122 122),Z3830,Z3830⟩⟩,⟨⟨Z877,(R (R Z5028 u76 76) u102 102),Z877,Z877⟩,⟨Z2144,Z5735,Z2144,Z2144⟩,⟨(R u127 Z3152 127),(R Z6907 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4494,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R Z5183 u112 112),Z1235,Z1235⟩,⟨Z2381,(R (R Z5995 u68 68) u99 99),Z2381,Z2381⟩,⟨Z3395,Z7173,Z3395,Z3395⟩⟩,⟨⟨Z481,(R Z4750 u76 76),Z481,Z481⟩,⟨Z1447,(R Z5307 u112 112),Z1447,Z1447⟩,⟨(R u116 (R u100 Z2689 100) 116),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3645,(R (R Z7504 u24 24) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,Z5493,Z1897,Z1897⟩,⟨(R u116 (R u104 Z2897 104) 116),(R Z6723 u68 68),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩,⟨Z3877,Z7806,Z3877,Z3877⟩⟩,⟨⟨Z949,(R (R Z5053 u76 76) u112 112),Z949,Z949⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5793 u102 102),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3198,(R (R (R Z6949 u24 24) u88 88) u98 98),Z3198,Z3198⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4272 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5080 u86 86),Z1023,Z1023⟩,⟨(R u44 Z2254 44),(R Z5816 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3249 127),(R Z6988 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4592 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5218 u112 112),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u49 Z2520 49),Z6095,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3467,(R (R Z7248 u98 98) u99 99),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z556 79),(R Z4809 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R Z5356 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2745 113),(R Z6412 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3735,(R (R Z7562 u24 24) u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4982 u76 76) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R Z5654 u102 102),Z1977,Z1977⟩,⟨(R Z2991 u26 26),(R (R (R Z6802 u24 24) u68 68) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,Z5127,Z1081,Z1081⟩,⟨Z2338,Z5850,Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R Z7036 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4662,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,Z5265,Z1382,Z1382⟩,⟨(R u113 Z2539 113),Z6139,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3553,(R (R Z7308 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z656 79),(R Z4908 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R (R Z5389 u86 86) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6540 u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3763,(R Z7677 u122 122),Z3763,Z3763⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5006 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2110,(R Z5719 u102 102),Z2110,Z2110⟩,⟨Z3071,(R Z6861 u68 68),Z3071,Z3071⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨Z158,Z4440,Z158,Z158⟩,⟨(R Z1150 u24 24),(R Z5159 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2360,(R Z5962 u68 68),Z2360,Z2360⟩,⟨Z3324,Z7112,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z434 65),Z4732,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z5295,Z1414,Z1414⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6272,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3616,(R Z7433 u122 122),Z3616,Z3616⟩⟩,⟨⟨Z702,(R Z4929 u76 76),Z702,Z702⟩,⟨(R Z1736 u36 36),(R (R Z5414 u86 86) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2852 127),Z6667,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3845,(R (R Z7735 u98 98) u99 99),Z3845,Z3845⟩⟩,⟨⟨(R Z888 u26 26),(R Z5037 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 Z2148 44),Z5740,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3163 127),Z6913,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4508,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),(R Z5188 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6015 u68 68),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3412,(R Z7192 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R Z485 u26 26),(R Z4759 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1470,Z5311,Z1470,Z1470⟩,⟨(R u116 (R u100 Z2693 100) 116),(R (R Z6370 u24 24) u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3671,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1920 u102 102),Z5506,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2917 49),(R (R Z6738 u68 68) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3885⟩,⟨⟨Z964,(R Z5057 u86 86),Z964,Z964⟩,⟨Z2189,(R Z5797 u102 102),Z2189,Z2189⟩,⟨Z3203,(R (R Z6957 u24 24) u88 88),Z3203,Z3203⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4284 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z5084 u86 86) u112 112),Z1032,Z1032⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5821,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3253 127),(R Z6997 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4604 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,(R Z5243 u112 112),Z1355,Z1355⟩,⟨(R u113 Z2527 113),Z6104,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3493,(R Z7255 u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u44 Z580 44),Z4852,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5364 u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2756,(R Z6454 u98 98),Z2756,Z2756⟩,⟨Z3741,(R (R Z7579 u94 94) u99 99),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z760 15),(R Z4988 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),Z5661,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3036 63),(R (R Z6808 u68 68) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4338,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1085,(R Z5134 u112 112),Z1085,Z1085⟩,⟨Z2345,(R Z5858 u112 112),Z2345,Z2345⟩,⟨(R u63 Z3272 63),(R Z7072 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4684,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,(R Z5278 u102 102),Z1392,Z1392⟩,⟨(R u49 Z2548 49),Z6163,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3575,(R (R Z7316 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z660 79),(R Z4913 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5399 u86 86) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2806,(R Z6563 u98 98),Z2806,Z2806⟩,⟨Z3810,(R (R Z7691 u94 94) u98 98),Z3810,Z3810⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2133,(R Z5724 u102 102),Z2133,Z2133⟩,⟨(R u116 Z3115 116),Z6888,(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4462,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1167,(R Z5163 u102 102),Z1167,Z1167⟩,⟨Z2364,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2364,Z2364⟩,⟨Z3341,(R Z7126 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z446 65),(R Z4736 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),(R Z5299 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u116 Z2680 116),Z6326,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3620,(R (R Z7489 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z710,(R (R Z4933 u76 76) u112 112),Z710,Z710⟩,⟨(R Z1788 u36 36),(R Z5455 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6695,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3854,(R (R Z7747 u98 98) u122 122),Z3854,Z3854⟩⟩,⟨⟨(R Z913 u86 86),(R Z5041 u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u44 Z2152 44),(R Z5748 u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3177,(R Z6935 u94 94),Z3177,Z3177⟩,Z4146⟩⟩,⟨⟨⟨Z247,Z4528,Z247,Z247⟩,⟨(R u90 Z1267 90),Z5192,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6043,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u90 Z502 90),(R Z4775 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1495 u94 94),(R (R Z5323 u86 86) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2707 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3680,(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z743 79),(R Z4953 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R u49 Z2932 49),(R Z6748 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3978⟩,⟨⟨Z969,Z5065,Z969,Z969⟩,⟨(R u44 Z2197 44),(R Z5801 u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6962 u99 99),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4246,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,Z5070,Z984,Z984⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5809 u102 102),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u63 Z3234 63),Z6974,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z272,(R Z4540 u112 112),Z272,Z272⟩,⟨(R u90 Z1317 90),(R Z5201 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6059 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R (R Z7213 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z512,Z4783,Z512,Z512⟩,⟨Z1503,(R (R Z5343 u86 86) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2731 113),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3703,(R (R (R (R Z7530 u24 24) u88 88) u98 98) u122 122),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z748 79),(R Z4959 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1942,(R Z5618 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2958 113),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4298 u86 86) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,Z5095,Z1065,Z1065⟩,⟨Z2317,(R Z5839 u112 112),Z2317,Z2317⟩,⟨(R u127 Z3259 127),(R Z7007 u99 99),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4620 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1367,(R Z5254 u112 112),Z1367,Z1367⟩,⟨(R u113 Z2532 113),Z6120,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,Z7266,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z621 15),Z4886,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5371 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2773,(R Z6490 u122 122),Z2773,Z2773⟩,⟨Z3749,(R Z7637 u94 94),Z3749,Z3749⟩⟩,⟨⟨(R u15 Z765 15),(R Z4995 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2066 104),Z5691,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3051 127),(R Z6827 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4362,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5141,Z1096,Z1096⟩,⟨Z2351,(R Z5869 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3294 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4706,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1401,(R Z5283 u102 102),Z1401,Z1401⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6192 u94 94),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3594,(R (R Z7344 u94 94) u99 99),Z3594,Z3594⟩⟩,⟨⟨Z690,(R Z4918 u76 76),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5405 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6579 u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3826,(R (R (R Z7704 u94 94) u99 99) u122 122),Z3826,Z3826⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2138 44),Z5731,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3128 63),Z6902,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4472,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),Z5176,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2369,(R Z5984 u68 68),Z2369,Z2369⟩,⟨Z3378,(R Z7135 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z459,(R (R Z4747 u76 76) u112 112),Z459,Z459⟩,⟨(R u90 Z1435 90),Z5304,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u116 Z2686 116),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3639,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4939 u76 76) u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1892,(R Z5484 u112 112),Z1892,Z1892⟩,⟨(R u104 Z2888 104),(R Z6719 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3873,(R (R Z7768 u98 98) u122 122),Z3873,Z3873⟩⟩,⟨⟨Z935,(R Z5050 u76 76),Z935,Z935⟩,⟨Z2169,(R Z5790 u102 102),Z2169,Z2169⟩,⟨Z3195,Z6942,Z3195,Z3195⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4262 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1005 116),(R Z5075 u86 86),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u44 Z2248 44),(R (R Z5813 u102 102) u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3244 63),(R (R Z6983 u94 94) u99 99),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4548,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5205 u86 86),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u49 Z2511 49),Z6078,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3463,Z7236,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4795 u86 86) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,(R Z5352 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2739 113),(R Z6405 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3729,(R (R Z7553 u24 24) u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z752 79),(R Z4965 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1946 u40 40),(R Z5648 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2988 u26 26),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4310 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u86 86),(R Z5118 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2327,(R Z5847 u112 112),Z2327,Z2327⟩,⟨(R u63 Z3265 63),(R Z7015 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4648,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,Z5261,Z1375,Z1375⟩,⟨(R u113 Z2536 113),(R Z6131 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3531,(R (R Z7293 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z646 79),(R Z4899 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5386 u86 86) u102 102) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2790,(R Z6527 u94 94),Z2790,Z2790⟩,⟨Z3760,(R (R Z7651 u98 98) u122 122),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5003 u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2104,(R Z5703 u112 112),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R (R Z6844 u68 68) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4424,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z5147,Z1129,Z1129⟩,⟨Z2357,(R Z5955 u68 68),Z2357,Z2357⟩,⟨Z3317,(R Z7097 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z424 1),(R Z4718 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1411,Z5290,Z1411,Z1411⟩,⟨(R u49 Z2610 49),(R Z6232 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R (R Z7409 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z695,(R Z4924 u76 76),Z695,Z695⟩,⟨(R Z1733 u36 36),(R Z5411 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u127 Z2846 127),Z6615,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3831,(R Z7728 u94 94),Z3831,Z3831⟩⟩,⟨⟨(R Z885 u26 26),(R Z5029 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2145,Z5736,Z2145,Z2145⟩,⟨(R u127 Z3153 127),(R Z6908 u99 99),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4498 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1247,Z5185,Z1247,Z1247⟩,⟨Z2384,(R Z5999 u68 68),Z2384,Z2384⟩,⟨Z3397,(R (R Z7174 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z482 u26 26),Z4751,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1452,(R Z5308 u112 112),Z1452,Z1452⟩,⟨(R u116 (R u100 Z2690 100) 116),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3649,(R (R Z7508 u24 24) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4945 u76 76) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R Z5495 u112 112),Z1911,Z1911⟩,⟨(R u104 Z2899 104),(R Z6729 u68 68),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3880,(R Z7817 u122 122),Z3880,Z3880⟩⟩,⟨⟨Z950,(R Z5054 u76 76),Z950,Z950⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R Z5794 u102 102),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨Z3200,(R (R (R Z6950 u24 24) u88 88) u99 99),Z3200,Z3200⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4278 u86 86) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z5081 u86 86),Z1025,Z1025⟩,⟨(R u44 Z2255 44),Z5817,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3250 127),(R (R Z6992 u98 98) u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4594 u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5220,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u49 Z2524 49),Z6096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,(R Z7249 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z557 79),Z4811,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,(R (R Z5359 u86 86) u112 112),Z1520,Z1520⟩,⟨Z2750,Z6428,Z2750,Z2750⟩,⟨Z3737,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z757 79),(R Z4984 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,Z5655,Z1989,Z1989⟩,⟨Z3018,(R (R (R Z6804 u24 24) u68 68) u88 88),Z3018,Z3018⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z5129 u102 102),Z1082,Z1082⟩,⟨Z2342,Z5851,Z2342,Z2342⟩,⟨(R u63 Z3269 63),(R (R Z7039 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z349,Z4668,Z349,Z349⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨(R u113 Z2540 113),Z6147,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3559,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z657 79),(R Z4909 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5390 u86 86),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6545 u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3764,(R Z7687 u122 122),Z3764,Z3764⟩⟩,⟨⟨Z811,(R (R Z5008 u76 76) u112 112),Z811,Z811⟩,⟨Z2112,(R (R Z5721 u102 102) u112 112),Z2112,Z2112⟩,⟨(R u44 Z3087 44),(R (R Z6873 u68 68) u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4448,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1151 u24 24),(R Z5160 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2361,(R Z5964 u68 68),Z2361,Z2361⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z437 65),(R Z4733 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1416 u26 26),Z5296,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2633 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,(R (R Z7434 u94 94) u98 98),Z3617,Z3617⟩⟩,⟨⟨Z704,(R Z4930 u76 76),Z704,Z704⟩,⟨Z1737,(R Z5415 u86 86),Z1737,Z1737⟩,⟨Z2855,(R Z6669 u122 122),Z2855,Z2855⟩,⟨Z3847,(R (R Z7739 u98 98) u99 99),Z3847,Z3847⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5038 u76 76) u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u44 Z2149 44),Z5741,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3164 127),Z6917,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4518 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),(R Z5189 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6023 u68 68),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3413,Z7198,Z3413,Z3413⟩⟩,⟨⟨(R u90 Z491 90),(R Z4764 u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1471,Z5312,Z1471,Z1471⟩,⟨(R u116 Z2695 116),(R (R Z6371 u24 24) u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3672,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4949 u76 76) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1922 u102 102),Z5508,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6742 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3911 u86 86)⟩,⟨⟨Z965,Z5058,Z965,Z965⟩,⟨(R u44 Z2191 44),(R (R Z5798 u102 102) u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3211,(R (R (R Z6958 u24 24) u88 88) u122 122),Z3211,Z3211⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4286 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z5085 u86 86),Z1046,Z1046⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5822,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3254 127),(R Z6999 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4608 u102 102) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1356,Z5244,Z1356,Z1356⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3495,(R (R Z7256 u98 98) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u44 Z581 44),(R Z4869 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5365 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2765,(R Z6455 u98 98),Z2765,Z2765⟩,⟨Z3742,(R Z7586 u94 94),Z3742,Z3742⟩⟩,⟨⟨(R u15 Z761 15),(R Z4989 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2007 104),Z5662,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3037 63),(R Z6812 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4348,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,Z5135,Z1086,Z1086⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4688,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R Z5279 u102 102),Z1393,Z1393⟩,⟨(R u49 Z2549 49),(R Z6168 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3577,(R (R Z7318 u24 24) u88 88),Z3577,Z3577⟩⟩,⟨⟨Z669,(R Z4914 u76 76),Z669,Z669⟩,⟨(R Z1657 u88 88),(R Z5400 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2814 63),(R Z6564 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3813,(R (R Z7693 u94 94) u98 98),Z3813,Z3813⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5021 u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2134,Z5725,Z2134,Z2134⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6891 u98 98),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4464,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1168,(R Z5164 u102 102),Z1168,Z1168⟩,⟨Z2365,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2365,Z2365⟩,⟨Z3352,(R (R Z7127 u94 94) u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z447 65),(R Z4739 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,Z5300,Z1425,Z1425⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z6350 u24 24) u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3632,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3632,Z3632⟩⟩,⟨⟨Z712,(R Z4934 u76 76),Z712,Z712⟩,⟨(R Z1789 u36 36),Z5462,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6714 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3860,(R Z7755 u98 98),Z3860,Z3860⟩⟩,⟨⟨Z917,(R (R Z5043 u76 76) u112 112),Z917,Z917⟩,⟨Z2153,(R Z5749 u112 112),Z2153,Z2153⟩,⟨Z3182,(R Z6936 u98 98),Z3182,Z3182⟩,Z4148⟩⟩,⟨⟨⟨Z261,Z4530,Z261,Z261⟩,⟨(R u90 Z1268 90),(R Z5193 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z503,Z4778,Z503,Z503⟩,⟨(R Z1496 u94 94),(R Z5325 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2712 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3682,(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z744 79),(R Z4954 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1932,(R Z5604 u112 112),Z1932,Z1932⟩,⟨(R u113 Z2952 113),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3982⟩,⟨⟨Z970,Z5066,Z970,Z970⟩,⟨(R u44 Z2198 44),(R (R Z5803 u102 102) u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3226 u94 94) u122 122),Z6965,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4248,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z995 u24 24) u52 52),Z5071,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u44 Z2243 44),(R Z5810 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3235 63),Z6980,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z275,Z4542,Z275,Z275⟩,⟨(R u90 Z1322 90),(R Z5202 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2478 u40 40),(R Z6063 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3458,(R (R (R Z7214 u24 24) u88 88) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z518 15),(R Z4784 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R (R Z5348 u86 86) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2732 113),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3704,(R (R (R Z7537 u24 24) u88 88) u99 99),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z749 79),(R Z4960 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1943,(R Z5623 u102 102),Z1943,Z1943⟩,⟨(R Z2961 u122 122),(R (R Z6783 u68 68) u98 98),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4300 u86 86) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1069,(R Z5098 u112 112),Z1069,Z1069⟩,⟨Z2318,Z5840,Z2318,Z2318⟩,⟨(R u127 Z3261 127),Z7010,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4628,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,Z5255,Z1369,Z1369⟩,⟨(R u113 Z2533 113),Z6122,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3522,Z7268,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z622 15),(R Z4890 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5372 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2776,(R Z6492 u122 122),Z2776,Z2776⟩,⟨Z3756,(R Z7644 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4998 u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5692,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3056 127),(R (R Z6837 u68 68) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4364,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1099 u24 24),(R Z5144 u112 112),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2352,(R Z5870 u112 112),Z2352,Z2352⟩,⟨(R u127 Z3297 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z406,(R Z4710 u112 112),Z406,Z406⟩,⟨Z1402,(R Z5284 u102 102),Z1402,Z1402⟩,⟨(R u113 Z2574 113),(R Z6195 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3595,(R (R Z7353 u98 98) u99 99),Z3595,Z3595⟩⟩,⟨⟨Z692,(R Z4919 u76 76),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5406 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6587 u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3827,(R Z7706 u94 94),Z3827,Z3827⟩⟩,⟨⟨Z864,(R (R Z5026 u76 76) u102 102),Z864,Z864⟩,⟨(R u44 Z2139 44),Z5732,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3140 63),(R (R Z6903 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4478 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z5177,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2371,(R (R Z5991 u68 68) u98 98),Z2371,Z2371⟩,⟨Z3380,Z7150,Z3380,Z3380⟩⟩,⟨⟨Z470,(R Z4748 u76 76),Z470,Z470⟩,⟨Z1438,Z5305,Z1438,Z1438⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3641,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3641,Z3641⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4940 u76 76) u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1893,(R Z5490 u112 112),Z1893,Z1893⟩,⟨(R u116 (R u104 Z2891 104) 116),(R (R Z6720 u68 68) u94 94),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩,⟨Z3874,(R Z7774 u99 99),Z3874,Z3874⟩⟩,⟨⟨Z940,(R (R Z5051 u76 76) u112 112),Z940,Z940⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),(R Z5791 u102 102),(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨Z3196,(R (R Z6947 u24 24) u88 88),Z3196,Z3196⟩,(R Z4174 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1011 116),(R Z5077 u86 86),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u44 Z2249 44),(R Z5814 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3247 63),(R Z6984 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4550,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5206 u86 86),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u49 Z2515 49),Z6079,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z7237 u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z551 79),(R Z4797 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1514,(R (R Z5354 u86 86) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2743 113),(R Z6407 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3730,(R (R Z7555 u24 24) u88 88),Z3730,Z3730⟩⟩,⟨⟨(R u79 Z753 79),(R Z4979 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1948 u40 40),Z5650,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2989 u26 26),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4312 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1074 u86 86),Z5120,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2328,(R Z5848 u112 112),Z2328,Z2328⟩,⟨(R u63 Z3266 63),Z7025,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4652,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,Z5262,Z1376,Z1376⟩,⟨(R u113 Z2537 113),(R Z6132 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,(R Z7296 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z647 79),(R Z4904 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R (R Z5387 u86 86) u102 102),Z1629,Z1629⟩,⟨(R Z2800 u102 102),(R (R Z6535 u98 98) u99 99),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3761,(R Z7658 u99 99),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z787 79),(R Z5004 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2107,(R Z5704 u112 112),Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R (R Z6846 u68 68) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4426,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z5157 u102 102),Z1141,Z1141⟩,⟨Z2358,(R Z5959 u68 68),Z2358,Z2358⟩,⟨Z3318,Z7099,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z426 1),(R Z4720 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z5292,Z1412,Z1412⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6238 u24 24) u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3614,(R Z7423 u94 94),Z3614,Z3614⟩⟩,⟨⟨Z696,(R Z4926 u76 76),Z696,Z696⟩,⟨(R Z1734 u36 36),(R (R Z5412 u86 86) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u127 Z2847 127),Z6623,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3832,(R (R Z7732 u94 94) u122 122),Z3832,Z3832⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z5032 u76 76) u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2146,Z5737,Z2146,Z2146⟩,⟨(R u127 Z3154 127),Z6909,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4500 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1248,Z5186,Z1248,Z1248⟩,⟨Z2393,(R Z6007 u68 68),Z2393,Z2393⟩,⟨Z3399,(R Z7177 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R Z483 u26 26),(R Z4752 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1464,(R Z5309 u112 112),Z1464,Z1464⟩,⟨(R u116 Z2691 116),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3661,(R (R Z7510 u24 24) u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4946 u76 76) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),Z5497,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 (R u104 Z2902 104) 116),(R (R Z6730 u68 68) u122 122),(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩,⟨Z3881,(R Z7839 u122 122),Z3881,Z3881⟩⟩,⟨⟨Z951,(R Z5055 u76 76),Z951,Z951⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z5795 u102 102),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3201,(R (R Z6951 u24 24) u88 88),Z3201,Z3201⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4280 u86 86) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,(R Z5082 u86 86),Z1026,Z1026⟩,⟨(R u44 Z2258 44),(R Z5819 u112 112),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3251 127),(R Z6993 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z300,(R Z4596 u102 102),Z300,Z300⟩,⟨Z1341,Z5236,Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R Z6098 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,(R Z7251 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R Z562 u76 76),Z4831,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1525 u26 26),(R Z5360 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2753,(R Z6448 u122 122),Z2753,Z2753⟩,⟨Z3738,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3738,Z3738⟩⟩,⟨⟨Z758,(R Z4985 u76 76),Z758,Z758⟩,⟨Z1990,(R Z5659 u112 112),Z1990,Z1990⟩,⟨(R u63 Z3024 63),(R (R (R (R Z6805 u24 24) u68 68) u88 88) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4328,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,Z5130,Z1083,Z1083⟩,⟨Z2343,(R Z5853 u112 112),Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨Z1389,Z5267,Z1389,Z1389⟩,⟨(R u49 Z2546 49),Z6148,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3560,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z658 79),(R Z4910 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5393 u86 86) u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6548 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3765,(R (R (R Z7688 u94 94) u98 98) u99 99),Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5009 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2115,(R Z5722 u102 102),Z2115,Z2115⟩,⟨(R Z3093 u52 52),(R (R Z6883 u68 68) u122 122),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4456 u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5161 u102 102) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2362,(R Z5967 u68 68),Z2362,Z2362⟩,⟨Z3327,(R Z7117 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z440 65),(R Z4734 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1421 90),Z5297,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2635 113),Z6302,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R Z7440 u94 94),Z3618,Z3618⟩⟩,⟨⟨Z706,(R Z4931 u76 76),Z706,Z706⟩,⟨Z1783,(R Z5416 u86 86),Z1783,Z1783⟩,⟨Z2859,(R Z6670 u122 122),Z2859,Z2859⟩,⟨Z3848,(R (R (R Z7740 u98 98) u99 99) u122 122),Z3848,Z3848⟩⟩,⟨⟨(R u90 Z904 90),(R Z5039 u76 76),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u44 Z2150 44),Z5745,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3165 127),(R Z6921 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4520 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1264 90),Z5190,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6028 u68 68) u122 122),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3417,(R (R Z7202 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z492,Z4766,Z492,Z492⟩,⟨Z1491,(R Z5316 u86 86),Z1491,Z1491⟩,⟨Z2700,(R (R Z6372 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3675,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4950 u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1929,(R Z5589 u102 102),Z1929,Z1929⟩,⟨(R u49 Z2921 49),(R Z6746 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3915⟩,⟨⟨Z966,Z5062,Z966,Z966⟩,⟨(R u44 Z2192 44),(R Z5799 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3217,(R Z6960 u94 94),Z3217,Z3217⟩,(R Z4190 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4290 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1048,(R Z5086 u86 86),Z1048,Z1048⟩,⟨(R u44 Z2265 44),(R Z5828 u112 112),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3255 127),(R (R Z7000 u98 98) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4612 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1363,Z5245,Z1363,Z1363⟩,⟨(R u113 Z2529 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3496,(R Z7257 u99 99),Z3496,Z3496⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4872 u102 102) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5366 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2767,(R Z6456 u98 98),Z2767,Z2767⟩,⟨Z3745,(R Z7595 u98 98),Z3745,Z3745⟩⟩,⟨⟨(R u15 Z762 15),(R Z4990 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2029 u99 99),(R Z5679 u102 102),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z3045 127),(R Z6816 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1093,Z5137,Z1093,Z1093⟩,⟨Z2348,(R Z5863 u112 112),Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4692,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R Z5280 u102 102),Z1394,Z1394⟩,⟨(R u49 Z2550 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3578,Z3578⟩⟩,⟨⟨Z671,(R Z4915 u76 76),Z671,Z671⟩,⟨Z1659,(R Z5401 u86 86),Z1659,Z1659⟩,⟨(R u63 Z2815 63),(R (R Z6566 u98 98) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3816,(R (R Z7695 u94 94) u98 98),Z3816,Z3816⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5022 u76 76) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2135,Z5726,Z2135,Z2135⟩,⟨Z3124,Z6893,Z3124,Z3124⟩,(R Z4109 u76 76)⟩⟩,⟨⟨⟨Z194,Z4466,Z194,Z194⟩,⟨Z1174,(R Z5168 u112 112),Z1174,Z1174⟩,⟨Z2366,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2366,Z2366⟩,⟨Z3355,(R Z7129 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4742 u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,Z5301,Z1427,Z1427⟩,⟨(R u116 Z2682 116),(R (R Z6352 u24 24) u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3633,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3633,Z3633⟩⟩,⟨⟨Z715,(R Z4935 u76 76),Z715,Z715⟩,⟨Z1791,(R (R Z5477 u102 102) u112 112),Z1791,Z1791⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6716 u68 68),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3861,(R Z7757 u98 98),Z3861,Z3861⟩⟩,⟨⟨Z922,(R Z5044 u76 76),Z922,Z922⟩,⟨Z2154,Z5750,Z2154,Z2154⟩,⟨Z3184,(R Z6937 u99 99),Z3184,Z3184⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨Z262,Z4532,Z262,Z262⟩,⟨Z1280,(R Z5195 u86 86),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R (R (R Z7206 u24 24) u88 88) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u90 Z504 90),(R Z4780 u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1497 u94 94),(R Z5326 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2717 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3684,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z745 79),(R Z4955 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1933,Z5605,Z1933,Z1933⟩,⟨(R u113 Z2953 113),(R Z6752 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3986 u86 86)⟩,⟨⟨Z972,Z5067,Z972,Z972⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5805 u102 102),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R (R Z3228 u94 94) u122 122),Z6969,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4250,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z996 u24 24) u52 52),Z5072,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u44 Z2245 44),(R (R Z5811 u102 102) u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3238 63),(R Z6981 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z284,Z4544,Z284,Z284⟩,⟨(R u90 Z1328 90),(R Z5203 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2509 49),(R Z6064 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,(R Z7227 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z519 15),(R Z4788 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1508,(R Z5350 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2733 113),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3706,(R (R Z7542 u24 24) u88 88),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4962 u76 76) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1944,(R Z5624 u102 102),Z1944,Z1944⟩,⟨Z2977,(R Z6791 u68 68),Z2977,Z2977⟩,Z4024⟩⟩,⟨⟨⟨Z35,(R Z4302 u86 86),Z35,Z35⟩,⟨(R Z1070 u86 86),Z5100,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2319,Z5841,Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z7012,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4636 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,Z5256,Z1370,Z1370⟩,⟨(R u113 Z2534 113),Z6123,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3527,(R Z7282 u122 122),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z634 15),Z4892,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R (R Z5383 u86 86) u102 102),Z1606,Z1606⟩,⟨Z2778,(R (R Z6495 u94 94) u98 98),Z2778,Z2778⟩,⟨Z3758,(R Z7646 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z767 15),(R Z4999 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5698 u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3057 127),(R (R Z6840 u68 68) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4366,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1100 u24 24),Z5145,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2354,Z5872,Z2354,Z2354⟩,⟨(R u127 Z3299 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4712 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,Z5285,Z1403,Z1403⟩,⟨Z2594,(R Z6196 u98 98),Z2594,Z2594⟩,⟨Z3596,(R (R Z7399 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z693,(R Z4920 u76 76),Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5407 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R Z6595 u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3829,(R Z7708 u94 94),Z3829,Z3829⟩⟩,⟨⟨Z876,(R (R Z5027 u76 76) u102 102),Z876,Z876⟩,⟨Z2143,(R Z5734 u112 112),Z2143,Z2143⟩,⟨(R u127 Z3151 127),(R Z6906 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4492,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,Z5182,Z1181,Z1181⟩,⟨Z2380,(R (R Z5992 u68 68) u98 98),Z2380,Z2380⟩,⟨Z3392,Z7159,Z3392,Z3392⟩⟩,⟨⟨Z472,(R Z4749 u76 76),Z472,Z472⟩,⟨(R Z1445 u76 76),Z5306,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u116 Z2688 116),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3642,(R (R (R Z7503 u24 24) u88 88) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4941 u76 76) u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1896,Z5492,Z1896,Z1896⟩,⟨(R u116 Z2896 116),(R (R Z6721 u68 68) u98 98),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3875,(R (R Z7796 u99 99) u122 122),Z3875,Z3875⟩⟩,⟨⟨Z948,(R (R Z5052 u76 76) u112 112),Z948,Z948⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z5792 u102 102) u112 112),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3197,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3197,Z3197⟩,(R Z4176 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4270 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5079 u86 86) u102 102),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u44 Z2252 44),(R Z5815 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3248 127),(R Z6986 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4552,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5207 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u49 Z2518 49),Z6087,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R Z7244 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),Z4806,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1515,(R Z5355 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2744 113),(R Z6411 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3733,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z754 79),(R Z4980 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1950 u40 40),Z5651,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2990 u26 26),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,Z5125,Z1075,Z1075⟩,⟨Z2329,(R Z5849 u112 112),Z2329,Z2329⟩,⟨(R u63 Z3267 63),Z7032,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4660 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R Z5264 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2538 113),(R Z6135 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,(R (R Z7307 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4905 u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R (R Z5388 u86 86) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2801 u86 86),(R Z6539 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3762,Z7665,Z3762,Z3762⟩⟩,⟨⟨(R u79 Z792 79),(R Z5005 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2108,(R Z5718 u102 102),Z2108,Z2108⟩,⟨Z3068,(R (R (R Z6847 u68 68) u98 98) u122 122),Z3068,Z3068⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4428,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1142,(R Z5158 u102 102),Z1142,Z1142⟩,⟨Z2359,(R Z5960 u68 68),Z2359,Z2359⟩,⟨Z3323,(R Z7108 u98 98),Z3323,Z3323⟩⟩,⟨⟨Z429,Z4724,Z429,Z429⟩,⟨Z1413,(R Z5294 u112 112),Z1413,Z1413⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6244,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3615,(R Z7424 u98 98),Z3615,Z3615⟩⟩,⟨⟨Z697,(R (R Z4928 u76 76) u102 102),Z697,Z697⟩,⟨(R Z1735 u36 36),(R (R Z5413 u86 86) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2850 127),Z6624,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3842,(R (R Z7733 u98 98) u99 99),Z3842,Z3842⟩⟩,⟨⟨Z887,(R Z5036 u76 76),Z887,Z887⟩,⟨(R u44 Z2147 44),(R Z5739 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3162 127),Z6911,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4502,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),(R Z5187 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6008 u68 68),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3403,(R (R Z7188 u24 24) u88 88),Z3403,Z3403⟩⟩,⟨⟨(R Z484 u26 26),Z4757,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1465,Z5310,Z1465,Z1465⟩,⟨(R u116 (R u100 Z2692 100) 116),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3665,(R (R (R Z7511 u24 24) u88 88) u122 122),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4947 u76 76) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1919 u102 102),(R Z5504 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2912,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2912,Z2912⟩,Z3882⟩,⟨⟨Z960,(R Z5056 u76 76),Z960,Z960⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R Z5796 u102 102),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨Z3202,(R (R Z6955 u24 24) u88 88),Z3202,Z3202⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4282 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R Z5083 u86 86),Z1031,Z1031⟩,⟨(R u44 Z2261 44),Z5820,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3252 127),(R Z6995 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4600 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨(R u113 Z2526 113),(R Z6100 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3491,(R Z7253 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z579,(R Z4850 u102 102),Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5362 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2755,(R Z6450 u94 94),Z2755,Z2755⟩,⟨Z3739,(R Z7567 u94 94),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4987 u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1998 u40 40),Z5660,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3025 63),(R (R Z6807 u68 68) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4334 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1084,Z5131,Z1084,Z1084⟩,⟨Z2344,(R Z5857 u112 112),Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4680 u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R Z5277 u102 102),Z1390,Z1390⟩,⟨(R u49 Z2547 49),Z6155,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R (R (R Z7311 u24 24) u88 88) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4912 u76 76) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),(R Z5397 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6555 u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3773,(R (R Z7689 u94 94) u98 98),Z3773,Z3773⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5010 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2131,(R Z5723 u102 102),Z2131,Z2131⟩,⟨(R u116 Z3106 116),(R (R Z6887 u24 24) u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4460,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1154 u24 24),(R Z5162 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2363,(R Z5970 u68 68),Z2363,Z2363⟩,⟨Z3335,(R (R Z7118 u94 94) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4735 u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1422 90),Z5298,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z6311 u98 98),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3619,(R Z7488 u122 122),Z3619,Z3619⟩⟩,⟨⟨Z708,(R Z4932 u76 76),Z708,Z708⟩,⟨(R Z1787 u36 36),(R Z5417 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6672 u122 122),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3849,(R Z7742 u98 98),Z3849,Z3849⟩⟩,⟨⟨(R u90 Z905 90),(R Z5040 u76 76),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u44 Z2151 44),(R Z5747 u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3166 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4524,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1265 90),Z5191,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6031,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,(R (R Z7203 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u90 Z495 90),(R Z4768 u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1494 u94 94),(R (R Z5318 u86 86) u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2706 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3677,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3677,Z3677⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4951 u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1930,(R Z5599 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2930 49),(R (R Z6747 u68 68) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z3976 u76 76)⟩,⟨⟨Z967,(R Z5064 u102 102),Z967,Z967⟩,⟨(R u44 Z2193 44),(R Z5800 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3224 u122 122),(R Z6961 u98 98),(R Z3224 u122 122),(R Z3224 u122 122)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4292 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1063,(R Z5087 u86 86),Z1063,Z1063⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5833 u112 112),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3257 127),(R Z7001 u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4616 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,Z5246,Z1364,Z1364⟩,⟨(R u113 Z2530 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,(R Z7259 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z586,(R Z4874 u102 102),Z586,Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5369 u86 86) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2768,Z6470,Z2768,Z2768⟩,⟨Z3746,(R (R Z7633 u94 94) u98 98),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z763 15),(R Z4991 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5686,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3049 127),(R (R Z6817 u68 68) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4354 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1094,(R Z5139 u102 102),Z1094,Z1094⟩,⟨Z2349,(R Z5864 u112 112),Z2349,Z2349⟩,⟨(R u127 Z3291 127),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4696 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1399,(R (R Z5281 u102 102) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2551 49),Z6184,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3585,(R Z7332 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z679,(R Z4916 u76 76),Z679,Z679⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5402 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2823 63),(R (R Z6568 u98 98) u122 122),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3817,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3817,Z3817⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5023 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2136,(R Z5728 u112 112),Z2136,Z2136⟩,⟨(R u63 Z3125 63),Z6899,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4468,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R Z5174 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2367,(R Z5980 u68 68),Z2367,Z2367⟩,⟨Z3357,(R Z7131 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z450 65),(R Z4744 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1431 90),Z5302,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R (R Z6354 u24 24) u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3635,(R (R Z7499 u24 24) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R Z718 u94 94),(R Z4936 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1871,(R Z5478 u102 102),Z1871,Z1871⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z6717 u24 24) u68 68) u88 88),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3866,(R (R Z7758 u98 98) u122 122),Z3866,Z3866⟩⟩,⟨⟨Z925,(R Z5045 u76 76),Z925,Z925⟩,⟨Z2155,Z5751,Z2155,Z2155⟩,⟨Z3188,Z6938,Z3188,Z3188⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨Z263,Z4536,Z263,Z263⟩,⟨Z1287,(R Z5197 u86 86),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6051,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,(R (R Z7207 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u90 Z505 90),Z4781,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1499,(R Z5340 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2719 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3688,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4957 u76 76) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1934,Z5606,Z1934,Z1934⟩,⟨(R u113 Z2955 113),(R Z6762 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3990⟩,⟨⟨Z973,Z5068,Z973,Z973⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5806 u102 102),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z6971 u94 94),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩,Z4232⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23701 ok23701)
