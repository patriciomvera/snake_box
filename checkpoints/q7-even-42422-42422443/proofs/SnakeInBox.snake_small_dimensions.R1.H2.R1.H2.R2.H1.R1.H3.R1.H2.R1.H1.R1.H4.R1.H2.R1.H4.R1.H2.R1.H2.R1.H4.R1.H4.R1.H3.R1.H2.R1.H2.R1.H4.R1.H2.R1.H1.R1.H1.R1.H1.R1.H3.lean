import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981874339434151964) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 136351925076026) (lf 12953329809) (lf 12953329809)) (node (lf 47834460741651) (lf 14496030776) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980599019) (lf 990895278289027128) (lf 16980599019) (lf 16980599019))) (node (node (lf 7453250302387237781643) (lf 6420223621556246741008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 9150593972437638709312) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101305051) (lf 122609640210514) (lf 15101305051) (lf 15101305051)) (node (lf 17249050817) (lf 129749620686928) (lf 17249050817) (lf 17249050817))) (node (node (lf 46730922074131) (lf 102264782405656) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107989974220161174) (lf 105012487913480) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13282196226605860028456) (lf 8707709954294892953608) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162419)) (node (node (lf 15944730714125) (lf 8265069172313467502620) (lf 15944730714125) (lf 15944730714125)) (node (lf 680003) (lf 1004393987374891044) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 909808493555810324) (lf 1990771) (lf 1990771)) (lf 3514795))) (node (node (node (lf 1105927) (lf 688163) (lf 1105927) (lf 1105927)) (node (lf 10773348921001831055364) (lf 14362001492) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327135158293) (lf 108864469598278) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658288700) (lf 120960775323704) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3154255887) (lf 123154966773776) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260774) (lf 8855419053356566134862) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827035) (lf 129755190755432) (lf 1827035) (lf 1827035)) (lf 3318163)) (node (node (lf 10268893331) (lf 8265006119719660945432) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232307) (lf 860277698176778252) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224444023324234301610) (lf 74774575972360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408193)) (node (node (lf 6936696433977169445004) (lf 105564391079976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630345) (lf 122606553202724) (lf 1630345) (lf 1630345)) (node (lf 68727597867109) (lf 909808496374530068) (lf 68727597867109) (lf 68727597867109)) (lf 3309933))) (node (node (node (lf 1122313) (lf 102265520816186) (lf 1122313) (lf 1122313)) (node (lf 8486322024707362447522) (lf 138553498501216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 136903762043033) (lf 111057050402890) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007735) (lf 990895278289190972) (lf 1007735) (lf 1007735))) (node (node (lf 9346855575561) (lf 8855364976076177129488) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369155862459121680) (lf 1135039055815114836) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 876645) (lf 630578722407284744) (lf 876645) (lf 876645)) (lf 3408153)) (node (node (lf 10330428896601853558792) (lf 9298140881439586730008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 76972189941772) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584211047) (lf 846753699786588172) (lf 7584211047) (lf 7584211047)) (lf 3359055)) (node (node (lf 1319063) (lf 1134999473396285480) (lf 1319063) (lf 1319063)) (node (lf 14698504331) (lf 118760074952742) (lf 14698504331) (lf 14698504331)) (node (lf 16712130803) (lf 747687705076613156) (lf 16712130803) (lf 16712130803)) (lf 3187075))) (node (node (node (lf 11342651529) (lf 684626313834856464) (lf 11342651529) (lf 11342651529)) (node (lf 31338833158153) (lf 8265006138411358617658) (lf 31338833158153) (lf 31338833158153)) (node (lf 9224371956933029675162) (lf 120959097602128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 990902974870585418) (lf 1958079) (lf 1958079))) (node (node (lf 1543675923) (lf 9150593946049359642640) (lf 1543675923) (lf 1543675923)) (node (lf 12685041813) (lf 860264503768612872) (lf 12685041813) (lf 12685041813)) (node (lf 7852564517) (lf 972867688592605192) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 1946378251) (lf 105563585773596) (lf 1946378251) (lf 1946378251)) (node (lf 516143) (lf 122605479067668) (lf 516143) (lf 516143)) (node (lf 62129856946281) (lf 76972793921548) (lf 62129856946281) (lf 62129856946281)) (lf 3359063)) (node (node (lf 2214830097) (lf 138550143057966) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 1004423674591936554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872496543863466164280) (lf 118758396330022) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 10939924496)))) (node (node (node (node (lf 155659) (lf 11274838056) (lf 155659) (lf 155659)) (node (lf 303139) (lf 117660629778496) (lf 303139) (lf 303139)) (node (lf 102158438020455122562727954) (lf 129755190755384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315707) (lf 990900775847247928) (lf 16846315707) (lf 16846315707))) (node (node (lf 9887580933094851559428) (lf 7895963147455695224848) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 963883575726997582) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 139103053766813) (lf 122610312216668) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952545) (lf 118761349611602) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182981044251920580612) (lf 117657945423896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 118756383383560) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315742763) (lf 8117459179931387346952) (lf 7315742763) (lf 7315742763)) (lf 3326259)) (node (node (lf 51131384569877) (lf 981870486714220572) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630687883271) (lf 122606552809508) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255332435) (lf 81370840236052) (lf 8255332435) (lf 8255332435)) (lf 3228003))) (node (node (node (lf 4764803079) (lf 14631067738) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 16643981396) (lf 56628540203047) (lf 56628540203047)) (node (lf 1531287651155091476) (lf 118760544133190) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 139105067180221) (lf 120954064437304) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5301723143) (lf 7084369458605781860368) (lf 5301723143) (lf 5301723143)) (node (lf 4362461225) (lf 9150666037728258162766) (lf 4362461225) (lf 4362461225)) (node (lf 12987084341976450695248) (lf 129750157590623) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3260681)) (node (node (lf 12282159251) (lf 8265069170114444247064) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 860280996711710732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13429788193594314408036) (lf 990910674404868104) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 119858042454056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 860280998456541222) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681444) (lf 81370840432660) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 1008919577168183374) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 8855364992568851546158) (lf 1384489) (lf 1384489)) (node (lf 16711884953) (lf 122610043666506) (lf 16711884953) (lf 16711884953)) (node (lf 2105595) (lf 8707809062073997606972) (lf 2105595) (lf 2105595))) (node (node (lf 44531361882121) (lf 1008885487811330064) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 9150566962934502342742) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 106994141370981130044981282) (lf 7305577260705321746440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 119307280507029) (lf 9150666008041444212760) (lf 119307280507029) (lf 119307280507029)) (node (lf 1423205656265465914) (lf 1004423672578670604) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7449731119) (lf 945832893065134092) (lf 7449731119) (lf 7449731119)) (lf 3539279)) (node (node (lf 1269911) (lf 9298167911833444024360) (lf 1269911) (lf 1269911)) (node (lf 1663117) (lf 105014501376038) (lf 1663117) (lf 1663117)) (node (lf 16577880279) (lf 90166933258276) (lf 16577880279) (lf 16577880279)) (lf 3416479))) (node (node (node (lf 5033271307) (lf 8855121781696298680336) (lf 5033271307) (lf 5033271307)) (node (lf 7046897705) (lf 9298167921729048674362) (lf 7046897705) (lf 7046897705)) (node (lf 53332555817045) (lf 6980100176) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 990902976481296458) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570453523) (lf 85772107743256) (lf 5570453523) (lf 5570453523)) (node (lf 12617924772) (lf 860277697908342792) (lf 12617924772) (lf 12617924772)) (node (lf 6912794663) (lf 747672311913824264) (lf 6912794663) (lf 6912794663)) (lf 3211559)) (node (node (lf 85232590957988797898440714) (lf 119857237147676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564847) (lf 1004413777510744084) (lf 1564847) (lf 1564847)) (node (lf 62129722695761) (lf 118756651892748) (lf 62129722695761) (lf 62129722695761)) (lf 3539287)) (node (node (lf 4362346521) (lf 12214501430) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998018190) (lf 1062972119015325738) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181909238) (lf 846770192461004842) (lf 17181909238) (lf 17181909238)) (lf 1080943082922598416)))) (node (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 136352327729216) (lf 1351843) (lf 1351843)) (node (lf 133605361344659) (lf 1004418178241675324) (lf 133605361344659) (lf 133605361344659)) (node (lf 2072701) (lf 990902974870536248) (lf 2072701) (lf 2072701))) (node (node (lf 1206980094371930116) (lf 95667175669776) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1433647) (lf 1117005965339295822) (lf 1433647) (lf 1433647)) (node (lf 16980353181) (lf 129757339123820) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 129756868477032) (lf 3162371) (lf 3162371))) (node (node (lf 10537345173) (lf 136349643374616) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 105012488110088) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040960235) (lf 7748542312855034740744) (lf 16040960235) (lf 16040960235)) (lf 3522871)) (node (node (lf 85837127663781805736280084) (lf 8265123215508996046876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14430101703) (lf 909832139095752740) (lf 14430101703) (lf 14430101703)) (node (lf 16577880243) (lf 7453331363877431509012) (lf 16577880243) (lf 16577880243)) (lf 3211625))) (node (node (node (lf 9597689991) (lf 16107044899) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 136353804124246) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311441748167) (lf 108864469794886) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606910140) (lf 891816087292264508) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11745239183) (lf 864770298930003984) (lf 11745239183) (lf 11745239183)) (node (lf 7583834159) (lf 1008926169741606996) (lf 7583834159) (lf 7583834159)) (node (lf 12987084341976450596896) (lf 630578718380752904) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3195149)) (node (node (lf 14429905047) (lf 981868287690965016) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 122604942196748) (lf 138001394393259) (lf 138001394393259)) (node (lf 1639378441600868452) (lf 990866692597579784) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3293511)) (node (node (lf 778273) (lf 138549740404776) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 122606687027238) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147507) (lf 990910675210174484) (lf 8121147507) (lf 8121147507)) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 1080987066810892384) (lf 84122371432583) (lf 84122371432583)) (node (lf 2751782921) (lf 9150422830154240180278) (lf 2751782921) (lf 2751782921)) (node (lf 67626072694859) (lf 1062960575552520266) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105535) (lf 118759873216572) (lf 2105535) (lf 2105535))) (node (node (lf 88520417976457) (lf 8043744265628499492880) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550824083) (lf 8855446081551400173658) (lf 12550824083) (lf 12550824083)) (node (lf 1925283) (lf 8117233999950018412552) (lf 1925283) (lf 1925283)) (lf 3359007)) (node (node (lf 720660063086346376) (lf 6862945485923151052828) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559197) (lf 1062972117002059788) (lf 12953559197) (lf 12953559197)) (node (lf 16175194287) (lf 76973599031308) (lf 16175194287) (lf 16175194287)) (lf 3260753)) (node (node (lf 1237135) (lf 105564793733166) (lf 1237135) (lf 1237135)) (node (lf 1810573) (lf 122606687518758) (lf 1810573) (lf 1810573)) (node (lf 16577650871) (lf 972880884611383332) (lf 16577650871) (lf 16577650871)) (lf 3359103))) (node (node (node (lf 9597722763) (lf 7600761199080276983824) (lf 9597722763) (lf 9597722763)) (node (lf 92919873962120) (lf 8855365002464456196160) (lf 92919873962120) (lf 92919873962120)) (node (lf 51133398294557) (lf 129757338239056) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 115456506216528) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161191059) (lf 8264843990133075312664) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 860280996443275272) (lf 31339772698647) (lf 31339772698647)) (node (lf 15503777959) (lf 74772159856648) (lf 15503777959) (lf 15503777959)) (lf 3244331)) (node (node (lf 14698127515) (lf 138548935098396) (lf 14698127515) (lf 14698127515)) (node (lf 141300197728417) (lf 118757188689940) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584161873) (lf 6936714443421567451156) (lf 7584161873) (lf 7584161873)) (lf 3244381)) (node (node (lf 6510092321) (lf 131953610063926) (lf 6510092321) (lf 6510092321)) (node (lf 62127843434513) (lf 1004423675128807474) (lf 62127843434513) (lf 62127843434513)) (node (lf 17181909208) (lf 990885382684540970) (lf 17181909208) (lf 17181909208)) (lf 10939990040)))) (node (node (node (node (lf 2483101701) (lf 12885426211) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 123159127523406) (lf 1351717) (lf 1351717)) (node (lf 133055538421906) (lf 122608163913788) (lf 133055538421906) (lf 133055538421906)) (node (lf 68727329366077) (lf 6979977272) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537279629) (lf 113259361976336) (lf 10537279629) (lf 10537279629)) (node (lf 96218744414351) (lf 8855401038958056620110) (lf 96218744414351) (lf 96218744414351)) (node (lf 778331) (lf 120953259155548) (lf 778331) (lf 778331)) (lf 3227907)) (node (node (lf 1677910023) (lf 8264961083723387158552) (lf 1677910023) (lf 1677910023)) (node (lf 66524279021593) (lf 1062972116733624328) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040943819) (lf 118756383260680) (lf 16040943819) (lf 16040943819)) (lf 3522875)) (node (node (lf 86322065875085) (lf 9298167905236374257692) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430036103) (lf 118758262431780) (lf 14430036103) (lf 14430036103)) (node (lf 1126035163082014898) (lf 846758100785922068) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3178861))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 136354072559706) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101272279) (lf 1062972120894373958) (lf 15101272279) (lf 15101272279)) (node (lf 1153060608667254972) (lf 909830485801779260) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 11745222791) (lf 927820693713305616) (lf 11745222791) (lf 11745222791)) (node (lf 7583637521) (lf 1080987063388209236) (lf 7583637521) (lf 7583637521)) (node (lf 9445746397716005191840) (lf 630578719991365640) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277077)) (node (node (lf 31337759301641) (lf 8265105198911463276568) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 1004411577950584844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980517101) (lf 6936642381429482881036) (lf 16980517101) (lf 16980517101)) (lf 3244363)) (node (node (lf 188431) (lf 8265069178910537269288) (lf 188431) (lf 188431)) (node (lf 14698537163) (lf 909832139229970470) (lf 14698537163) (lf 14698537163)) (node (lf 7986896951) (lf 1062930883705405460) (lf 7986896951) (lf 7986896951)) (lf 3424633))) (node (node (node (lf 11342520455) (lf 6715299469142098378768) (lf 11342520455) (lf 11342520455)) (node (lf 57727112241161) (lf 9150512902146787754038) (lf 57727112241161) (lf 57727112241161)) (node (lf 104576584825608357357961242) (lf 115461539381328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 118760544010310) (lf 2023663) (lf 2023663))) (node (node (lf 87970662170764) (lf 8265123208911926280208) (lf 87970662170764) (lf 87970662170764)) (node (lf 133602945163411) (lf 9298240000213807661152) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852597349) (lf 7305649318299359805448) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 972865490711134344) (lf 8264898035527627112476) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1135012671898730652) (lf 860278798225293332) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911023) (lf 891789699818504204) (lf 16040911023) (lf 16040911023)) (lf 3227987)) (node (node (lf 1826959) (lf 119858445107246) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 105014769614890) (lf 1695823) (lf 1695823)) (node (lf 70926621122617) (lf 990910676283916324) (lf 70926621122617) (lf 70926621122617)) (lf 3473791))) (node (node (node (lf 11476787339) (lf 8855139796094808195088) (lf 11476787339) (lf 11476787339)) (node (lf 11342741640) (lf 8043744292016778559552) (lf 11342741640) (lf 11342741640)) (node (lf 68725987057693) (lf 118761349439570) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 14496464976) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161436819) (lf 8043537104443686584344) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1004411577682149384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66528037642281) (lf 74773770469384) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 14698111115) (lf 8043645193033766928412) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151776) (lf 122605479460884) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175186156) (lf 6936741465019331723284) (lf 16175186156) (lf 16175186156)) (lf 3408225)) (node (node (lf 15100813469) (lf 113262180548666) (lf 15100813469) (lf 15100813469)) (node (lf 1513271052884099088) (lf 122608834625592) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389615707) (lf 891816085010481208) (lf 8389615707) (lf 8389615707)) (lf 10940022812))))) (node (node (node (node (node (lf 90117) (lf 1134996726765027356) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 138550948364346) (lf 15100813457) (lf 15100813457)) (node (lf 63228026183699) (lf 14497079352) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599003) (lf 103361072824376) (lf 16980599003) (lf 16980599003))) (node (node (lf 1155085) (lf 7084306408210998558736) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 9298167925027583557696) (lf 129205167055019) (lf 129205167055019)) (node (lf 139103322218715) (lf 1062972121699680338) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018097) (lf 7785480272) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944596496389) (lf 105563317338136) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974220062870) (lf 74773166686216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925227) (lf 846751504521461768) (lf 1925227) (lf 1925227)) (lf 3195187)) (node (node (lf 18143888187405) (lf 8855364982673246896156) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 860280998322323492) (lf 1630279) (lf 1630279)) (node (lf 8255348851) (lf 81369229623316) (lf 8255348851) (lf 8255348851)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 1335380) (lf 1006706695) (lf 1006706695)) (node (lf 1315106069256880132) (lf 14630469716) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327672045589) (lf 108858027147334) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672121417788) (lf 14496366648) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260750) (lf 9298140911126400680014) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827031) (lf 129757338239080) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 10268893319) (lf 8855301930079440338968) (lf 10268893319) (lf 10268893319)) (node (lf 67623924949035) (lf 1004392886252634124) (lf 67623924949035) (lf 67623924949035)) (node (lf 1941613) (lf 8117513223126915891208) (lf 1941613) (lf 1941613)) (lf 3440961)) (node (node (lf 8117288054694580748428) (lf 113260972589096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564253833) (lf 1062954526426628132) (lf 14564253833) (lf 14564253833)) (node (lf 68727597867093) (lf 945837291111841812) (lf 68727597867093) (lf 68727597867093)) (lf 3342701))) (node (node (node (lf 13745036271623) (lf 981886984287633466) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 136355548954736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16711950553) (lf 122609103142986) (lf 16711950553) (lf 16711950553)) (node (lf 974959) (lf 103361072988220) (lf 974959) (lf 974959))) (node (node (lf 1140973581) (lf 9150512881256066826256) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 1135043453861691476) (lf 1466419) (lf 1466419)) (node (lf 876647) (lf 6051198663690790535176) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 10330428900450345598984) (lf 8855446045267516456984) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 1004418175020449804) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584211023) (lf 891789696731381772) (lf 7584211023) (lf 7584211023)) (lf 3440975)) (node (node (lf 1319055) (lf 8265105207707556298792) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212746) (lf 122610043371558) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712130791) (lf 6936741473815424745508) (lf 16712130791) (lf 16712130791)) (lf 3219847))) (node (node (node (lf 756688309946753158) (lf 7895891089861657165840) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 57728185999397) (lf 9150449853951027707962) (lf 57728185999397) (lf 57728185999397)) (node (lf 9224371956933029609626) (lf 120952655151184) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 1062960569982255178) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1812111379) (lf 9298167898639304491024) (lf 1812111379) (lf 1812111379)) (node (lf 12013838485) (lf 630578720997998600) (lf 12013838485) (lf 12013838485)) (node (lf 1892455) (lf 8117306057544056471560) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 3959660571) (lf 113260167282716) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 1004406080929234964) (lf 1581247) (lf 1581247)) (node (lf 7584211053) (lf 1062926485121794060) (lf 7584211053) (lf 7584211053)) (lf 3408215)) (node (node (lf 4362346525) (lf 102266795671606) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998051014) (lf 105014769811498) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259417144) (lf 91266444886054) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 9664225296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783718705078321192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 119859653066816) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 129757338239032) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 108859436351544) (lf 16846250203) (lf 16846250203))) (node (node (lf 1206973497100812292) (lf 8043537100045640073232) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1053937981793255562) (lf 981897974504915022) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16980386013) (lf 14496366687) (lf 16980386013) (lf 16980386013)) (node (lf 17248952513) (lf 120960775422044) (lf 17248952513) (lf 17248952513))) (node (node (lf 10182981046450943836164) (lf 119856968712216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 122610043125768) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449960523) (lf 891787499989942280) (lf 7449960523) (lf 7449960523)) (lf 3359031)) (node (node (lf 51131384569869) (lf 1008892084881096732) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 891817740586237988) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255332403) (lf 1062930883168108564) (lf 8255332403) (lf 8255332403)) (lf 3309923))) (node (node (node (lf 4764852231) (lf 15033172003) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120685952419553314) (lf 16912449620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1761367) (lf 122610043633734) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 129749620686904) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5301985295) (lf 8855256889685120040976) (lf 5301985295) (lf 5301985295)) (node (lf 3154452497) (lf 981902372551442516) (lf 3154452497) (lf 3154452497)) (node (lf 12986944728738600452128) (lf 129757338304620) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293449)) (node (node (lf 14429642899) (lf 8855364980474223640600) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 1004396184787566604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1639371844329750628) (lf 118756383457288) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3162439)) (node (node (lf 8117414157133615890572) (lf 123156577386536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829979639883) (lf 860285396503117862) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724918087124272316500) (lf 1062930883168305172) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3195253))) (node (node (node (lf 9740061028098481635332) (lf 1080977167783411747) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751782949) (lf 8265105211006091182126) (lf 2751782949) (lf 2751782949)) (node (lf 1117015867454570648) (lf 1004423676739420234) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2105591) (lf 990910677894529084) (lf 2105591) (lf 2105591))) (node (node (lf 5435957261) (lf 1080943082922999824) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 9298140915524447191126) (lf 12550856883) (lf 12550856883)) (node (lf 1925351) (lf 7453151213295266594824) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 88520954912905) (lf 9298239960631389061144) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559227) (lf 105012756545548) (lf 12953559227) (lf 12953559227)) (node (lf 16175194347) (lf 118756651499532) (lf 16175194347) (lf 16175194347)) (lf 3178833)) (node (node (lf 1269903) (lf 9150666016837537234984) (lf 1269903) (lf 1269903)) (node (lf 14832722061) (lf 1062954526560845862) (lf 14832722061) (lf 14832722061)) (node (lf 16577880247) (lf 7305757420083579682852) (lf 16577880247) (lf 16577880247)) (lf 3441021))) (node (node (node (lf 5033287691) (lf 9150269686876188377104) (lf 5033287691) (lf 5033287691)) (node (lf 7046766601) (lf 9298276008120105762874) (lf 7046766601) (lf 7046766601)) (node (lf 68725987057755) (lf 14966128720) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 118761349333072) (lf 8658067553) (lf 8658067553))) (node (node (lf 10134659219) (lf 6862891440528599253016) (lf 10134659219) (lf 10134659219)) (node (lf 12617924756) (lf 1004392885984198664) (lf 12617924756) (lf 12617924756)) (node (lf 16040911015) (lf 846751500763332616) (lf 16040911015) (lf 16040911015)) (lf 3260711)) (node (node (lf 10537361555) (lf 123155772080156) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 105013293219860) (lf 1581121) (lf 1581121)) (node (lf 7584194665) (lf 118756651991052) (lf 7584194665) (lf 7584194665)) (lf 3359067)) (node (node (lf 6509830169) (lf 117659958689846) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092016033906830) (lf 122606955954218) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140754200477912) (lf 93463857528874) (lf 140754200477912) (lf 140754200477912)) (lf 1080953530431176720)))) (node (node (node (node (lf 89070240874630) (lf 12214255651) (lf 89070240874630) (lf 89070240874630)) (node (lf 1368227) (lf 138551351017536) (lf 1368227) (lf 1368227)) (node (lf 133055538446547) (lf 1004423675799896124) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727732084845) (lf 111058459639864) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86321394720907) (lf 100065222246416) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154468903) (lf 1135020364117213262) (lf 3154468903) (lf 3154468903)) (node (lf 1135030266232520860) (lf 14496464959) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 129756868542572) (lf 3187075) (lf 3187075))) (node (node (lf 85772108734610) (lf 138548666662936) (lf 85772108734610) (lf 85772108734610)) (node (lf 35737953443865) (lf 122604674154504) (lf 35737953443865) (lf 35737953443865)) (node (lf 16846266603) (lf 8117477194329896861704) (lf 16846266603) (lf 16846266603)) (lf 3359035)) (node (node (lf 85837127663781805736280076) (lf 8855419025868775440412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503843527) (lf 1004413778584485924) (lf 15503843527) (lf 15503843527)) (node (lf 16846315731) (lf 846758099175309332) (lf 16846315731) (lf 16846315731)) (lf 3228009))) (node (node (node (lf 10134560903) (lf 16107462768) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 138552827412566) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076798002144061571222) (lf 122608834904134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606779068) (lf 891816088097570876) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13892722831) (lf 8265006115321614434320) (lf 13892722831) (lf 13892722831)) (node (lf 7583686673) (lf 1080983764853276756) (lf 7583686673) (lf 7583686673)) (node (lf 141302345474265) (lf 6936606350433440595976) (lf 141302345474265) (lf 141302345474265)) (lf 3244301)) (node (node (lf 7896026202252887867526) (lf 1008889885857841176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001260109995) (lf 1004406080392364044) (lf 138001260109995) (lf 138001260109995)) (node (lf 139104396091627) (lf 1062924286098735112) (lf 139104396091627) (lf 139104396091627)) (lf 3342663)) (node (node (lf 221207) (lf 8264961092519480180776) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 860290894061338662) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147495) (lf 118757188861972) (lf 8121147495) (lf 8121147495)) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 1117015863829921888) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046766631) (lf 7600923349557583544374) (lf 7046766631) (lf 7046766631)) (node (lf 50033349713947) (lf 1062972121162809418) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056439) (lf 8707854098070271393852) (lf 2056439) (lf 2056439))) (node (node (lf 720655664502898824) (lf 8265105194513416765456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308986035) (lf 9150593986731289870426) (lf 16308986035) (lf 16308986035)) (node (lf 1990819) (lf 666607519426314248) (lf 1990819) (lf 1990819)) (lf 3408159)) (node (node (lf 7969714099905612644488) (lf 756690504942682140) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980123837) (lf 76973599350796) (lf 16980123837) (lf 16980123837)) (node (lf 16040943823) (lf 846753701128798220) (lf 16040943823) (lf 16040943823)) (lf 3293521)) (node (node (lf 1564823) (lf 113261375242286) (lf 1564823) (lf 1564823)) (node (lf 1941645) (lf 105014769418282) (lf 1941645) (lf 1941645)) (node (lf 9150697582724241866934) (lf 118758262308900) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3383707))) (node (node (node (lf 10403029131) (lf 702640712344371216) (lf 10403029131) (lf 10403029131)) (node (lf 11342758052) (lf 9150512907644345892928) (lf 11342758052) (lf 11342758052)) (node (lf 68725718605853) (lf 12818743376) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 120960775323728) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013723795) (lf 8855139800492854706200) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 122604673761288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108016365720617126) (lf 945830694041878536) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260715)) (node (node (lf 12550627475) (lf 8264979100320919928860) (lf 12550627475) (lf 12550627475)) (node (lf 106115624304800) (lf 122610043224084) (lf 106115624304800) (lf 106115624304800)) (node (lf 111225898279995991999184976) (lf 738671710534139924) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3277149)) (node (node (lf 10805813401) (lf 136351656640566) (lf 10805813401) (lf 10805813401)) (node (lf 62128917192721) (lf 122607492726834) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056315) (lf 118759201636402) (lf 2056315) (lf 2056315)) (lf 10201096216)))) (node (node (node (node (lf 1409392645) (lf 12886237248) (lf 1409392645) (lf 1409392645)) (node (lf 1315073083908046852) (lf 131955220676686) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1089990970954113170) (lf 909835989198389318) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727329235005) (lf 129749620490296) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85771571798154) (lf 9664364560) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384971431) (lf 9150548944137946316878) (lf 131403384971431) (lf 131403384971431)) (node (lf 778327) (lf 122610311299164) (lf 778327) (lf 778327)) (lf 3260675)) (node (node (lf 3691192343) (lf 8855256894083166552088) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 74774576095240) (lf 1531963) (lf 1531963)) (node (lf 16040943787) (lf 990866690986868744) (lf 16040943787) (lf 16040943787)) (lf 3178813)) (node (node (lf 121506572230805) (lf 95668786282536) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 122610043355172) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727597867123) (lf 8707709960891962720276) (lf 68727597867123) (lf 68727597867123)) (lf 3195245))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (node (lf 136904298930391) (lf 108859436556358) (lf 136904298930391) (lf 136904298930391)) (node (lf 1056891) (lf 909830486607085628) (lf 1056891) (lf 1056891))) (node (node (lf 13892706439) (lf 7896134284241535614992) (lf 13892706439) (lf 13892706439)) (node (lf 7583834129) (lf 1117015860944044116) (lf 7583834129) (lf 7583834129)) (node (lf 1153045214564941984) (lf 972854494452875272) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293461)) (node (node (lf 31337759285257) (lf 8855401009271242670104) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 909832137485139980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138554573168874) (lf 666609716033650700) (lf 138554573168874) (lf 138554573168874)) (lf 3260747)) (node (node (lf 778263) (lf 8855364989270316662824) (lf 778263) (lf 778263)) (node (lf 15772278987) (lf 1004413778718703654) (lf 15772278987) (lf 15772278987)) (node (lf 7986798679) (lf 747687701855387684) (lf 7986798679) (lf 7986798679)) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 6862873421732043227152) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825541157) (lf 8855401025763917086774) (lf 3825541157) (lf 3825541157)) (node (lf 104576584825608357357895706) (lf 122609640030288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 1062958370958999622) (lf 2023647) (lf 2023647))) (node (node (lf 87970662170760) (lf 8855419019271705673744) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213598867) (lf 9298276037806919712880) (lf 133603213598867) (lf 133603213598867)) (node (lf 7047258149) (lf 7453223270889304653832) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 972865490711117960) (lf 95667980976156) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 532543) (lf 1004393986301149204) (lf 532543) (lf 532543)) (node (lf 16040714415) (lf 909804098328018956) (lf 16040714415) (lf 16040714415)) (lf 3391829)) (node (node (lf 8191210140627507527822) (lf 123156980039726) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 122606955659306) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306077753) (lf 118758262505508) (lf 66528306077753) (lf 66528306077753)) (lf 3506559))) (node (node (node (lf 11476885643) (lf 9150287701274697891856) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 8265123235300205346880) (lf 1400875) (lf 1400875)) (node (lf 68725718556701) (lf 122610043732050) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050873) (lf 120953259130960) (lf 17249050873) (lf 17249050873))) (node (node (lf 7748434236364146507923) (lf 8264898033328603856920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 909832137216704520) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 13282160193960349040680) (lf 74774575775752) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178801)) (node (node (lf 14698373275) (lf 8265006121918684200988) (lf 14698373275) (lf 14698373275)) (node (lf 140750441922720) (lf 1062972117538930708) (lf 140750441922720) (lf 140750441922720)) (node (lf 140753663541484) (lf 765693308298412052) (lf 140753663541484) (lf 140753663541484)) (lf 3440993)) (node (node (lf 10805780625) (lf 12482936890) (lf 10805780625) (lf 10805780625)) (node (lf 1513271053890756624) (lf 122609103093816) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389615675) (lf 909830483788398648) (lf 8389615675) (lf 8389615675)) (lf 819744752848519196))))) (node (node (node (node (node (lf 548869) (lf 11274616867) (lf 548869) (lf 548869)) (node (lf 15101075617) (lf 113262583201856) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020456222141603906) (lf 14967046200) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980598971) (lf 1062952873400696888) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944059559947) (lf 7600815242275805528080) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167022219) (lf 9150666030031676768320) (lf 129205167022219) (lf 129205167022219)) (node (lf 16980353243) (lf 122609640308818) (lf 16980353243) (lf 16980353243)) (node (lf 17249018081) (lf 129750157590608) (lf 17249018081) (lf 17249018081))) (node (node (lf 46731190542357) (lf 113259898847256) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 122604673957896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8255283307) (lf 7453376393276635529224) (lf 8255283307) (lf 8255283307)) (lf 3227955)) (node (node (lf 33537050976269) (lf 9298086840443081441308) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 1004396186398179364) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852679251) (lf 118757188370452) (lf 7852679251) (lf 7852679251)) (lf 3162467))) (node (node (node (lf 1543577607) (lf 688195) (lf 1543577607) (lf 1543577607)) (node (lf 11275640994) (lf 15033172052) (lf 11275640994) (lf 11275640994)) (node (lf 1531274456545771540) (lf 122608834707526) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 114852565098911132447113276) (lf 129756868476984) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3154239499) (lf 136349106503696) (lf 3154239499) (lf 3154239499)) (node (lf 1071961176664227982) (lf 9150593980134220103758) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827023) (lf 7785480287) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 12282175639) (lf 9298023787849274884120) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949019) (lf 860278797688422412) (lf 67623924949019) (lf 67623924949019)) (node (lf 68727060930667) (lf 945830695518486536) (lf 68727060930667) (lf 68727060930667)) (lf 3506497)) (node (node (lf 8117414157133615939732) (lf 11274977320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1777801) (lf 1062972118612672548) (lf 1777801) (lf 1777801)) (node (lf 66528306045013) (lf 118757188567060) (lf 66528306045013) (lf 66528306045013)) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 1080966176089964602) (lf 13745036271621) (lf 13745036271621)) (node (lf 8486322021408760414342) (lf 138554572243056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101272217) (lf 1004418179181199434) (lf 15101272217) (lf 15101272217)) (node (lf 974943) (lf 1062952873400860732) (lf 974943) (lf 974943))) (node (node (lf 1140973577) (lf 963849490866536464) (lf 1140973577) (lf 1140973577)) (node (lf 63225878470707) (lf 8265123247394833252438) (lf 63225878470707) (lf 63225878470707)) (node (lf 942183) (lf 666607515399782408) (lf 942183) (lf 942183)) (lf 3490073)) (node (node (lf 10330428900450345582600) (lf 9150593950447406153752) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 118756651819020) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584210991) (lf 909804095509299212) (lf 7584210991) (lf 7584210991)) (lf 3457359)) (node (node (lf 1564833) (lf 8265123222106065813544) (lf 1564833) (lf 1564833)) (node (lf 1810635) (lf 990896932522786854) (lf 1810635) (lf 1810635)) (node (lf 16712130775) (lf 90165322645540) (lf 16712130775) (lf 16712130775)) (lf 3375485))) (node (node (node (lf 1138699) (lf 8043465042451602014224) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 8265069188806141919290) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956382669815962) (lf 122610311200848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 111058459689034) (lf 2105473) (lf 2105473))) (node (node (lf 3422724115) (lf 9150666003643397701648) (lf 3422724115) (lf 3422724115)) (node (lf 12684927125) (lf 1004379691844468744) (lf 12684927125) (lf 12684927125)) (node (lf 7047274567) (lf 738665112659066888) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 6107144219) (lf 10469670940) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 891794096455729172) (lf 1564859) (lf 1564859)) (node (lf 7584211049) (lf 76973599227916) (lf 7584211049) (lf 7584211049)) (lf 3424599)) (node (node (lf 6509830173) (lf 105565330604086) (lf 6509830173) (lf 6509830173)) (node (lf 999912930287337614) (lf 122606955855914) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710125199416) (lf 91266445082662) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 927831143100301328)))) (node (node (node (node (lf 1138823) (lf 11677319203) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 123158187999296) (lf 352291) (lf 352291)) (node (lf 120410953375891) (lf 891816086688284732) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250171) (lf 111056043720760) (lf 16846250171) (lf 16846250171))) (node (node (lf 1206980094371930122) (lf 8264898028930557345808) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1053944578863022218) (lf 1008919572671791182) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101304989) (lf 14967046248) (lf 15101304989) (lf 15101304989)) (node (lf 17248821441) (lf 1062970472834891868) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268876947) (lf 123155503644696) (lf 10268876947) (lf 10268876947)) (node (lf 31339772715033) (lf 990866690986729480) (lf 31339772715033) (lf 31339772715033)) (node (lf 8255266891) (lf 891787500795248648) (lf 8255266891) (lf 8255266891)) (lf 3424567)) (node (node (lf 85835946946058649289785356) (lf 1134992876326518812) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736546106338197510) (lf 891802892548751396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7718199347) (lf 81371645542420) (lf 7718199347) (lf 7718199347)) (lf 3342691))) (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 123159664394326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12618104422856248672278) (lf 990900776048754758) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104127525053) (lf 891816085681651772) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 9731956875) (lf 9150404794865009737744) (lf 9731956875) (lf 9731956875)) (node (lf 7583686697) (lf 1008923970718318676) (lf 7583686697) (lf 7583686697)) (node (lf 12987084341976450695200) (lf 5460866824533992112136) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326217)) (node (node (lf 12282159239) (lf 9150512885654113337368) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 1004400582834143244) (lf 103916399648939) (lf 103916399648939)) (node (lf 1639378441600868458) (lf 1062968268442927112) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3211591)) (node (node (lf 270363) (lf 131952670539816) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 1004400584578973734) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936101522781798484) (lf 81371645739028) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3228021))) (node (node (node (lf 9740061028098951421958) (lf 1080977171206242382) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 22542605918217) (lf 8265123225404600696878) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794139) (lf 111063493050442) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 118759873118268) (lf 2105583) (lf 2105583))) (node (node (lf 5435957257) (lf 1116971880478834704) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8855446079352376918102) (lf 12282388627) (lf 12282388627)) (node (lf 1990887) (lf 666607517010395144) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 119307817394325) (lf 92369446043676) (lf 119307817394325) (lf 119307817394325)) (node (lf 12685107357) (lf 122604942589964) (lf 12685107357) (lf 12685107357)) (node (lf 16175194343) (lf 990868890009927692) (lf 16175194343) (lf 16175194343)) (lf 3211601)) (node (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 15906463885) (lf 1062972118746890278) (lf 15906463885) (lf 15906463885)) (node (lf 16577781975) (lf 7453331372673524531236) (lf 16577781975) (lf 16577781975)) (lf 3506557))) (node (node (node (lf 5033385995) (lf 9297843639466133225488) (lf 5033385995) (lf 5033385995)) (node (lf 57728185999369) (lf 7896134310629814681664) (lf 57728185999369) (lf 57728185999369)) (node (lf 53332555816989) (lf 129755190755408) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 990907372917112912) (lf 8658067521) (lf 8658067521))) (node (node (lf 10403094675) (lf 7084252369413516525592) (lf 10403094675) (lf 10403094675)) (node (lf 11946721428) (lf 860278797419986952) (lf 11946721428) (lf 11946721428)) (node (lf 16577781959) (lf 891787497708126216) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 10537361547) (lf 131951865233436) (lf 10537361547) (lf 10537361547)) (node (lf 4362575929) (lf 122605479264276) (lf 4362575929) (lf 4362575929)) (node (lf 8657969261) (lf 990868891620835340) (lf 8657969261) (lf 8657969261)) (lf 3391835)) (node (node (lf 4362346513) (lf 119858981978166) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192783) (lf 1004411580500721714) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712122584) (lf 118758664765482) (lf 16712122584) (lf 16712122584)) (lf 1080943082922860560)))) (node (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 13825114190) (lf 1400995) (lf 1400995)) (node (lf 119861130453138) (lf 122608163815484) (lf 119861130453138) (lf 119861130453138)) (node (lf 68727732084797) (lf 14496170040) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 9731940491) (lf 102264245534736) (lf 9731940491) (lf 9731940491)) (node (lf 3154468879) (lf 8043744299713359953998) (lf 3154468879) (lf 3154468879)) (node (lf 1826911) (lf 14496464991) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 120954064535644) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 7600878297068635340824) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 1062954524547579912) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906726091) (lf 909801898499457032) (lf 15906726091) (lf 15906726091)) (lf 3391803)) (node (node (lf 85837127663780156267462668) (lf 9298140883638609985564) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13893165191) (lf 105014366961700) (lf 13893165191) (lf 13893165191)) (node (lf 16846315699) (lf 972880883537641492) (lf 16846315699) (lf 16846315699)) (lf 3309929))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 123159932829786) (lf 100616656707719) (lf 100616656707719)) (node (lf 9076798002144061472918) (lf 1062958376529264710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513899808129212) (lf 909830484191166524) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745222795) (lf 8855301925681393827856) (lf 11745222795) (lf 11745222795)) (node (lf 4362412049) (lf 1117012562409111636) (lf 4362412049) (lf 4362412049)) (node (lf 1153045214564942040) (lf 7305541231908302716936) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293453)) (node (node (lf 1253401) (lf 1116976278525345816) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 891817738975625228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175177963) (lf 6051198665889813790732) (lf 16175177963) (lf 16175177963)) (lf 3162443)) (node (node (lf 221199) (lf 8043618178033072422952) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 891817740720455718) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147479) (lf 1062930883168501780) (lf 8121147479) (lf 8121147479)) (lf 3375481))) (node (node (node (lf 9731907719) (lf 1135030262339436640) (lf 9731907719) (lf 9731907719)) (node (lf 31338833174537) (lf 8265006136212335362102) (lf 31338833174537) (lf 31338833174537)) (node (lf 67626072629275) (lf 111058459811914) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056431) (lf 1062952873401057340) (lf 2056431) (lf 2056431))) (node (node (lf 720655664502898824) (lf 8855401004873196158992) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619585683) (lf 9298167939321234718810) (lf 102816619585683) (lf 102816619585683)) (node (lf 133056612319394) (lf 6125057697579801018376) (lf 133056612319394) (lf 133056612319394)) (lf 3440927)) (node (node (lf 972865490711134356) (lf 7895963154052764991516) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139101174472861) (lf 122604942688268) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943791) (lf 972880883000770572) (lf 16040943791) (lf 16040943791)) (lf 3342673)) (node (node (lf 1826967) (lf 11677630510) (lf 1826967) (lf 1826967)) (node (lf 15906611341) (lf 891817740988891178) (lf 15906611341) (lf 15906611341)) (node (lf 2039929) (lf 90166933454884) (lf 2039929) (lf 2039929)) (lf 3408255))) (node (node (node (lf 11476770955) (lf 8043483056850111528976) (lf 11476770955) (lf 11476770955)) (node (lf 92919873962120) (lf 981890277923520576) (lf 92919873962120) (lf 92919873962120)) (node (lf 68725987057749) (lf 7785406544) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969249) (lf 14496366672) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013756563) (lf 9150287705672744402968) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 891817738707189768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66528037642343) (lf 118756383064072) (lf 66528037642343) (lf 66528037642343)) (lf 3309867)) (node (node (lf 14698111123) (lf 9297996768450533867548) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922748) (lf 1004423673115541524) (lf 140750441922748) (lf 140750441922748)) (node (lf 140753663541484) (lf 6936723450620822208532) (lf 140753663541484) (lf 140753663541484)) (lf 3318163)) (node (node (lf 10805813393) (lf 138550679928886) (lf 10805813393) (lf 10805813393)) (node (lf 1513271053890756686) (lf 1062972119552196658) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389615731) (lf 990889780731052082) (lf 8389615731) (lf 8389615731)) (lf 981874339165716504)))) (node (node (node (node (lf 2483134469) (lf 12885450816) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069458231330) (lf 136353267253326) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 64327672045651) (lf 909835982755938374) (lf 64327672045651) (lf 64327672045651)) (node (lf 68726792364093) (lf 7785283640) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1171471) (lf 117657408552976) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 9298122896727891165262) (lf 131403384971407) (lf 131403384971407)) (node (lf 778319) (lf 1062972122370768988) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 5838675991) (lf 7600923333064909127704) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 122604674252808) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846250155) (lf 74773770665992) (lf 16846250155) (lf 16846250155)) (lf 3350935)) (node (node (lf 88521223348365) (lf 100066832859176) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575865442438) (lf 1004423674189283364) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528306159701) (lf 846758101591228436) (lf 66528306159701) (lf 66528306159701)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 131956428636256) (lf 127005338427527) (lf 127005338427527)) (node (lf 16711885015) (lf 122608835002438) (lf 16711885015) (lf 16711885015)) (node (lf 1056887) (lf 945859281344397372) (lf 1056887) (lf 1056887))) (node (node (lf 13892968591) (lf 8043708236831480463376) (lf 13892968591) (lf 13892968591)) (node (lf 1369129474180055056) (lf 1135030259721961556) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1153045214564909216) (lf 8117197971152999383048) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326229)) (node (node (lf 10330320810210796666888) (lf 8265123213309972791320) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 1004413776973873164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1957999) (lf 666609718449569804) (lf 1957999) (lf 1957999)) (lf 3293515)) (node (node (lf 86441664369572614215221262) (lf 1008898681950863400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 105014501179430) (lf 13893197963) (lf 13893197963)) (node (lf 7986798647) (lf 747687703466000420) (lf 7986798647) (lf 7986798647)) (lf 3506553))) (node (node (node (lf 10268844169) (lf 7084234350616960499728) (lf 10268844169) (lf 10268844169)) (node (lf 2751766537) (lf 9150593966940080570422) (lf 2751766537) (lf 2751766537)) (node (lf 9224371956933029675210) (lf 14496292944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 990900777458040902) (lf 2023615) (lf 2023615))) (node (node (lf 87970662154376) (lf 9150566924451595370512) (lf 87970662154376) (lf 87970662154376)) (node (lf 8929061901273685835922) (lf 122610311200831) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852630117) (lf 738665111048454152) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 1269787) (lf 100066027552796) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 1004396185324437524) (lf 516155) (lf 516155)) (node (lf 8855513644349823500462) (lf 118756651696140) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424597)) (node (node (lf 1318945) (lf 131953073193006) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465414) (lf 1004418177033715754) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13872528070710259515496) (lf 1062968270321975332) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 3539327))) (node (node (node (lf 13624369291) (lf 9297861653864642740240) (lf 13624369291) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 9298140903429819285568) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12839492374438441861204) (lf 1004423677276291154) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050865) (lf 1062970465587003472) (lf 17249050865) (lf 17249050865))) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 909801897895477256) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 13282196222757368004648) (lf 846751502105542664) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244337)) (node (node (lf 8043618171440365453450) (lf 9298023790048298139676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 122605479559188) (lf 581699) (lf 581699)) (node (lf 17181843694) (lf 846758097833099284) (lf 17181843694) (lf 17181843694)) (lf 3473761)) (node (node (lf 12953329817) (lf 123157785346106) (lf 12953329817) (lf 12953329817)) (node (lf 1728595) (lf 14965932088) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 103359462211640) (lf 8255135803) (lf 8255135803)) (lf 837759151358033948))))) (node (node (node (node (node (lf 90119) (lf 11275624488) (lf 90119) (lf 90119)) (node (lf 8265006124671490523280) (lf 12885590080) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 102158438002440724053245970) (lf 14966128696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315739) (lf 118760543928376) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944059559941) (lf 756683907872915472) (lf 15944059559941) (lf 15944059559941)) (node (lf 837765199679471754) (lf 9298239982621621616704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832853149) (lf 120960775348316) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 990910679370924114) (lf 17249018049) (lf 17249018049))) (node (node (lf 46730922074117) (lf 10201235480) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558569) (lf 1004418174752014344) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315742795) (lf 891787498379329544) (lf 7315742795) (lf 7315742795)) (lf 3277107)) (node (node (lf 51129237020685) (lf 963856087936303132) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 105014366765092) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 990873288056438804) (lf 7852679219) (lf 7852679219)) (lf 3195235))) (node (node (node (lf 2617319431) (lf 14362632278) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 16107044948) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509879316) (lf 1004418178912763974) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792886373586534460) (lf 14496464952) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301723147) (lf 138548129792016) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 9298167932724164952142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843297) (lf 14966227048) (lf 1843297) (lf 1843297)) (lf 3227913)) (node (node (lf 14429659287) (lf 7896134288639582126104) (lf 14429659287) (lf 14429659287)) (node (lf 94902964506261946789871642) (lf 1004393985764278284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68727060930661) (lf 945830696323792904) (lf 68727060930661) (lf 68727060930661)) (lf 3522881)) (node (node (lf 8117414157133615939724) (lf 117659019165736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14497136776) (lf 105014367256612) (lf 14497136776) (lf 14497136776)) (node (lf 68727329300565) (lf 990873288056635412) (lf 68727329300565) (lf 68727329300565)) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 1135009371618508858) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 138555109113976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 136904298930329) (lf 118760812568650) (lf 136904298930329) (lf 136904298930329)) (node (lf 115457138689183988937637950) (lf 103361878294588) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140957193) (lf 981863889644453904) (lf 1140957193) (lf 1140957193)) (node (lf 11289920813158002606098) (lf 8855419057754612645974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942187) (lf 6936642379230459625480) (lf 942187) (lf 942187)) (lf 3244315)) (node (node (lf 84122774184073) (lf 9298167903037351002136) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311901) (lf 122610043158540) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927727) (lf 76971183112204) (lf 7449927727) (lf 7449927727)) (lf 3490127)) (node (node (lf 1826977) (lf 8855446054063609479208) (lf 1826977) (lf 1826977)) (node (lf 1941707) (lf 1004423674323501094) (lf 1941707) (lf 1941707)) (node (lf 16712130743) (lf 118758262112292) (lf 16712130743) (lf 16712130743)) (lf 3391869))) (node (node (node (lf 2885787659) (lf 8264825971336519286800) (lf 2885787659) (lf 2885787659)) (node (lf 3825541129) (lf 9298140900131284402234) (lf 3825541129) (lf 3825541129)) (node (lf 1810525) (lf 12818645072) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 990910678834053194) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570207763) (lf 9298275985030361579536) (lf 5570207763) (lf 5570207763)) (node (lf 103366039732372) (lf 1004384089891045384) (lf 103366039732372) (lf 103366039732372)) (node (lf 7047274535) (lf 738665113464373256) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 6107389979) (lf 117658213859356) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 1004411578487455764) (lf 1564855) (lf 1564855)) (node (lf 70926084186217) (lf 990910674673303564) (lf 70926084186217) (lf 70926084186217)) (lf 3490135)) (node (node (lf 2214797329) (lf 113261912113206) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998050958) (lf 1062954526829281322) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140754200477912) (lf 118758396723238) (lf 140754200477912) (lf 140754200477912)) (lf 1008895936393117712)))) (node (node (node (node (lf 1204359) (lf 11678277678) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 131954281152576) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 122608163618876) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846119099) (lf 118760812396600) (lf 16846119099) (lf 16846119099))) (node (node (lf 1206980094170578948) (lf 8855193839290336739344) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 1080977167783460942) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 139103322218653) (lf 129756868477023) (lf 139103322218653) (lf 139103322218653)) (node (lf 9482761497348356702400) (lf 120960775520348) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10537312403) (lf 131951596797976) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 1004423672310235144) (lf 66524279136297) (lf 66524279136297)) (node (lf 7181262891) (lf 909801896888844296) (lf 7181262891) (lf 7181262891)) (lf 3506487)) (node (node (lf 85837127537679366701088780) (lf 8043744272225569259548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504384708614) (lf 1004411579561197604) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880275) (lf 7305757411287486660628) (lf 16577880275) (lf 16577880275)) (lf 3178857))) (node (node (node (lf 4765048839) (lf 15033172035) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 131955757547606) (lf 100617059377319) (lf 100617059377319)) (node (lf 12618104422856248573974) (lf 1004423676470984774) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606910172) (lf 972886383780216892) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 9731956871) (lf 7600923328666862616592) (lf 9731956871) (lf 9731956871)) (node (lf 4362461201) (lf 1080981565829988436) (lf 4362461201) (lf 4362461201)) (node (lf 106390194929471084095471648) (lf 6051162634893771505672) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178765)) (node (node (lf 14429642887) (lf 963853888913047576) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 105012756152332) (lf 138001394393267) (lf 138001394393267)) (node (lf 1639378441399517284) (lf 990866691792273416) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3227975)) (node (node (lf 270359) (lf 136350717116456) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 105014500982822) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023543) (lf 972892978165727252) (lf 2023543) (lf 2023543)) (lf 3277173))) (node (node (node (lf 9740061028098951421956) (lf 123156241842260) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3825541159) (lf 9150666020136072118318) (lf 3825541159) (lf 3825541159)) (node (lf 51133398278219) (lf 122609103339594) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 1062968271932588092) (lf 2105567) (lf 2105567))) (node (node (lf 79724190736521) (lf 1134986279256752144) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 9150666042126304673878) (lf 16308953267) (lf 16308953267)) (node (lf 1990891) (lf 7748299118475156291592) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 119307280490633) (lf 6715371533333206204444) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091067) (lf 1062954524816015372) (lf 16980091067) (lf 16980091067)) (node (lf 16175194319) (lf 76972793724940) (lf 16175194319) (lf 16175194319)) (lf 3244369)) (node (node (lf 1826971) (lf 102266258800686) (lf 1826971) (lf 1826971)) (node (lf 1941725) (lf 105014501474342) (lf 1941725) (lf 1941725)) (node (lf 16577781943) (lf 846766895268331556) (lf 16577781943) (lf 16577781943)) (lf 3539325))) (node (node (node (lf 5033517067) (lf 85771570872336) (lf 5033517067) (lf 5033517067)) (node (lf 92919941079177) (lf 8265069192104676802624) (lf 92919941079177) (lf 92919941079177)) (node (lf 68725718605909) (lf 129749620613200) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034801) (lf 1062964968028782672) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013707411) (lf 7600761203478323494936) (lf 12013707411) (lf 12013707411)) (node (lf 12617810068) (lf 1004393985495842824) (lf 12617810068) (lf 12617810068)) (node (lf 16577781927) (lf 909801896486043656) (lf 16577781927) (lf 16577781927)) (lf 3162411)) (node (node (lf 12550643867) (lf 136349911810076) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 1004418175557320724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584194641) (lf 76973599424524) (lf 7584194641) (lf 7584194641)) (lf 3490139)) (node (node (lf 6509830161) (lf 123157516910646) (lf 6509830161) (lf 6509830161)) (node (lf 53331750412305) (lf 1004418177570586674) (lf 53331750412305) (lf 53331750412305)) (node (lf 140754200477912) (lf 846770195413827626) (lf 140754200477912) (lf 140754200477912)) (lf 10200834072)))) (node (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 117661569302606) (lf 1466531) (lf 1466531)) (node (lf 133055269986450) (lf 1062972120223285308) (lf 133055269986450) (lf 133055269986450)) (node (lf 68727329366109) (lf 120952453726264) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537246859) (lf 105562780467216) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943849737030778894) (lf 8265105228598277226574) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 794719) (lf 14967046260) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 1677910035) (lf 8043600154838469885976) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 1062924286098661384) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906726059) (lf 909801899304763400) (lf 15906726059) (lf 15906726059)) (lf 3506491)) (node (node (lf 85837127663781805736230924) (lf 8855446047466539712540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15503909063) (lf 122606553006116) (lf 15503909063) (lf 15503909063)) (node (lf 16309182643) (lf 8117414150532183326740) (lf 16309182643) (lf 16309182643)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 131956025983066) (lf 127005875314855) (lf 127005875314855)) (node (lf 9076798001593970114710) (lf 1062958370959122502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548160517701820) (lf 972888582803505212) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 13892706443) (lf 9150449830861283524624) (lf 13892706443) (lf 13892706443)) (node (lf 7583834153) (lf 1135026961187029076) (lf 7583834153) (lf 7583834153)) (node (lf 1013431976714764448) (lf 7453115184498247565320) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326221)) (node (node (lf 13745439023113) (lf 8043744270026546003992) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 891789698409218060) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980484331) (lf 666609714423037964) (lf 16980484331) (lf 16980484331)) (lf 3195211)) (node (node (lf 516123) (lf 8264979106917989695528) (lf 516123) (lf 516123)) (node (lf 99740291233317385788735498) (lf 1004411579695415334) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 81371645935636) (lf 8121147447) (lf 8121147447)) (lf 3408249))) (node (node (node (lf 92919001325703) (lf 83572547584016) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999399) (lf 8855301946572114755638) (lf 57728185999399) (lf 57728185999399)) (node (lf 104576584825608357357961290) (lf 122609103437898) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056415) (lf 1062952873937961020) (lf 2056415) (lf 2056415))) (node (node (lf 79724123619464) (lf 9150548910053085855760) (lf 79724123619464) (lf 79724123619464)) (node (lf 133603213631667) (lf 9150666047623862812768) (lf 133603213631667) (lf 133603213631667)) (node (lf 7315726437) (lf 738665109437841416) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 972861642219094152) (lf 8043537106642709839900) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091037) (lf 1004392886789505044) (lf 16980091037) (lf 16980091037)) (node (lf 16040911055) (lf 846753703544717324) (lf 16040911055) (lf 16040911055)) (lf 3162451)) (node (node (lf 1564815) (lf 117659421818926) (lf 1564815) (lf 1564815)) (node (lf 129757137682572) (lf 909832139498405930) (lf 129757137682572) (lf 129757137682572)) (node (lf 66528440393785) (lf 1062939679261327396) (lf 66528440393785) (lf 66528440393785)) (lf 3441023))) (node (node (node (lf 13624254603) (lf 8264843985735028801552) (lf 13624254603) (lf 13624254603)) (node (lf 11342758024) (lf 1008911876090396736) (lf 11342758024) (lf 11342758024)) (node (lf 53332555767837) (lf 14966227024) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657969217) (lf 129756868477008) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161240211) (lf 92369177608216) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 891787499385962504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66528037642341) (lf 990866690986672136) (lf 66528037642341) (lf 66528037642341)) (lf 3326251)) (node (node (lf 12550627467) (lf 864776895999770652) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 81370840555540) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 140753663541484) (lf 747678909788897300) (lf 140753663541484) (lf 140753663541484)) (lf 3375457)) (node (node (lf 12953329821) (lf 105565599039546) (lf 12953329821) (lf 12953329821)) (node (lf 1513262256791076880) (lf 122607492825138) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8389615723) (lf 1062947375842721842) (lf 8389615723) (lf 8389615723)) (lf 1008895936929988632)))) (node (node (node (node (lf 2483200005) (lf 13825761358) (lf 2483200005) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 138552290541646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132995624981) (lf 1004413780866187334) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658419804) (lf 990907372917112888) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1140973575) (lf 119856431841296) (lf 1140973575) (lf 1140973575)) (node (lf 855780147877691534) (lf 8265123242996786741326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843423) (lf 122610311397468) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 5838921751) (lf 8043645190834743672856) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 1004384090159480844) (lf 33539064487963) (lf 33539064487963)) (node (lf 15772246187) (lf 1062924286098538504) (lf 15772246187) (lf 15772246187)) (lf 3375425)) (node (node (lf 121506840682645) (lf 102265856147496) (lf 121506840682645) (lf 121506840682645)) (node (lf 1777863) (lf 105014367158308) (lf 1777863) (lf 1777863)) (node (lf 68727329415253) (lf 891794097865015316) (lf 68727329415253) (lf 68727329415253)) (lf 3260781))) (node (node (node (lf 7305658333200028598407) (lf 837769597188259894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 136354475212896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564384921) (lf 111063492853834) (lf 14564384921) (lf 14564384921)) (node (lf 1056863) (lf 118759872921660) (lf 1056863) (lf 1056863))) (node (node (lf 1187857) (lf 8265069165716397735952) (lf 1187857) (lf 1187857)) (node (lf 1369155863667130408) (lf 1117024657037197396) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 843877) (lf 630578721601978376) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 10330428900450345598996) (lf 9150566928849641881624) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 105012756348940) (lf 1548349) (lf 1548349)) (node (lf 7584211051) (lf 765688906225369100) (lf 7584211051) (lf 7584211051)) (lf 3342667)) (node (node (lf 1319067) (lf 1116985074618368040) (lf 1319067) (lf 1319067)) (node (lf 15772377291) (lf 1004418176765280294) (lf 15772377291) (lf 15772377291)) (node (lf 7986667575) (lf 972868789983297572) (lf 7986667575) (lf 7986667575)) (lf 3539321))) (node (node (node (lf 11342585993) (lf 7600743184681767469072) (lf 11342585993) (lf 11342585993)) (node (lf 7046766629) (lf 9150666024534118629430) (lf 7046766629) (lf 7046766629)) (node (lf 8191345281055680184474) (lf 14967046224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 118760812445770) (lf 1958111) (lf 1958111))) (node (node (lf 1204243) (lf 9298140877041540218896) (lf 1204243) (lf 1204243)) (node (lf 12685041829) (lf 14966128703) (lf 12685041829) (lf 12685041829)) (node (lf 7315693605) (lf 7748371176069194350600) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 1946378259) (lf 102265050841116) (lf 1946378259) (lf 1946378259)) (node (lf 516151) (lf 1004400583371014164) (lf 516151) (lf 516151)) (node (lf 1974385) (lf 990868890010124300) (lf 1974385) (lf 1974385)) (lf 3539285)) (node (node (lf 2214830105) (lf 136351119769646) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 118758665084970) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872528070710259515448) (lf 990882085760368676) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 9663963152))) (node (node (node (lf 13624500363) (lf 92368640737296) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 8855446067257749012544) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12839492374438441861148) (lf 115455701016658) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050849) (lf 120954064437328) (lf 17249050849) (lf 17249050849))) (node (node (lf 15944596496403) (lf 100065759117336) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974220161190) (lf 1004413776705437704) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 13282196226605860044840) (lf 846751503716155400) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3326257)) (node (node (lf 1286173) (lf 8043708243428550230044) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 860278799299035172) (lf 614467) (lf 614467)) (node (lf 17181843692) (lf 891794094777892884) (lf 17181843692) (lf 17181843692)) (lf 3490145)) (node (node (lf 15100813465) (lf 131953878499386) (lf 15100813465) (lf 15100813465)) (node (lf 50033618231379) (lf 122609640030264) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599027) (lf 118759872757816) (lf 16980599027) (lf 16980599027)) (lf 89620667334684))))))
set_option maxRecDepth 524288 in
private def p28545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed21d7c37f075d10261c084089f5f125c25644a9892e12a2255c49709553e3e0f88f8e9f5b09bc1124f7d86ca3df2760c4a11d8112f624f84bc86f708141bd4f5584263d52799c4a31e653db610a8f6c9e970d947a54f2383de3c8a798c50f1e613ca61008f289e37165c78d4fab89be3b6277fc37d1dfd3b161b48ec485430da415042a786d20a9a1f5c4a507d50a1e10a8286851708541454289842a0a2222ec4a108b90f9625283e487c712941f143e9894a0fa217fc36705fd0c0e1b38302860b0d9c182433d86ca0cf219bc365066d0cd61b28334848b084c122424184260902123c213048d0a3610a828c847f084c11f4437894610da21ac4a3086910ce251843285fb0d9c17e430186ce0c0216ec21705b90a3e10a828e86eb0d8c1ba437386c60dca25cc49f09711196250846488c31284230445f8942117a231c4a108c512de24f84b6896b127c25a44bb893e12ea79fc2151e7d0d560fb83549dab128c76a4edd86ce3b727d4c5510af93e9e06d803704853e9609f8fa38ef61b0e3dd86c2854708fc12284eb05451b4e36981bc8ecf1e043b3470d8f761c327d0c03703b53e7e0fd80da9f3b07dc1bc4f9b83fa0de27ccc6bb0f613e5e27785e89f2b14cc26a4f93807a13c41ce45ff842e18142ff82dc9f2302e405a80129f1f125c33c84ac9f1b19e423b81051eea3c4c7c44f8b86d202c47624f8983c60d047c3c16303213e1633884771eea3e0e0f28f818f060644367c7290d9d3dfe0b385fd07fe11627bec605066d12c624b84b09ef715342a584d49ef30d9c09282fc9eef1dec3dcc7bb0f713dd624b81e508ee12b27b9c64b0ca618ba7b7c5971edd3dc67b5896e872f128c2e6839708693dbe07c84169edb147c26a4f6b94220d045004f69893e11140ff867f09710ce61b283389ecf06fc0e481509ecb00d40314f638a12019c264827d0f1a1bde38e86f69ec3071c0ea81509ebf3d3c0f981c903493d7607884189eb7003c0314f598946127c2254f5785ba004c140817706753d5601a82449ea7128425184129ea313bc2758662858f083c1634f4f83e605427a6c0f1082d3d2e30283389e93139401484fd00963d1e3ca86ab8eea1aaa7a2c1fb02b13d0e26a85110c61356e6ac8d5b07b635921bbc36303fa0d4c1bb433b86ca0cea7a0c3650c0a0cea79fc51f00fe0a32152c3690549220e1b181f706e5220644088830562223a79ec2a11e7715642aa84d484ff0834033827e897b1a2425e437b8d1a0dea79cc0cb019a32c279bc6530c9217ba79ac6690c413cce09384329e630834037827e9e5f06fc0e481588d771dd435d46bd8e3a1af2693cf2f0846107c6934f2f9a4610846984ea389e23a8a796c68d09753cae346820506f13ca605880d886ab0d54793c68106f13c96336836e9e47125c33a83f3095d3c860338eee9d6f137475b4f1f9e1e19ec3314f1d894a128c1ce470184063c2a0adc68d02b503763e0870081af03740e180d682b7127c10284bc82af055c0e0815a9e3703e420d42f786be0bda16cc0131d4e0b641804f19894604ac009816b03b51be63e986f89e2f07140eb80d49e2b125c257818f1e271de4365c7c90d953c4609381589e1f18042ff84d49e1b0804785c0b101b5089610882248487084c1214ea384263a8a784c3630d0e0dea783c36306f53c1630184890c690f9e25280bd07cd3c0e392877f8f021dfa780cebb002506ae102837a835306a40df81aa9ddb1324776852e8443136c1104eff89d200bc1c74efd843e3bee0248ef98dba1a963e186a49def15442bd45f18c0a198a2f6c5f10c9617b277ac79d0dbd3bce3b087d30d7d3bc630b852e9ddf0054064808a9ddb1e643e087849dd7185c21185ac843b082410e4ee984be371a76cc2091db13b9e2b48ee58a0e14aa111c20904451e763d9879c9dc705fc0894ee189ca3b7e2b584fa8d3b1a743d785ac9dbb174409883009db7031c0454ed9803a088a0a5c56b0a55051e0a5814703b53b5e21080e702153b562e8813108653b4e0f281bd095a1b443e987769da3042c35cc6e10f4a1ae2767c11d0b6a050c2f18ecd8d8a1e043de4ecb8a9e15ea764c1c303820a9432c83029d8f145c26a4ec58aa20a92761c35f023616dc17c85e30e161f4c3da4ec18c0611822bfc075013514c624f84bc8a5b14c4260852c8af315e4326857e9d7f141c2974ebb81da03ac0ed46e79d761b9a350c4e50d423aca1f3c55b07cd3abe1b482a28c7312942ad83ea8c6f18dc3248638800b00140018eae9d7b04940a84735894a0f9a398c7750e611cae3e087348d271a4c3954ebb8f821e3a377c7c10ddd1a8639884fd0d421e5275cc72d0e6d3ade30c852e9d6b049c0ed4eb3800a0004758c4e507191e4627e86978d2e1e42383c69d0e0d1cb634b872c9d5f141c1d947038e721ecc3ac46e98dd21f0c3814ead8a5e3aae39a87c10f310a7e1b4829e8e7b1a8439e4ea98cde177a382c7c10dcd1bc6382812f8f661bc2095c12b025e004a753c12d0252004a752c1230242004a1bcc36306f13a8e01e82449d4312841dc83e69d3f1c4c3e987c480a7014c0094e2b8ae215bc7154e9d838207240d34e9b8386072c0d3421f8412087a74cc56f0ae2395269ac0370072076a656ce99195a005400c8d34995b3a64661801d19593a6600b801b003e32ba74bc1f106dd) (q (ReplayFast.packedGroup 6 0x11e44b450a386ba17ec2a18786a143096c1348ddaa13f04c421b509d83d6050a84dc5b50bbd426608d811d13d5425e08d90958ce240360f5900ca1273abc848c64d1e0d40e61a99038a11f05bc1a681a0877f05c41df8462a11b19242be4a9195220fbc466508b85a23d2a56bc09901ad230e4618ad711ca0fbc55448c391860fcc1f88aa4918723841f688c2a113156c05e83e8a10b42145214fd582da02dc7ea506b823e41aa843c0752101421651f83f31149420e02f80daa103145c1454239851601e403a80d8817302e411c82a4a0ff125c08e8f15096141b62ad906ca0fb0a7c0e88304a0f7147414647178e2e064283cc3df0efb1d143be507788ea07ac7ab5075826210d2839c127086941c615c89ae9eaf3ebc7ab86209fcb19ac7f2506f9f220a92836c0bd054941ae2df82f6a0d30f9c79f8fb487830f040bc8462a0cf0ee4324864d20cb118c0e58734a0c73c1c325864d20b91c5e3668716a0c30d74389869f065204541618300a0bf072c231505b845e0a8414f865920b53d8e2b18f62a0bb08bc152905b83a20c0a7dac0bd1f69416600586f4a0af010481e50539d36069c82980d4a0ab07e480c505380aa40fa018c031002541467ab8faea09f072c06d4fd98c063f62826c39507c940de0f28105206e3dd2825c12502a941260bd8338a08f1d943bd50458eda1de2821c6cd0e4941063b087770961046611c82d50025045e08c8117058e1a6e383869a8657058c195503f82d605b4009503d844e09da195c345065540ee08d8142a073080479350379f46051281ac6b70f4540ce2e48662a0631644331502f83ee1a2c1bc502d89fa40ae34b86dca053193415250278e4a1dfc25850258e7a1b52811c60d0675408634886db0445407e1a28546a03b11e433584ae9f371a047cd501b8caa0cea195c5fb0655406634484baa02f145c1444eb589463ad280ac6891e49404e345857c8e431ebc390501181323fb27f1c67f1fc51a363468ef0a01f12340fc87a89f9b02740da8fcca01b12c47d181429ec719d47b18f22a0171a5c3cd50098cfe122c7e05007853e0a942aa828ca00b010406d50038a7215e27ebc48b0cfe3f5a800c05b03f63fd47ffc1d102a13ff61b78fbd02853fee30784649ff3017c7864ff78b7e047c21745478bf6058c1ae84790cd6079424b87770ef21c4c36587af06560ca40c881930c4618843ed80670a12161c072852b0f321bbc06e86d904fa0b1c2de85470f0d3fd602d8ff383f6034a7f8c12506010b6e30482da9fdf02bc06d42db82e60b6c19e47cf8d9e1f3a7f6c05f01ad3fae09283029fd301747cf4fe7806a090a7f2cf63095d3f8e0fc848f09753f8624584ba9fbf05c42314fdd8396035222dc16508e617e422d4fdb8746036a7ecc3b908c53f5e10284ba9f9702640fa8fca9fab0ef40404fd381320362792c1f91e493f460bd860f08c53f3e08281909f9b0cac13d8eae9f9702cc06c4fc981623aba7e3cf1303253f160588fb69f7719e47dd4fc38c06118a7e0c20309753efe36586c09f7b1b143924fbb86261ca27dcc1650bf20ffc22c4fb78aa23aba7dac55b1d5d3ece2fc84589f6307440ac4f7f9f5e3d8e3118f578f5e1de21bdc36306f53cf62228f2d83fe14c2792c48d09751bde37b86d69e2b1a7c3bb403383ee3c1a018c0310066076a778c1fd1e0d3bae0de878a9da700340314ec9872210d2763c54f0af93b0e3358eb188f23eba74bc55105411c6638c87828fbb020c06b47db8c42137431147d9842e3d5a3ebc20d1ec50b661b382d88fab125c76942a384260a8a3e9c3691e791f260f28f14895b19c425647c7842a3b1a3e1c4dd1dd51f0626e8ef08f770c4476147b389323dfa3d4c49f1e591e061ad8f248eeb071476441ab8d1206aa3b7c37d1d61088610482208437082410d427d841a09f21dbc37f076d12be24b84ae87170df41c5438f86fa0e3a17cc35f05f108ae105822a845b082c11643b386fe0eca17dc35f05f50bd61af82f485e70d7c179429786c20a5a164c20f05911ca61ad8e9686df0d6c1b744078702101a1c6c37d071910161c0840488b7126422d43df893a0f7a22bc49908ad1b4639486d08e4f1ca439347198e521c62388c7290e2106f63c081bc8d9b1e0436647478f021d1a38ec7810edd1b163c086c48dff1c7437f46e58e3a1b9235bc71d0d6d1ab638e86ac8e131c74384400b8eea002a3a9c7750ea51ad63ba86b48f4f1ea43d347458f521d123aec7bb0eb91d963dd87648f5f1f243e3476d8f921db23adc7c90eb51c563e487148f0f1f4c3c3469f8fa61a7a3b5c7d30ed51d863e987608e831f4c3a047138fa61c4a385c7d30e151e963d287ae8ee71e943b941698f6605a23b8c7b30ee11d3e3d9874e8e731ecc39c46fd8f661bf2359c7b30d651d363e1874c8db31f0436c46918f821a423abc7c10ead191e3ec86468fa31f74323478d8faa191a3c5c7db0c8d1e263eb86468f0f1f4432344c98f1213223c2c78709911b663c284c88daf1e3426446d58f1613220dec6d703791b4636c81bc8d8f1b540de469f8da206f20b4c6c702d1002e34f800a8d371a6c00546998d32002a34ac69500151a46348800a864f0d74193432986ba0ca2195c35d0655116624c8458885b126c216442f893610ba1eec49d07b90f8624e83e087630dfc1d843b586fe) (ReplayFast.packedGroup 6 0x15ac8975131965240b459d512f94a2444445180c701962c02604c6610ca215dc0eb81c501a629445ac8c35162a30245a784e50052031c02486ad0f2e22ac2b88c6c91570d9c1b184ff116a0c2c4554ee19dc243ea896c4e5224b135c76f4ee194a244441248b590f421e6c35a86971dc2449426b856b225629445ac8af517aa031c816808b00d2306a770c4d71dc22cd2895c4e509f544963d086b50f321bbc033827d01160d8c2b582af141d2e0e5bf86610ca20da41b18b9f16422e8c26b90ff170614242bb856b13ba283c29582af22561e8287fcaed14a1402e26b84e50ad213ec805852a96ff29448928b7f17af2bb45c14b7f94a22d6433081d70ca2071488890ff01a62f8c5788bd51652031c1e383e917b215f45bf8bd6a24b00845288b59110244448928c3116222d2c1e380c700ce319c626910907b6143c893c6af0e560eca892c3c714a244441249125224d44ae35a9108a24f075c0e280d314a22d648938ae122532cfc0668ba8a24f1984328857d14a22d6488c80c700921a9c3599108a24b294488881d7038a034c5ac83c7224a2b840148b34a24b19843288a510afa44445ac91190052031c61091238ae2228a88cc1d70cc20fa457a8b0115f615c406583db118122065288b590cc2075c32881c5173e2e2c59083c707d22e545c883db0edf15f406c857101962302010ca5116b20d941b38369047e0904010800d09960a3c1128b9f17162e0c8908b2100ce22041e38b9517220f6c287876e91030d941b48a5106ce0904265823f001a0a3c1128b8300422e7c5ac8b8b21ce44845748b9f0cc2075c32881c52232034c2bb8880a2430f241e98b9517222e8c28383db00de1dbe3b7911f9d720eca440c36906c609ac440511d8612224a88dcb83205a2e4288cc0c71641445e28b828e8def143c37b8f30a22b0c4418b89e495db0d941b3836905122bb414351138d56293a888c26f21cd443e4cd82af134144360748690a21703bc16e4b87823a426c542cecd027d293e014804a91cb1984328865d06d20d8c8738577170e17a42b585db149e2a1402f82af11c94426033808aa20f2d641b3836909c61394123803515e940b61b283691d5b147c03f828e98b300641104bcf8a121b625e5c50f07652f161ed8c61089e31625b5cc61030e2daa5dec4db205a08825dcc49d015606f25dac859061621725d4c6610ca215f40eb83e916962cd459d8b7f87b615c44604b5986ce0da4592c4f1007a091a576c4cb001a091a528ca5116fe2d6400e8b2507a62f2c26f8ba9178a3ab45288b7f16b2007459283d317962ea41e48bb900322bb40018bbd07660f6c1d08bb496b32ef45e78bcb07a60f1c5928bb900d22d6437186b50196022a5e7ca5116fe442459283c917722f1426f82231dea3afa5e2d107178a185c5e75109975229445bf9107178a3eac36f879d0f822f3a883cbbd14a22dfc1e783c507a22f2c5dc8b2509be2ea400e8fab00d2441636d86e30dbe1cac35a879d0766022c1f8852aa20701a45d750f789ca0e2a879c5690a5543be037850f07692f26034808e97830d144fb4bb38e1e1b1409f4baf8dc61ad40474bab81f2165c16e4ba98a1243dc5d44b5994a22dfc10d825b175d298e87a808a94af2a141888a5694a343bc8798ba9175e0d9432883670cba0d8c5e48bc116b20b8c1728bcf0bd22eac5d985db1ee20c74528811114c60c244884bc181fa2f245d781d30ca2071432e8bcf0bd2176c5e08aed02a204ec48850f386ca0da487950efa20a0b945e78baf03a607141b3910722122f242ed89f322060c1c48890ef135d44265e78baf06c628442ed8bc8a20f194432e85e8a20b2c945d98baf038a07341b1910516b206840c2836d12c144165e78baf0ca219745e485e90bb60d941b18f7122060444488510386ce0d8c880ca11061227ca87fc36506d2405a87ec31d14053e660848f990b552f061d28bc0a1f7135c0a550f980ce023a87bc36506d2140c283828f00fe2ee213fc50904fd43d635986dea1e701d4143438f89ca00a41c750f1803e1ae608486b9043d43be0308150a1db088c2d590eb8f4a1b82874c5870b55439e1b3836921cb00d411f50e386ba17ec3c350e18e161c7a3e8c7270fa1437e10a8213054143763458ef0a0631a0c2bb45958b2a40c286dc5fb0c4543663448fc0a1af070c39a507983de028c83c84b0a1ab02640fa81a6a1a707f41b950d18032098427090cf80963be677c821ea19b05ec30784609eaf19ac7ab50cb8d0a17aa864c0ad015e004a863c1ff1fc319fc7f050c582c6430e2fd83288f5308143d444b983f212e2860c2030a6142fe2df811f05f142f61008f08a1270d144ff4f0d840202c47869092a17711e40c950b9823a42de2da842c8f4f0fb448245738ae61e9c32350b588f22702858d0b104d609746e450b199f2097c66b4f29896242a4388c7110f053c3610080b11e5201d4858829b042a3c3405c8f070c9642ce7538013059a0c02858c2a50c9a0de41a590069e1b3fe47948075042a02c410090b106f2192432682a51e1a00d47aa801309960a340b982d1067142c67fc8f2900ea02c41a59007051a132c7aa8f0c9e0301d410a8f00a15f11cc2388abca15b07940b2846d1f8f3f1c7d750978622425a855c9f121530c4408d90a78b6e0be2852d0a5147611b44b850a588d6))) (q (q (ReplayFast.packedGroup 6 0x2a5c56683f111a62f6602e80d4958f31ac56383d119352b1e56384a308d22abc25184a507da2a22563c49f094612842528ac5158e0fb454a4bd787da31aa5eacef9009d2f4e25184a10b0216145a180f108352f1625184a1174d2ea62f48f58974f03c420a4ba396723e4c59344b98cd6189a247c67f091e12e25cfc98d172b11ac4c44b918c1e05ec19d458b8b1617ec1644b8b842608441394b7f892e11d42d184ad1eee177a5b5c34f1e9517c633e85f096b309ac76f4b4f837e3f725a5c02f045909fe16486f104fd2cfe034850722092cee301845c844706147688222966b135c5248b2fa056087a34dc69b05912ca6034808a9643139c013822c962301a45884b1589ca00a41c64b118a0e0eca0e6c4e503992c0627284fc95f7174484f4af58ce60dbc4ba85de858f13842c3821f058e037436d4af18d3e1c7a533cbb90f1525d639387be8e13299c534846d12e91b5e16487090dad2ba61a38a0295c314242974a638bd2176c7b84a51804e093486748818bb616aa1f5c5090f810a3e77a852a84831e5c372821c839b00a414740218042090426d83eb039a0f241e88a5115c2087c36f86dd0f3a1a5c4408a49187e318475f861718e5220601083eb0482136c570821f0dba1a5c52881cd07a62202528c1cd07920f4c1f580210482136c5288b59186a308460d85690a0e14ac3d186e5043e092413290e715e907361f580210482136c5288b59039a2b8410f8a630dbe1e7487d85090a0e2f548168c1a95c3090412f802094c7090427281cd07d6008426d821f0dba1a5c76f4a4989ca22ae2b484fa839b07345288b59186a0fac010824109b6097c10f86dd0d2e2206636879b89ca140a0e6c24114a22d6433081d70ca207141b48363078e0fa406c857d039a2cd459f8b3b175215c41ed8a71055e29220e6c1d7038a03641e383cf07d6008412084db14a22d6410981cd0f3601048738035220e092410f86db0dc61b7439586b50d2e43fc04080131102019c88490f90196308461f8b6b0a1e03c41da8bc50765220633086510afa09045ec8bd3019615c4455479b8cc219442be81d7038a03641e383eb0042090426d8a5116b20d941b4911904ca031c10f86e30d6a4424045879b00ca445a3cdc3eb0042090426d8a5116b22ca45ea8af117b200a413280c91df91cfe0248f4709f5140e2b884fa87d7008400e824109b60fac28187330dca087413183d3165d140e528824100420064883801d00022d641e983c7166a2cfc1478b3a87d72944120802109b6140c873824907d60872281c021003200741208a5116b22b8457a8b1507922c040028afa87d7008400e82410dbe1e741f58b7f169d0fae36e86970db61a4c120802104be294400c910709b60f2476f8a510482008400c910700022d6461a8c6d18a20a3e1ed838c84830084528824121ce09241478ca109be0fac10e86df0f3a44cc295428f851e008400e8502851f294412090e70492008410d828f0a070f4c5a5428fa1fe2f8c0338021003a1b8c35a808b0196319a120c28f0a060fac147879b14a22d646188b110052008400c83c918ce31341ed90ff17c601bc1d9802114a20d9c1b4873f0e6e1b94396821f071a092427182408f37008426f850387a63282147cb1116961e6c650828f09822ba2147cb4b0f36328458888810a060a3c5f1850f078e3132147c02100320d941b4828f00ca09740638a63043d2ba65288b59186200a425f83c718ce31341ed8069223e0e32440c79b19422d2c0108b110032088c5288b5918621b6c39583c718ce31341ed806907651e6e5a58b110f36313403488810dc61ad47778c6691033eac010479b80422d2c26f8b11003240b45f1879b04ba087a3cdc0670dc61ad476d43eb8a12141c5f1902d18990086528802107d61e6c5cf8b4b22220054588479b8f362944440911115d21424283911a95d3294444091110f36439c5ac8b8b0492402c5ca488187d600844408ae9002a2c82440c02107d61e6c5288b591102005459a84e5165e09b489287930f3a2dfe87d85090a0e44c2440c3eb15c21e6c291866103ae19440e280d30aee44ba1f5c79b16fe22040eb81c501b60fac112400587b6001475c8eb296ff00840008a5116b22e7c5c5912117ad239639c879291032944888879b173e148c4728ba68f3700845bf879b00422dfc4408ba296ff29448888b7f172229448888b590cc219441e38f170afa2f9c588911915c12f9e5288b59002a44a25c8cb4f002a2c525bfc00314a22d641e483d318da31446508c3507b63acc39787390766143c5768be680432dfc010879b14a2444433081d70ca207141e9857518da036c6508b150ae22e0e06688a28f370f4c5d1402196fe008452881d7038a1e6c88880db07d51e6e5bf8021049229445ac8b9f17160f245ca8b910a0e402a1f5c6610ca2148c2bb8a5122220fac2b5879b1146141c1e48c3f019a2bea1f5c3eb079231323cdca512222198432885230aee09245ac84d70ad6228c295879b0d2e44b461080cd15e90fae3308a5116b2075c1d483eb0ca2148c2bb8c311622319c2b783db019a23025bfc02114a219840eb8651038a2dfc5c1911101a615dc6048b1119422d2c06388a3226715bc6334ee181161ac635886a500913026330865114a215dc0eb81c52222034c1248c091dc214242839131225f) (ReplayFast.packedGroup 6 0x12944628bc5128e23bc548839f074a035439e8c5b184e2c1c1ed80c9117222fc23488bc8e7b23144a388ef15222a6420e8c77010607640e3839f074a30f406a8b1d07b6032439e4a99918a251c22788ef0c9e196c25085e915692a465e2864f0cb6179c2508c9718f610742278ab491df23144a38bc51522325c0418c7b083a23ba54acc970bb63012548c5d5178a020c1c481d9093e128c0e384a1094a112c0a7839f01aa2a446428b1d18ee30f422788fa9523128425285db17fe2ff45fc841d089e0f6c54549478712315c4c389470bb62fea4c3c64f0cb617a24a3cc57178a311420e808303b2127c25181c7094a31242258abb1886053c06a8a909283128c25284e709ca2eec7c98c1e927f128c2528bc31f2630aa49ec4a3094a2f447c98c3c918b2f1463e8c4b010607640e384a518ca32241d2839f01aa231249dc4a3094a139c27288f9978e3e4c61748f38a2e14ea477c44f03b2127c0e384a1094a2a2c5588c5f07b60fbc61588ef118d231658788c5185d23ae26d8ed8918b03241ed873d11711f0601784e907190e263e083d119360e24653865f0cae193c24f84a518d60f4c651862f0aea185c55e8a9307da2b023e0c7c1074a32323e0cb4d0712329c32b81d90c9e071c58987c1189e31ac06a83c5078e032464d8ca30c5e185c46747c191d61f023e1c4a3094210547a9800f099a3c723e0c38916262d340ec81c7094a31ac06a80c911710e266538389094612843e08b79020e108421181011902323464d8f1b079e2fcc1e8839f074a328c10783c5169a31ac6198b13189e0df4014806907b61a6439c8b108f83329c0ec81c7178a320420e8c9b191a0f441cf83a5169a31ac06a8c331626032439e83db078a313a39ec4a30942129445d83ff11791cee0f586711f5e1b567bb85e28ae700ac34843898daa0f4432f88f90a46193c2ba8c6b07123204462873b07fe1f0462781d9093e071c2528573151a2ae41ed83f1186623bc46445738cbe23e4291864f0aea31ac1c48c81118a1cec1ff87c1189e15cc0ec81c70e7a0f6c1f683ef186623bc465473d83b2071c2528a8f07e62f6445c473b8daa0e246408ca711f2148c3e08c4f0ae6197c0ec864f093e071c25084a50e7610845bc8c8d029e0e7c6198c6b0aea0f6c54f8aa107a20fcc06a88bc8e7712942508a8b093e2ac432f864f18d615d449d46d58712320465388f90a461f0462786570c9e128464d862f083a113c30b8ab687132f145bc87c1189e128c25084151ea6003c2668f1d18660e244798ca711f2148c3e08c4f0cae193c2528b11169a0f4464d862f0846185c54943898942128c20a800f1ea6133478e8c33194e2f145bc8f1b17e603942c3820f11f213743e08c4f0a0e0dfc462873b0e7a1ce43d286d50f860e2464d83d1169a01a400d869892770fb455948fb81920f6c45e48f9994623e41e78c9a91f323e43e08ca7178a320420e8c4f089e12842528a8b11d723ac63548f9930e15ca3e0c8f919021f045e28b788f8323ec1e48b4d003624cc5f280670a120f1464d8187011e1adc3d187c1194d23e647c83c91699245e24f84a1131a2adc2368abc91f315cc47c8b79022223e45bc83c71946245c1e28c9b12762314250893d05ca305249ec61d031626341ff8994927723e45bc83c7078a245c32b864f12730b9431a4917974200741e38ca309be24cc5f280670a12245c35786b70d6a1bbc3d186e304fa14ac156821e92671284252891f80fe147c1e14917803a23e45bc9109122e2c4c0648c6a922f15cc0a78c8c91f323e447dc3c7194523e607e88f9194e10841e28ca70a46020c32b864f038e073c64d81a30c5e185c4c648f9830e0f1464d48f58c22124a479c3db18d51fde06483db10bd15ce3fb8ca30ae6197c32784a518d615d41e28c4f11d615bc49548eb87b623ac61948ef87420352475c39f1919234605380a90d211fde1e785728feb128c2508f1a8ae7326c32b864f0cb6128460385e911a218bc319835706a61fdc2b9893f08da23d22b9cc9b180e193c32d85e911a2195c317863306ae0d4c3fb834f194e2b7c0ea84a10ce2175c2b987f5123e0c2c18a8917126623e22b9c523092a129423688ef11d617f429c857311e51fde0ea849f0cb61fdc4a2892106160c5448c88fb126714dc498c30106060b3c497c23709a915ce2a183ed0ae5234664d849f125e23444a3846f126524be64d849f094224f44a08475126123462358912918b197c327849f09461284462892f193624e44688ac5130e2f14640844f189e0f1c2ba893a930f07540e38155074a3d82468cc9b09461284252846908ee2a544c78987013223441f78c6a930f128c64d8469094211dc4c781c7039e04440d14939893e128c250893708d224e249dcc6b093e128c49d8ac7145924ee25184a5127524be32f864f094612941e883cf18d615d4497893b97c62f9c54c8c0907de2352497c49f09461294493893907da24ea462c4a3125e2abc64d84a309422aac24f8aad08da261c0ec81c718d6231404c8bd8955f128c24f8aad094a2a2461a8bd7155d30d6251849f155a197c0ec864f038e31ac2ba88c507aa2f62618c5390aed231625184a515120fbc4624c218cbe193c2bb4c1b8d661a9a604c1d9038e2f625f3c1d90946071c25283ed07e62f6445d4be383b2127c25181c7094a)) (q (ReplayFast.packedGroup 6 0x17a413c85db137d106e2c280190836108410f86b90dc204d43d2893f0b5617547ac48c58946128447788890032100c20a8f53001e133478e88c4910f052c39e8257094612945e28733110e3e4c49e841d07a230ba443cbb7073e24fa20dc0e701ca106c3998597110d106e25184a101be039c20d873291df0e9449f48d5884216aa462cc2509b6097c59783ea910f128c2528886917b43ac10f488b8f3a14a2201c4e509ce100c49f488797da3e4c5d64733894612945df8f93184d100e27384e50f3e0e94444826d127a176c445814b029e1cf43998019110e0f4c201488b8c9e196c2f483a5093e128c07e8f610895222625184a515f23e4c577488789ca12fc10f86dd0d2e14042b4839f18491e862f4844a8f3f128c2528bf91f262ec23c2c26518b11cf625184a517451cce25184a511791c2603a828a8a5f1ab4399450f951611d4551450384be0e2212bc14b163e095c1e98b7a87d7136c12f850284af052c58f825707922da212bc14f16ae08241c484db02962c7c5b683eb118a2df412b837f09921e742b485290c2e0f445ba43eb8a0e14245b4893316b9095e25184a10b0a161c5b78f1b16bd053e0a783d1029e052c58f8b3107120fac593825709ce082c1e78b5109ae2f145a1838116aa176c5e984fd078a1e3c59e85070db10fae25284a31f262ce459883cf16a20e2432f864f0cb609a42bb856b07d609bc2f48b550bb6272a1f5c56b09ca135c5e28b4307022b945ac878f0a1e0fac5958933167a141c41886d88a1f2f145a1858516a90fae10684d7179d053e32b864f029e0fac49c83eb029e143c2978cab193e187447a452f8a5e185c30d8a908a5f327430c82e51825143e0a7865f0c9e15dc1c4865b0bd229142b58cab1816176c52343eb96ea053c5bd8b7d0c2e195c327862f16f60e2432f864f0aee15ac522414f8296053c58f83cd044a2da412483eb0a1e2df41c486570c9e071c0e7865b05be06945b1833b16c20de4531450f87122df426c8b5d0a1e08341bf88c516be161c3c2869716c2176c27e449381d2163436b43eb8926145c03a828d0cbe193c1a783ea892701d484085170cae193c3198fa90a75053e32f86570c9e0b940a785170c660fae2be853a829f0fac17281cf0cae0cec1c4864f0cb60b8c2f4863307a62cac5998b55165a053c59843eb87a62d220a7c61b063a176c535414b829e0f1c0a5427f87de287a0a5c14f078a052c5b9814f12662d742498b7516fa0fac3d083a50d6a2db47908ae68297124c0a5814f04fe2e6c1c48933170a142426b8b9721e61e8435a8f21111509fe0a78493178a24cc04183890cbe195c327849f038e073c25083c50c5e15d417282e30676069c13f873d041a14242978c1118fa2fbc30c831d0e1114be26b83810b0a14bc75b86190f3e3bb43d2893b083a16b2297cc0f0a5e304a13fcbeb190a30645fb858d01d209fa39ecbdd17c22f6c297c617083a15a45604493829e2dec0a58ba51266020c1e28c9d17d2195c327849f038e073c2508cab0c5e0b94171833b182e069c5fa831d0c361c22201c4a3094a139c27288ee8297053c1e3814f1266197c3278577071223ac36f879d0dc61ad400e84db078a052c5f484932211052e24f84a10ad6052c2968a3d146e14242358be0829f0e2439e814f003a0f3c47586e30d6a100c62980690116124e0658c7088070e2426d801d11d61b7434b825f0ad6100c4a084fa8807141c034852e829f1cf4201814f079e00541c4865f0c9e15dc4438493074a2c62249cbc5002a0e2432f864f0aee221c249888891170e945754493802a020c0ec81c7074a03642498b0491130e945834887802a2f146488887188a2c1c1d08c27000a316a443c08303b2071c06c8c5f092715a406584a3094223520a7c4030926251c6488c5300d22f146418389029e0e9404181d90946071c2508b1901a609ac063888911160ffc443414f8492053c58c80c711f63b820a7c64f0cb6053c5d44a9185ca305a4a3c3cf0e7923d61728c188f470ffc51b44938cbe193c291857707121cf42018bc5092631142b5808303b2128c0e384a11886036406588d489270e2426b850709261adc3d1814a892701a43278523178a195c24f84a1011e05fc249863105ca23d23cccee707b61e643958b1091eb0e2426b865f0c9e2e5c2ba8ee71522251c3cc872b16220f6c1d08b8e8a5f127c25086e30dbe1ad43ce808f0a5e05fc47a427f863a09fa54cc4e7004e096411648d59196236c1ff88d4952301a426b8ee7206a3bba4a3c4d7093e128c57f8b07160a01a428385691dce1e643d0872b0d6a2c441da8b2907de2ae41ff8acc91f7128c2528029004e23be61c8f93179922fe28b828c917b139c272876f97023e4c5c7440396d2100c5b683db16da020c1c4865f03b2193c0e384a50edd100e5b4873d07122d9c45e8403079e2dea201c4a509463e4c5ad83a115ce009c12c80150f862dbc105806906fe231426b850708061e3c4558b6c88071a4420186d8917b22fc5b9473d8e7a2dd445e8b68918b128c25284e709ca2d6c7c98b66917b0e245b988bd16de113c45fcb6d010607640e384a1094a0e7c1d28b6715ce035447d48bd80d20dfc25184a11e362d7c7a98415041e133406f800f074a3c745738b6716da00541ed80290d2a1cb458a473d8106076424f81c70942) (ReplayFast.packedGroup 6 0x41fe48688e919420cfc1a08f41120141e60fa81bf03ba41e462189ef21521c2c38f836f067e0d047a089fca0f33284258833f0ef63d0438690a912ba0d044f15077941a240c0f58903141a27945028a110cea0fb47944f1b97ce228c5d8cbb1141d30ce78d8c33141e0aa44ee5075920623f4158890ea0e313945de4c07980e44aa099cebb0265419e2db83110bc5414e02f82789fbb12c43bd87770e1a1d041f08fdd143934b6695856b1a592f5600c8bd4a0833b340a1502d87da425a813c6130f0d4096506901d8562276a77dc0190f0a00a477d50018d5601227fec67102863b342ef4fe982620c0a7eed0a913cd3f662d185e49f73281415d88989697168c5f244e989d22d2a7d0c2c306de3dde19f83389ea7279415d88929e3b078c1a387809e3730cc4d64f1787da26aa781c01d035e442277ec1f501b106be87a821e835b00640138efc832f40245224195832a06b40cb4145828a3a6472141458ad615c47224141828a06bc0a04eff8366064277cc70d15693bbe23c8b1f1e26065a653c87f07e2268a048c09112992f3e65389ad11460aac4ee4b7f979e26b45bf88a2911f19cc7774885911e2214446c3ed11193bd67158e1b0ad63862777c1e91ff93bb601789be9dcf12143174ddd82f60cf266ac03d048531ce66a825319c91b9e6ed856b1bb913ee13584e715321b9c27d4a7f8ce607a46394a7194e20fbc53f46998b6e2d8a0b4c1690d313b8635180489dbf05947c24da99b5636a260bc6550c9a305a6dace750ad639da6d5c5710ade36d26d4cdab0ad636a276cc56b1b71319e1a5835313fe319c5224dbf9bb6094c6df4ed18c9a430275fc67103d612c275cc8a1057226aa75bc9a50572226a653cca7055a0ae44484cbb91fa0ab447b47318dda1cc477f4ca790fe0acc4cd4ca381623fa2650c1f11811326e42b82b311f932364e682b31125320e5f3805b1903240c15888fc98db31b45084c73a15243841b74c71861623fa636c2b113bd31ae32686590bd1319e2a38eb098c307a46044c5990ae0ae447b4c5386220c644ce4c5191ee0adc4814c4f862e0c644d04c4d93ca0adc4ce4c4383ea080c4b54c3f9f4a12c261cc9030576215a61ad071114930ce61982b1056e266a619c9a1055a274260cc227045e42aa60bc48b0c5d30564ce89af062223da608c89b0576281a607c1d101a5302e7c78f030e51302633c90270e51301e7a3804897ff08047834bfb94220adc4d74bf794222fd615d88a497e70cfc1a58353133e436c4d84bef914a2fb615989de97d7278415988a697d3004404d4be797ce0acc158889697cf274415d889097cb284c5f1c2bb114d2f7615c84f911491b5636a84b097b704c4117830297b308bc7f54bd7892225b2048c2b910dd02362db85e280070244001808c97a70d045014bd187de286a5e7cbcf112e0adc43f4bcf85720aec4d04bcd9eee12c25e3c16f06712efe4d882b9114d2eee72186191d052ee6058829e976f229c1a1889497630abc4ee4bad934226c41a1899e975302c45d2c1f501b52e8e4ad82b112c12e8608e900c973f03741644b8589ce13ea047c10b0012023a5c0c1f501a52dfe15a8a0e96fb1e1c5bdc7b50bbd2da652289ff16d20d0c7ce8a0e96f3195419b833905362dd603d828a96df21bc44a8345114d2db632a864d0c612da64b690931489124e1c084928def0dfc37b4b678caa4232577c1eb20fd046610b81188b931724577488189b22202455c4d71155088e00e822296c7199c5bf4b5989ae2d625b0c3ef20f12d7e0f290ba96bb19ac83b4b5b960e1f82462c46d11892d4600e821e8be3007c10f436586ca17c2524c4d714912d3626b8ee696870d845dc4b3d88da42ba59cc1fd02a12cce2388fb8895b125c2564b2d8ce21eea595c68b1e0d2a2e0968a8a964f0d1486243bf890e0efa58fc1e520392c762428fd883570d8c0d547298cf21ca258cc0fd029d0dde3408376962706fc0e580d8960f0aac4034b0590360aa44034affa162096c1348ce495f3019c284827c95df134c0958013073210d2573c4691f1d2b7e0fa9052958f0ef405b83e49583174483a4ab58b6e0bda559c07500e23aba557c4af0efa0f82554c57915470f4c06b4aa183f212da548c6590caa16647bd4a8f839207040d14a8b846a0c0a535c2672161272e4e58a63819a032c65d49cb9a32031c6ae49bf89ce08b24a3c1231f411dc60f4813e8eb31dc43ac45538aa613524a2c4810772419c25d81bf0386118c32a87349283028c1f8854307c124fe03a828c927b193432a862e927719ec2f349398d0e3bc247ac20301b123be0f9900100b6024c7528150919728942d18a3e918b0594443488983ca0642443c1e50325212e15d88a08f3f0c2c18489448f3319c484d476f8ce207ac82090b88e672e7c4c546b98ec21ed22cec671215915d65478ab907de232a20dc41b0d720e9439983cf07a20f142ba8b9b09b631245a38c5f0f3232422bac65f0d72193c1d28733079e15d41e283d108360df4201865b094a179c3b784d918922d1c62f8c9107b615a42838b111552167442590248edf3eb45e847339912108c64b46b981fa106c1c18733074d106e20d86b911de053c49f80fd0e67193c24f84a30cb63d843d046b9894612943b7441b91de2224327865b0432136c13288c50e6624f420d88870f3e)))) (q (q (q (ReplayFast.packedGroup 6 0x7740e081f7096210dc3bb83fd08161dac76f890711d2242c23b816508b217e41a989129dbf424c4f4895d13da041476f481f8cb22f6c215864d1de209242aa85590ab60a44774881f0cea3c1479483ed1d6a07ac39891330eee1d044a08ff9194d3ca63f884d49e0b20e426a481f903e1352774c82d09a93ad679d881521261fc2651c82309a9314616783008bcb0c2c046403b8aa217945bf8ca30075313e2df811f0caa19643b2870d1e512f5e1678ff08b93198432c843f1e663ad420780730b9100ee2a885e516fe00ec10180b10c9a12ec1e880d88d5307ac89981430ef51a76899877b0f721ddc24b85b51fb2426c2f187870d52136430a869c95cf07ac0828fa51ee917ae80290f8807731ac01d41678c9a19642f5403b82ce15442f28b7f1bce19543268c51121e289c5218a3d141e19cc62781eb007627c42db814316c61c8c3bd8a451f762b9c7c78f75067e28dc233896d1e0a12241e68ade807717942a8890f1486313c5bf8de71e76283c51e8a270ab202c42ad86550cb22f5c7748fdb1eee0b3c7c9839d00760c127bbc5510aaa198432f86590262076c0ae8ed507fa165c2058305146e2b9c234877718161dac19f845916f217f44ff4ee9837e07d44b68f8d08ee27fc60582d71eed2f5e2a8890f147a17945218c4f16fe379c79d8a0f144e02c45eb844b074e010487c4c599dd2388a5ebc5510aaa1954326865902622bec2cb840b060a28dc2348c0b067e2de45b489ff0c663e345eb4c518aa2059c2f28b7f1bce156c62882b717f628345028a070cde313c79d81eb07da42343bd87b9028645a46268a09059e3b720b3cc6b0aa226b44d5855b13460fb44d288f70bca26840f4908d0eee1dac3a0877b0f721c3433b8c590aaa14f432c8bfb189e318419f916702ce45a44d38ac11daa04c41c183fd0b2e102c1f08305135206d45bc846908b217f44cf5169823a1dbc84d8421187d059e2f289ab0aa226b44d08677134a23dc2ad89a307da07a4846877b0e1a2fec8b38c61067e1ddc3b58c590aaa112c1cf8166a2cf23dc4d08c61067e313c0f4899d023630fc55a911181fa3b3e16182ea82cf19640988afb07fa165c205830513522de4234899f0bfa059c22c4de7842a084c5dc4dbf9bce36fa50bc1eb0cea15c41f68a1d1d9e285a7ecc1eb22661dec3b286c30b6a04742179095027e0e1c00b80488bcb3c342f24de784be379a794c42d20d60ff416185989bcf092c6f344a9a11a12a47ba81eb08ea23a41aa89128bcb17945dfc64d1de118f6221815a8bcb0dec5df45e18bca18f42f04eb98872056a75bc34b133d329e3f084d498b3201c79d4bf38b6a178a5eec34b06e92efe8b385511d723adc326865917ba17bc2a88c5903d6156c653864d186a19c4899877b0ef21ee43d78f2917e60c645df8a2f148a168c84d4bf3986a19c44d689a7136216d423a85a30bba15ac5f983749e5307ac2ad8551194e30d4899877b0f7219c42aa8559052214f4794831902862efc4f888a31436291456080a308ea0e0c5574bdd98d6154462c8eb91d6e07ac2ad8ca70aaa1564148864d089630d433891330ef61ee47948319177e228c5228047228240dc19f8f9d12d92efe5df8bdd1fb13ca60f58ca722661ddc3a086710856201c4d689a310fe250426a83830e623ca44ce8afb0b2e3b72653d117194e0ae48884c5998b2243a8b3c64d22cb0d4c1ba4eb99d7228f261acc3514852bfe1a9863294d729ac57f4eb79d6e289a25ec1ff0979458e15489d4a29b45344d55161914a0abc4ef5139a27222828afc4490bdd45761a185fb22b7168c310515980c209e28abc48508c512f622284bca24b44944a65121a24226c2443c8870955455603c828aa2a727844d882a91425454623281c9086d44be0f5811b225d1f3e3e78190a0a3414486d4c61862e31828a7c9af14220aa44ef514d93b60aa45064ce984be092c674514b8cd640328a4c33913f937961a3896a9b7b36f46f251478552276a8a2c8f7055223f26f2cdd5049637927d3cfe71f4d36f612f82531b79450e4d5914113490946135825104ba37028a0c1eb16c6168c3208b5ca27f04140ca448989123f7a4e9ca05055e274a89ec9e1055e284a89dc8fd055e240a89cca0d055e276a3dbc7b70bbd44de54285dea26b44cc5238b1f12dd44ce33884b09f0328a4500847702c63e0425551319e2612aa897cfa50955443e887912f112e0aa4448512f90fe443e88782b505562742896c2cb1db940be1a8902ea253097c6b944b9a0a212e2892c86f0556256a890c8a70556278288fc11f0859050e08d86c30f72050c135808ca23728fc18889ee9f073e0c257511987e6444288bcbd1114544461f68898a2133c4c7d748879e26221a883c34b05ba0bb2882cd610bb635923bec77d128143fe45082b313b51cc639884e8a1f7046c3379097213a15c436287bd011943e651e8a270cf240dc4b68fd383ea3f4a87ac66b08ea3eba879c3ff085943ae18b830914bd438623c83471815179e22185e6a19f08bc13950c585962daa352c11b15691a5607f80490d4a1a5285dc46308ba05d420b50af8ce2424a855cfbd0ee1427e2da842e8f6f1ebc3db509383d63ca2846c675096141fe08d813e895319d42545079867a27da7b5c48308c53d060df81fb03ea41fc83c8a3f12de328419f8f411ed5) (ReplayFast.packedGroup 6 0x8c5128a3f0cb215642aa803b1dd212a4506884b08aa27bc2db811b062e07a402f80b10cee0d6c2ad8a19093a195429e80db01ae06fc62181050ee21afc361870b0f0e1c8c17b8a1706de0c8419f91488d2b1ba4164445580be08bc0988bb9060a0b5c49f80d6804731ac01144418c9a19648af42f3845e09da093c12700b611047a24023804612a417984550d2a02c401d855b07da017c7cf89048d2b15642aa803b08aa1a5434e877d03e242343bd80b10076017c4658f9f1221285e16182d305f624fc1138bb891970c2c6278f9f12111df622a80b10076017c3be8f9f11fd207e16782fe8efb08bc3a4c05f04ed1a7601d84550162191c481469581623ca4323c1fb00b6036a22ac03b0aaa15642ad865917ee3ee461c80a717b23d4c2db83ed08aa0aec0f8830b113a4234627877a88ab0d7c1f68675092e195429e8897141207bc0518b61023e42341d4877b0eee1d943c3869f085a057422a83fd0c2b119450542f3804612a401d85550ab2156c17980b11bce135430a83ed0b92241230ac4a900460bcc01d86590ab215546f384d5016219d42e48903122207c4846877b0eee1ee430a830b17b623fa30ac35b016215642aa8de709aa1724488805f092e1954326853d19420cfc32388ff0b6e1e1c2ef86150efa244a323c65917b517260fd85c91fe90bce33a803b0aaa15642ad853d0cb22fdc7dc8c39014e0fb421f8bd920e63ccc7a98c110706102c2db82f3061607c42ad8fb907da19543268ca116c60cfc5f285838c620f761e7863285e7225c50581ef014611a4557402398d6008a105d03d217d029e65382bb10361352011c1eb0cea12a42ad87490152029c84c80230ae20fb450b8a051f7228744f380410162023406d87bd0f7e07d43bf86c50e4e258c7c7813f03121ca2011c0a70e92426425480a903d619d424b803b049215542ac855b0a7a423461f877b0eee1c341058a11146227cc782835b057632842df906b0b02008c3c380e506422e7c351420b814e07ac846877b0f721d2484c8675095202a4806803b049215542ac855b052214f410580bf1bce008c2c186a306b6328438282f321262a6404642f383d6279c4f5869d09a9082e0f5908d0ef61ee438687650eee19d40548c3f092e3d4c105835f212616dc0468ab50ede426c8b4842f0f0e13dc77680e50b0a1bac3d287070b1616b2053c53d0522156c01d824909521d24215820b015204d402f80a70ae20fb450e903d0c8d02a688a9100814f07ac846877b0e1a14f4148855b0076092425487490856082c02f80b10cea15542ac80a7142227cc7828ca102360cfc61f80fd05e62ee405482d305d50bce19f82271d9e0bca053c1eb211a1dec3dc870d0eee14f4148855b0076092425487490856082c02f8de7016202fc33a85550ab2160c34a89e709aa0f740538bb88d2b40f4849420b97ee3d4c188820a81533dc449f8b80814f07ac604833f06b61dac3a080bf092e19544098817103e30fc84a801711960b4c19c815d02de1a7c4ae80a9014e1a52465c9e3127e0d0406981f512b9207e32a864d0a7a19640dc811503660f841c1843713d20ff420589ed08d211642fc89f50efb18c431983d501ad160e09a8675057a279483b86fb21f602343828b2087bb07ac604833f0536089c05881350aaa3ad485483dd13c60d0c4fa8f4101b50f761698b78841707ac33a849717ee3ee47a985b7205a0fb41af811b211a424c61f877b0eee082c3988027002e1ee43a0878712820f74024808d0bbe160c28687e30d4613dc27a86d88e9300ec117865920b60bfc10a82cf1e751a762c091690d391d1610b859709a912a663584a90ab600ec3ba864d1de21d244868a1913de28fc84c87450cde16dc1af849d0c9a3bc4486853d0146079c1ba835106a60d2c4b58a4113fa17ec0b18eea8e9312a42ad803b0e921dd43268ef10a7a125c33a877d1462244450e89f3023a07ac1af85bf09621dec3bb87650f0e10b41fe881f17fe229240fc4970caa14f40518b610d3e0ea422a815d08ca28e23becf0d0ef9008e0f59099201a30fc00b8049004600a40138fdc8efb19d4254855b00761d243ba864d1de21df424b86550a7a241447f885712120d7c08f85b703de028c2588b610ef61ddc1d487650f0e1a7c216845502ba0ff4232890a8efb19d4254855b00761d243ba864d06ea3c1c0df8edf03d612c43bf84970caa14f44f389eb11261dbc2da8b6107fa0ea423289ed08a21e2c1ae834b13c51dd6831822f0ee912a6254864d0cb217be21e85ee895312a401d855b0e9219347788911147e07ac51483751e0e0cfc0fb834b12de04147c044a98ab600ec3a485d509511d263a48a1907e21d123a4c3ed07e63fe444c46478cde0fb448287bb13cd12a601d865917b61934778855b103e12a44868a1913de446c32387459ff22282323c5b702360d7c24e866f0caa14f405181e712821d0c3a487450e1a1b443238ab502ba0c9416189fd06960ce2254c81f007619645ed855b1ff21934778866f1196241448388570efa12a2465c66f03d612c43bb874111963b7e8499057212d232e449894113cd207e337803b0cb22f6c215864d1de209241488731103e24344f7911b0b6e42a438587b50bbe232c8b28a40903f10ac148803b04921cc440f83830cde196401d8bdb0c9a3bc41ba8f07067e)) (q (ReplayFast.packedGroup 6 0xea3ddca13056227823a1c0230aa63b7416582c30cb23fa42548455204a008c3df8ba303be04143dd87430bd51eee23d87ba8f7f27dc15889ce8f772c9c1a281630e2d1d0e01d900906b11ba639286cd1f11154e01d864d17fd115601d80230c9a11545ff85530046191e2e48ba28bc319d42d184750efa1784320856b0c3d17ae32686610cbe19547a88213004617ac1588f43142517ae32686610cbe19547a882131e8627822e4d01100751556158895a8aa7008c326803b17fe12a40f586750cc2195432f865908ee04147ba87770ef21c4c3658fe91dba084c7a882c30596154c15889f709aa2c9c2888a1302c6064419f86308aa7273c7c689d0895327541588a0688ab157c5ff8c328877155c2a942c18566273a0b4c2b310dd00ee635803a824f058c368403b80462f9c1bd80230c9a2f9c7788c9b21fe07ac01d8bef024e112c0b48023007619345f38ef119362fbc32c8f0706ea07040fb833f06020d4c1a582e117d6168c5ae8db30bf604144af412780462fbc01d864d17ce43fc0f5812702d3323418885b716c645945f5412780462fbc01d864d17ce1964098830106ea0cfc1a982cb17d6168c5ae85fb139e01b6159889480772754159889a804700ec011806d02d20e142a887bb0aa242f45078a3d0cf2289c0938a2f016220cc79d8659023a0b5c4f8830915ce25b40fa85ea824f154485e8a0f144e02c432c812717b6243c4f8811b06120b0421d8ed0858342f45078127121e28f433c8ae712da07d484141698aa2008c01d8249052201b405f82c10df60374058816908aa191c48744558aa2290c5138a2f095204742ad8551143612744198f3b0caa193429e81eb0ce215544f8831108aa313c5738a450ef625b47d7835708ce18ca2aac55110661efc79d416980da02c42a8802310663cec01d81690b92243a0b4c5510046289c01d806d10663cec2aa865902d212a61c28a3c88ab046c2db835f0efa1ef43da86c50e161e1c09f8ab50202162a0b4ca430ce202c402f845513e2046c1888ae7174a25b2036c5510046228c51384a900da19640b490ca80db05a42a880230c9a01b4796890e891f0b4c19c406d8aa2008c52181690ab6286c051849d10663cec01d864d0cb2079c08386e9145e047403682d7148a27c4247835f12da313c3638165096a120451b46e98aa2008c08381e702d2156c50d80a310663cec01d82490522193429e865908561ba44f8811b0e8603340ad8531096a283c0fc848b111e1d1e4b6834714891d0e08d85b70e8e1df4522848f12da041409f86bf0e161d043a1477d8cce168c2ef47478f7a1ed43a3870b0e870f8439882f882d315440118445121e110c2a88023148620cc79d803b0caa193432c81e7087228bc083806d148a0b5c4f8837b141e19cc627877c80db04740f38551004620cc79d803b0cce168c036909b019a4102083c31706f6283a036c5a30cce16d408e81e70ab6154450d80a3093a20d4418853d0f7e27c41af8311189e2e1c3a186c70f12038c082810707c20f7c03685f90bf60e1c0b447bf8cb20b5a3ddc441121d12a601d802318d612a234ec477020a12ac7d1813c895315444518a3d03de156c88b8a271436028c4198f3b0c9a14f432c8a430ce212c43bd87770e820f841c184a90d3a243c7788bd920e6283c4f88a2f0616313a34ec55b0aa2286c88b88a3014614f452181ef0ce212c43bb874107c21dec3dc86590d3a28bc8b4831105ae27c234eca430ce2445c124829108561ba44f88731212512a62ad8551143628f488b88a3014614f452181ef0ce212c43bb874107c21dec38688331e76193432c84a9121e3bc45ec8a0f13e20c2c627843f145d12a61c18a4304920a4409a8c19089610ac39890a913e204c434e8afa892712347e0402398d6008a053cecd0ee1008e01d8023014e0e1602f8700814f008c32680a706f63cf461c40a7870a0dac15d8bf709262274608836b0cb200ec2ac8555014e047418b867703d20b5c7a982bb0046154432a864d1e4a21bc08284a90ee214ec361877d891616963918633067e0dba249c38506d62fdc608836b0cb200ec2ac8555014e008c21c86e91ea6046c18b864d092512a608d831703d219dc1b586550c9a04143b886c30e460dbc19f83470c622f92249c1e905760dac79284b510de122c0828be50ee20d1c7de8780870b1df460884a90efa196401d85590aaa029c5fb8a0905ae3d4c05488971032156c7dc80230c9a14f41c281051e4a25821c2c35f0b6a047405181e707e219bc24e813f170e1afc2d2870b0e821d843c3869f156a25041ef90b90a1a0c941c284928efb0dec01144a98046156c21c84a902b63ee41f888968953008c21c84a917ee3044011864d096a39e42458b4a8dd308bc0988ed50d3b165c18244a99d72008a17bc6550c9a0cfc1a3863112250b5e117881e804731ac011803b09522834425805f01620b5c7cf890c85af008c51f803b09522834425805f016219dc2ac85551dd2195432c869d0ae2036c06b81bf0382025416b82f713dd1a7601d84a900462834425869d0dd228fc02f80b10ab2155477486550cb2036c06b81c105ae27bc05880db037e035c33b809505ee15ac1e98e768dd304d422542d7845e0c145dc82d7127d0bde2db811b062e07a43dd85e5044e1ed43df90070e161c9c7d082f68d3b) (ReplayFast.packedGroup 6 0x30465038c09a1c225925fbc54b0caa0b2c5f7c947066e2fae0bb828a97cb08e419e4b6983d619543268a0f148a289c18b90e122822d8c4b6833f16d216dc46589f09773017c2f046c79df21b1a22ac45512e12ede40a8f7a974719345ff83e096f3074406c4731907a13522a3c5230af10f8601d80230a8e44e45338b0703d60f844518897062e1cc444985b72006274e45387d196c6226a398c3170fc23dec44883610ce2125c32a853d0cb2400c45390e110de31444658131112a2edc44e86158bf61ca4229c5b50fa10f86011854714ce2c1c89c81eb221e092401d853d1762153c4e980a307de44cc3bb874107c2114c054873117b60abc4f2445380462c1c89c81eb00762ec42a789d307de44cc3bb86710a7a2d841d480a3092e195432c884b16f20c5c4e883611ef6314408a81c902621a7c504876f07fa114c30a4b798cb2212c0118b07227207ac01d8bb10a9e274c1f7867116f2328419f8f7b18a20b3c08a82eb01fa30fa5bcc659109619547bd8c51059e04c4504876f07fa1662583d13b10ad299e8b08a1094634384453473183d644cc3bd8671101e27347bd9093189e1cc2220ca07088227923f9c9610fdf0abc4ad4547807619343f78a43107620dc4528a3f0a9e07bc50e83ef1e0e0dd40fb833f12de2de41a98a01148e151c89a47ef8076008c326853d0cb21fbc51e88a113b620b4486854f03ce0d847bd8a19093a3c1c1ba81c103ee25ac5bc835313fa29040b186670bf631444f7811b0b6e299a3f7c03b0c9a19c4783837503ba07dc19f8a31121e215c3f787f311d2153c5bc8353120a240448983ef0a8e12c2518c64d06ea0cfc78381f703ba19c424b803b0046196451888a3112221bc2a7836116f20d4c44c8895114e02ac0b185fb08f23ebc3ea8777023641844494a318c9a0dd419f8f0703ee07040ee867100762e8c2a78a3106222c1c4ae8813102e279c5bc835307de278c5dc89f4960f19c45838ba29773151c8994a31807619c432683751e0e07740fb8ba30a9e070432c8a3117721fe44b18f7b07de2f6c628895c977300ec338864d06ea3c1c0ee81f71746153c0e0849700462ee4583834b06a6280c4f08a1f13ea0d740b180a107de046c78a9132977300ec338864d06ea3c1c0ee81f717460cfc0e084791f5e1dec3618b0716f22ee408d8bdb019a42725dcc81717712f6e3388ede9773278c4098546960f19644258bb8946300ec338864d06ea3c1c0ee81f7174607040118659224a28c45838bb998a23dea5d1c33f106220d4633896c960f008c5e78b79007619543268b0722420d4c5cfc5390c612de6326834b128e2d2e0df8378960f19c40f584791f5e1dec5a5899f068a2c1a5a5c2ab02862732583c805133e20242a34a31960e203a4a3c6550672085c1698f7a903f14e431747bb85960c022a9ca27088227c222ac9f51456110608d8ae68077193401d802308aa154c79e8c808077008c2a9803b08aa32040fd855f1866320c2208ba302223d3c2f0c1d101b511062a980230882184481285e10abe30cc22a8c81095219d4641803b03ca17ae23b8f750ef21b2c0c7c27703f6198432a865f0c9a3d44123803702463fd40ed81510106057407e818e8bc3008c2af855318661154640803b03f6320c32c81251fd62f5c7f8815105c217aa220c0230aa6409422a8c810882008c2a984a90f7600ec22a855f1866320c63685e116951efe2da90e28bc3008c01d855308aa157c6198c831902168c23a8675092e07ec33086550cbe193429e86591eea1dec3bb87790f721c4c3d785e1103e28c41af85b706161f143c387bf0bf209dc5058f51048e05ec4a3481f824a207a5a5cad7174511566358454903f207c1804b2188864302323cfa31f5d15760e4833c88ab00ec2af802308aa1334267855d0166154c61986470406420a323c0230aa6157c22a84cd099e157401d90251f96008c2a98c6d0abe30cc01d8455099a133c2ae80b30cb2191c88a82cf0602070484146478046154c5d18c6d0cde115432c864714620b3c18084a9022a2b9a557c1eb16c5115601d80230c9a11542a98c6d015228c432390250926008c2a98c6d08aa02a45188647204a00ec5d18aaf20121eea557c0230b6e046c0ef866f0952168c08291368c8f008c2af8c330c8e008c08d866f15ce12a2518c9cd0562279250bc5110a75232e0b7834d05960ce2425c213042e0bfa40fc2c305962c9c3df45c99dfe04fa22ac55308aa008c2af85c91865146685c84270eb61d8a22ac0230aa612a45d1810503be31b422a881f0b6a19bc01d8519204a212c5c3831713a20d8450b88cb1036198432a865f0c9a14f432c86110f1a0d6450582cb02f60bfc19e8f510a36135250bc8cb0936195429e847b0f1a282c3e289f7059641223e2d0e30bf60d143e286208f1b126c59985f90eda1e32425c023174600ec2d1884b062e232e8048a129097168c08281df004604742da866f0abe30cc01d813f0d8a1ef42f185711b06017c13b827905ca17aa28cc0230aa612a45d1810503be31b422a881f023a19bc57384771eea0c5c3bd86c30eca1d7409e90b900820ff41ff8a0b0a32168c21445199036008c2af8c3304ee198432a865f0c9a3d442f584d5067e14647c2815d08c9207e4eb82b114111d0e6db85711b59115601184550aa640943a1864d0926))) (q (q (ReplayFast.packedGroup 6 0x196417b8a67229e4364093901512dd049e50881e9040628a424e81050aba02a44f986150236291c09f84830d7e28e40b2869e820f08a40839015024d08e633389d113ee27941b085fb0b6e2df2093c03b004619348078bb10926228a083c2f70452008c32a8659020e153c11c83e1062e445442589d112c228147bd83610156077c24e82cf18a23b742cc8115039228241fe8b6b217227dc093876887c308e411482f720120f8228cc34f032d0f86083854f004620bc229810507c2146433985530f76119c2c0833f0682065c44a82af139d16060ef85c906dd154e2a6854b0046329c7bd82af101d14660ef89d1140a27941b080ab093a046c09f86bf0e161a7c55a815d02c60b0c5b589f688a71fcc43743e180461964425882f0caa19340ef810507c219cc7bd8c51059e045409881290b321dc420a86c3090616921f0c6550cb23dec62882cf022a04c42cc813f14120ff42a9423984520bdc08380230caa14f432c8239062e44544e8881b12c2281c50983611ef6041423d85a30cce31440e48131141216d43c6851914160ff424084608473195401182f70452041c2a5854f0a7a19641f087f312c2256c4b187f912e22594437835b0ce607a415480ab093a3dec101894d047215744ae811b0b6e251c3be43e18caa008c17b8229020e152c2a6854f03be114c2c0820321b2119c11c83e1067e0d644478a13145627d4339836f020a1ba2447c1df111e041450389d5142a328c4f4835b0f0202ac24e82d302361c9419e815d0379223e0ef8905140e27a43c086e9823642aa2c0c82b105e041448244538a9a152c11480230cb2212c510820321b2119c11c845322a61cc42aecbb918a1114e2a6854b0cb2114c0828a0719460d1c628811503a24014447445383be15342a586550cb21604651845318a20b3c2ae45818cce077c32c858088a7281c22989fb0dd21e02510c6590046212c0ef882b105e199c08285818b4618545c38a090b023dea4a3c7bd0f6a06f438590e302ba2ad44af82c306790f862a6854f0a960f840828a07194628ac1a38197128d0f862a6854b07c2284c39889f5032e046c50187711f7e3e221f0c1df0a9e0f840cb890508a6251a482c66703be24124a3c1df140e275450a89e913f60d6c3c080ab093a046c0b18af0927b2fdc4d249058b46185419189e4905f281c4ea82af113520ae89e88a6832f152c32a82d317dd041e01d8023141e2ec44b68107144e228c0cb8615820a07a41a3847b0f02172639187250d861b342e443e18a9a152c65185a30a9a152c3988bb70cce0c8e08d85b7226d0bde1bd82298076008c5d18229121e243448888fd120e0bdc191900312250c8e48181f10ce211d425687790f5e45740b7890085ef241c2a789050156243433887f11ef6240c32c88e91eea11dc3bd87650646244c17b8c0b061623fc1678c511dba2a4408a890907fa42da17bc8e90a720bda191c6711eea1de43d787770df211dc48186550a7a1964870915d0616240416988ff05fe0c0411381c9052e09ec19e422997460f8401d80230452290c8a78323202225ba191ca110646291c41c8f7b0a9628fc5148f8d14020d3c16989471efa1c24589432390723dec32c8a3f08f228441a3867903d628a47d790e1020a1dec3bc80a90d861b2c444819518a206cc04181c103a204f402080d2845300ec1148323200628f22a9cef321710c8e1f08ba304520c8c80183570076008c4198c330132124486a816d02d6014c5a7444189221eea191c2291746185405484410646154a394c2d32091154e338803b0aa625b2220c6710882258230ac03b0cb2212c30a8729064719543268323062e302c3dfc4670f7714e449e4729862e1964338803b12da289c7c68ae713fe04543dd46158ce2195432c8a0f12c23dec167859907fa281c7ba877b1dba1d9485c8a0886470cfc5cf422997460f8401d8023064628f4416914d0a9e3dec50c9011045116060988c50845312742c08a0d03d20c5c339835b1482276c415882f0a7a25ac1a3836f0e461c9438f870d0f721be430a89ef023616dc53f8ab51686438c3c3822902be17dc36b85a10bbd185605586550a7a19641678c5105fe04540e4822716860a5c0b1827b067a27f222ac33716ea0ce2191cba307c200ec0118b69064602a422a816f20222eb20b7c16f069a251a22ac67103d611542a3cc1116c616dc4f290e112b90c8e01d8ba316d219c40f584970caa14f432c8be511960c8c18b884b1426281c4fb8f7b08ea0b3c2568edd0eee1efc5044323804600ec5d18b690a9619545f288cb0512153429e83230a8e1cc41678edd089637b487e8df28a8f19c40f5854708a7281c1a189fa864719c424b8c43059e3b742258c011bda37cc30a8a13140628cc394832308a5185633884972282281c4fd861514412eb633881eb22a630645d6854717ed30668a1914117ef458c5034be580762e8c5b4854f0ce207ac24b80230caa14f432c8be5062e212c4e88a07140a25841b08f7b01563dd41678c510eee0bfc08a81c90df2089c34f829702c609ec83c4be580762e8c5b481eb07c2008c5f2833f17ee3064509897114063e345154c198ce230625f2c54d0a96195432c8c43059e314476e81c90382112c6ff8be506b1310e65191410e61306660885478b4611d45b184ad0c821de43d785470c3d) (ReplayFast.packedGroup 6 0x12225d1c5d11fd12da62788cd4877f182c1df46d7841e1b5a08bc11b022d29de28c830294eb26ac4d1899d135e23dc81689ac92ef29dc4bb846d14e9090e01a824281132da44d64009830e042c0048088936b05940b189b4973f388c1358cf4970f136c5ea4b7d8cee1606082858096f326844d7830b13392dd64d088f7062e26ba5b4cf171345297652e8a0c80df01bc5e54b619232283a5a1ca0712ca0d044fd4b2d88d2255a578c3531e4d2ad65138a2507da2852534c315061e2792275c2ef14d20ba2128c3d10c5d09361288ce918e5090e2758242835b09340d64a858b0a16b2443c1e5110d2456185891491e3137c26b8dda8b2f3a940ac40f98b2e03e22fec8f10bf929f6054890291db07944764a618422004a52bc31114a51e060548c7112210c8e18883228bfb1e042fe491994c225b23cfc79f14ae0c5c48c488982ca11b44444a6981de044a52eca5d12d529861a089fe94bb0d044fe4931812a3a9a497c84b126104c642581311fd231444974a5b9efa2fac7a548f18f0207a40f188f092e7296c1a1834712e5296e534834113311f3e2fd81630c471f3c3114719963e1c641954a578f3e2972519c671179a1e62510c06104ed25f60e481d101023a924bcc5a308ea3d5a4bacd47018e33c24a3c47b1f9d24f63338eb087c30f841954397872e135235ec6bd0f2d22de70a88ad9cf2176c73a48a988d625e236ac1f10961106633885b50da903e607c84188c271e1c30985dc8aa70b2c2a9833890d721ac5da8317062222a2435c8b710d60c244564923837e12ea48dc03d074d1cc668c87311c2924162b88b2c91df195432c915091db058c443488f88f2414241cc2cf05d120b6339836e905725ec53083451505207e0788112901f203c2b8856b1a3d203e68e856f1a651fce05983e48fe3246c18589228f8b43ac52b47bf9b6a15c42b78e908f7716d42db8a5a8f0307c40f281eb11d91da654590b28e6304ec6d246e98382303a35fc97d08da29f22f0c1c10bc117f649081df12f517ae0f28eee8b4b198432a865f0c9a16922e4c07300e2076a2d2cf51048d08e675282390025157616f833c85cf10fc788416d83e604447af81a500ae05ac0b680130422085c173455383920c022a5c0110225151e0df904e831f0c440c7451983822de2229c3170c290f8674f90da864f14e460b432188f244245af42f78a360a22114c5b5023a065e54285e2831f199c0ef810502df168c191412783ca058c8468719064d041e1a682d3178d016e10a8213042e41f201dc09112d9008e6358023020e193479e4023831e00ec011914f14ce041c02d81fb10720bd2055c3d30af100ee083803b031e0bdc01180ab105a44e4506914d03f6016c093822912d5049e32c854b0a9a3ba45eb89ef061616dc339854f143212744ed83610caa14f40f18127148214644fe834102c60dbc39187250e3e313c5a18787145a04542fe8151146a09e417185c88157041c01d818f05ee008c055816f0616008c32c819709a62f5c2d286bf03f6016c17acf9f03a2432411cc10d02a1065e32c8bb710963dea0b7c023020e00ec0c782f7015607c40b78111032e08e426982f511de16942db8b63088220aa17ac02303e21afc2db8b6307c108e60838111031e00ec2a6854b0046154c11c805b1e9e07447cf4197822207cc2a6854b004619640928bd702a2154c02d823882df008c05581f106b619c424b853d02de151c0cb855d0a321cc4154876908a6016c2f5895d12be16dc3df8f8f18161dec3bb870d0f0e0c8481e82f48bd7016c0f885ea88a71cc415784530dd222523b4c94d0dd2267a398c95b139e1ba623b834118151afe4e682a9133915762a6854b0046154c11c805b1ef60bc6109821104e108e626a8b05101d065e2a6854b0e6225c423b8c0b067e0d040cb8a0282df19644258bd71ef502ae33884970a9a153c2a586550a7a19644e8881b140a0d8426a8bd713ca16dc11c830f134202ac4b0816f022223bc4fb889716c215741d487770f0e438c2fe8a130912282a055c659103615342a584d517ae27942db89d10a9e281405583610ce2125c29e84771eea1ddc3c382f1142614644fb81630bfa1f54505811f0d7e2822178c5b70ce214f424b89d106c23dd43bb87870df21dec3b284770caa168c3e285f913ee282c169817b067a09ec145807f052e119417883fd081610b450442398cb2206c2a6854b09aa2f5c24b853d0dd205bc11c8441142508e62d182388dd3196440d854d0a9613545eb89e50b6e27441b08671092e14f44b081e51eea151c3bd87771426313c3c38519141227dc2fe8a0b0d7f102c21f8f328b93102c2cc45a5939a0abc449455d83de0fbc25843e1a006454a17bc023144a24f44178a070a9a152c65188230cb22f5c4f4830b0452281c2a6854b194619543268965182228ac28c89fb0682302c233881e831f2efc083403b820e00ec011864d1066290c51e8a271de230cc5d888a3031e25b4114c11111dd063e02d81fb0c9a3bc450781f10ce219647ba84770ef21b2c0c781251fe2054416580fd1f1227fa083c1070076243c114802305ee2c1c481914507c2405447443e18406244448189070fe23dec32c855d11fe16dc18581272012244a093c1e3068e1e044ba877c820f008c08389df0076290c2a78a1d015620e47bd83610452)) (q (ReplayFast.packedGroup 6 0x11bc3d9463f8eda1d8a24ecf7b0af9126e1009082890707947e3417989063b020bac17902e91216100837288ff080c25b440b8c421c84416439b877241921ccc17b0c1e0ce20bac1750025029e1cc80a719150816821836e832f19fc24584b4814f2c6c24e84990936125c05382050736065c5628a9f07ce2934205843107c60f94326854f03862b4421e8ad30b460ac456a847f14f5102e0538205093a126424b8197153e126c5628cd503770f8c1f2865903a210da0cbc0a7032e06ec1cf83e307ca19540e584648377065c053839f07c6029c0cb839f037612140cb839b040a029c58d849708160e7c2a7849b092e2b341f38a4b0fe60acc469440b881610f421d88530b4621520ddc3e307ca195482f41978736081458d849d0936125c54b8197154e168c0dd4489967e3eaa1fbc17b1ff5065e102839b014e0e642428497093a12244c0860309362a5c23181bf087e126c24b849d152e24a4082843d154a065c18b8af114dd0e6e10280a707ee127424c8497151a213c5588391073623bc205843a87ef081424d849715590816221843907322c6c24c849b088a0fdc5648aab126e168c5658fe30cfe263c0828197062e29e4102847f86a60de21fbc439014e2c6c2028945093a126c1fb44058cfe120c4918bb887370f8c39a84310736072c23281b18c0e182c26a40a7893a126c24b80a7077206c454b840508862a6a202c3c50732326405383b9093606c424e8497152e1ea45368b1b1512126c24b849d152e168c2118a9d218e249c18b8196836306c405383b9093a125c21c81bb887a2a920d8c0a707720f141cc8b1b0872326424e8497087e2a342d1841d084611fc55340a7878a029c21c8404832f19140d881bb0c7e065a202c3c5014e10fc1e283991932126424b840515a62c6c55885a3083a108c56a847f98fe2ddc1e38c4f103d11f605983e8880b0f1421e80a78936126424b8ac50f5229e41cc8b1b080a2b245558499092e126c5628645037618fc2d18acb218e3f8c49b898f020a0c5c05385e2880b126424b849b08862b121fbca891536168c54e43f58cfa15ea1ccc3f5073e0e621fac74d0ad2329c1fb83991636127424c8497074a0fd43a587510d261dcc62a8c2d15ee307430b847d084632a41e4847f16ca2e3459b818b05ca30321fbc74d0ad2329c202874d0ad21d3a1ccc74d07320fda202c3c518390fde2b4849d092e0fd43a5869318510e6658d874d07320fdc643840518f10fde3a68569194e0f14623439987322d141fb83d1190d0fde58d874d0ad2136430b83af0792311a1ccc39907ee0e8458443f796361d342b483f7194e1d4462387730d6e0f1464346b796e211f21ccc74d0ad2127424d849701e20e845848ca707ea328c6548c470eaa2d145cc86b71e4203241088bdf0a3e01fc0098399072a0a2c11288bb070a2a5a555c49909362aaa3a6cb1707a60f1c5718b45188e1d6439b872d0e9a0fdc58483a118512b8e646874b0d261cac57e875915c52bf61d2849b186e2bf2646c3a5191a1cdc3968ae307ee0e7c62a8af695c70e9424d8ae3071e0e7c59b4c8d874a32341fb875915f9323624e8497191a2b8a61bc38f073e30721fbc49d092e0fda58bcc8f093a125c1d28b17073e30dc64a8c5496e3108c5b843f781920fda66ac49d0932126c24b8ac507222a7a294c67f21810ebe28383af1d5614a2654c569093a125c1fa87550dcb1b943c24ca7893a125c1d783f5194b1d3439b4c2998aa30a2651c49d092e0f241fa8c470e961cac1d7474f98aa1cbc3a7849d092e0fd25a9c00f02251d6624e849916a511f624c84971945101624c849b0b0a107423e8759080911f624c84970c2e107423e4ca38c2e11f264dc26700010ebe24e84990a0e0eba64ac72f0e9e323606683f698ab127424d90f696a701a41d84b1b994a2c6c62a8b530e96127424b857107e92d4e24e84990e560ebc1d8850700d232a41e98b52987703c40094b1b878e3254654849d0936125c6528569074a0e7c1fa8b1b18761d2c349838e99071a2425a4c818e9e1e4a639c68106e901460288f4498e34234823842e895f19d425746c781c6038407286c685ef0bdc756873498db0d9c2e3866298cf16bc32c82f9044e0a92628c551150d07fe0ff84b6989f0d5c31b4c439a6a091a21ac5cd08693066198907a982315447628c110541305e27090ec8e2f058c38b832a8b27003405a82451d89163e2c9858f0cc5304605a828c981f17e4237861e980f043c7c84c05867203ec30786090825300e6028c0303b53006082813f1de610b25fbc5c30b821352019c68700652fbe3418f950b8217a25f5c5c507223b240e883e897cb1a242be46bd8d7a042a5ebc11d213d24ee329843d1275013633a804c809f0e44844404d83de0fcc2584001809e00040264bd5a1be004c7c880350549092e125825b1bc50a9e10982a6979b226c50382bb144d12362468aa0979712340fc8445096d2f1e265853a977f144c29d444783fe111c3428530950f1a0c2be4973805215ac26b826b180d20ae4b9882a950719d43358a8692f725ec541847314f5264e23b8469132527264e289c908e62562596c47716592ee63018f6a976f1a048b24bb58b96314216bc5cb05ad1a9618886a48e53183c3944bb189be2d42590c68516412eb62e58bd6820f182408344898c06) (ReplayFast.packedGroup 6 0x2c0a411c0a718d1206e0538c62902b029c5a0480b814e31ba401c0a7188120060538c748fff029c61147fd814e31723fdc29100b63e42004c01b0011050e18681428f9f0d143e747eb83ca3e0a3f3c66b111d1a760ef869c8d530c443544117841e045a37bc1df128d083610686f685b3172c16c47e583be24f23f0c30914fd179633985e48f6702cc39a42718c8a1ecc108821300be09c23d9c05b10360abc3f0478d8e7201ba322cb0500b515ce10b82130ae50de60e083788c7f2d6c02d4627823a19ac18c85b51ffa427430d86468a7b085c1098f78854f12043d44289842e0844174405b80b60a2205ec1c32121016e3138213042a3a5c31380bd1bce016c29e82a70fd60fbc426453d842608446de405b8c4e379c02d885105721f9a153c05b0c4e02f429e82a70fcd14f602d8627017a0fcc1f88848854f0fb43f240bd817a156c153405b8c4e437c3268f250c4e437c1098215053e070c326805b097514c631f87b280b7189c86f8213042a3a5c14f81c30cb2016c10b81cb0caa0cf4326853d0a623f842408439104e19143fd87fd10021ffc31d88028c8b1914421883f10822114423835f0b7e19a43c64645905220f440a88230c7716fc32244d189a214ea313c2110426189c139880a8c4f0844109824a8c4b189c31d8624965b079449e47098ca6192c1a58b4b06710b5616a833c811b19c4046451d86720cd428e87088d732fcc35c8bd695ab11c423d847715a92c6e6a98e41030e364a58bcc6b150d2b4e2df8ad2961f19ec2f446c98d0e0dd416f8a848d0b195431945e78b8e1a142f3418d8d3e1b240c64b098cd63eba571c64b15c52bf61ff842d03663eca557c5b7155d2bde2db830b0bbd2b8e3298632955f0c445574a798bf607c453c464595a618fc3224add83e219c418b916895a70ffc88f4ad183d630fa566c02307c52b2e7d184ac8ee304743b84ac981621fa2562c31521c12ab61a28f86863b163418e46f183c605940c8466d8bf219b431045738b8e0bfa18ec0e9063a0b243788f3080d701ac2b944df841200740349020851f006426f828f043d0c86335832095571a1c1ba46d385960bfc17e86530da52a963298630953b1a0c2f44a9b88f207943358b33208a3eba2bdc5510af51a8e19f837487c30d141f0404b8d221a8c0254a97868a436a544c54f07c518e605e8638875b0b2c1d64a858b8e0c040e08f0882d705ac08781a48e2307ac49e87110d4929f65ba892a94f73a8c8364a79868625e2536c56f0e31272659689c894cb43148344a4d88ee120a525c1e508da3e0a289c47903ca3f92288c5110a26198a4dfc9bf1865271e08d8311213926fe5bf89bb804621524c7cf3b09aa145c75749498c9216624a2d03f03ea076c06c80931d4d24de28885171f9124ce12f8dd887c319ac23c83e0925726ac4d0894d21c226c2493c8a317a228f2491c9bb07de271a47cc4b7096a23d60e1864d1d5d23ae086815491b742844d6427d94222fd4521424f87d640ac4754007852614244df800704f9092e47a824f04963702127c24f11b523d613488da80f3145c03c48ef8b0e0b2246dc24b1b76094c6e4424b84be092a469c6890a55230632586590af90a265c5880680f322fc1448079054922f65598bd49177145429d489987de24aa42ac0b10549214e28b893e909f19f477b47f5804615da015c01500551fb688986e28fd308bc15247818892088a3b9c163068a064a17bc287016e0bda3adc30920751d461328efa8e9b128c819474b8cfa14e477b45bd8cfa30c22cac0b11fa50b762ca82dc8af702c447a868921b20f542bd45b98e2611e42fd816306560d1487190db0fb62d7c2dc85bd0fad1c562c280e71f311b7e3e289488c3f1684293861e8da7072419c44299f5e10a43ad87788bc7172c167830484ab095412c85e28d631a2c1ba448f8c12123a356c34b06e5197e345852b804615f2281c3511105106e26f841a892b03e457d41338266076a244c0f905d1053e0a78a7c8837007424444079c5e38fc1ed8e36854f0854153440395822da45d143ad8b8e0c021c3c2cd05f90b1e222822380c2055a0dec309121d053e1b58780805f07a40f688668017002c58783a51911002e0058b9d029e005c3b980410e960e242018c650cbe076432781c7094212942be80db0ae209ac06688c10fd21fb402488db0d461ab43488797075a2d644278c4a8057031c4b9400b98ca0e240158c2f07422c3c3c286df0f3a002c1e48c4b169a1d42015c5030712002c1e48c4b07a6327463280051669002e2818b490016312c1e38c9d17621b7c3ce893317c2142426f852b0ade3192005c00b09b60e22005cb4900d21ac458783a1185e0df400e8209043e1b8c0a5874b001600bc0de802b193d06f620d838880571d3400e821f0dc21e9437186bb0db61d5c377806906fa082456e849f092a12943a5800b044643c408585ad182e00bc016802b1826077c0c0869f0da606f43bb87150e1e24f485482c717e22c9c3fa8f3118fa2f84203832d070e2992358cb49003a09740638853189601a404587730d61214e4998be11e06137c427c3c719391dce25184a5004e00a447c475587b622623a8c3d319391d3e27088bd15091d2e07380e50e951d362c385850e972fc43fa8c7c897319ac25c472181ce10842c284088d6f11e40f28f568c8b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29545818a8095fb2bf4234846b119d21760f5885c9663183426a4b2385b60cf43078412917322e41f688c896333a142ed8e808003031c0004b1187a23fb248fd089123d173e6c38e290842387a2e5c5cf0b961352585c1b1161305d42314a2380f20a8214dc29100b60da428b829b1445241648290ae960b18a4315820496070c44490415183860744331815083af07140eb80da95e737fc72685db1ca1222e445879295d71a0c572cbf70bd12ae60a4814d03b52a9e8828d46952b0dcc1ba81c320512a4e19d860d0cad294e5298d52951b18c43298b0e94e71814318407380e6026a52ccc6b2061294e06580c719f9294614481cb0386301c0d04a4b889217b2511c3230a7518c633d863093730a0c32bc2890cad261e0078bd492ff0f241f341a58396070c0d249458ca619242f4423d95fe08f400949358892174a0b5c1c302d50c8e5fb83228dcb1b943cb473f804e139c39f491794e6294c188891c91f740fc0ed484381de004a3fbc36706060744096858e8fe33c3c31747cd912e224c18588a48f8b04ac21b47c382ea11823e0d0c90102004a047c01b0d761ad4047421b975e086a36fc7c50fe21b7a30eca730612296230dc61d0c363a122f8c4e10be11e860d784c10f8106be065801d035e1e823e0c0cb00d2449c3d047ab8ade210a3d0c01d16511e460d884628e7b05dc39bc17300251cb600a8eda8d57070c7ff4663821a1fea1bcc2cb06960de232dc28102ee406c75746258b4611ec3124039807200dc0ed463587da219a2f7c54f0e6a0f9c8aa45c98bf60d1435b45118b8a17ba005c00b0a21163e00589448267002c09942dd80160b72252c00b0b91128e005858e8943002c621449f801631b20a3c00b028d0d9600583648837002c7804031801600c21c4c00b1ea10c8e0058f1e84bb002c75d42058016198a0edc00b03b50766333915a83ab041419141cf83c60d041028f88830315bc12e414b89b212842d540e381c6060408540d589860eca025c4c70765002e025800b079e073c06a83a10096002c1e883c503aa30ac6488b471892052c1ed8b9b16221cdc39681d90f822f0a0eccfad01a9075662f81cf874a03520e3c3f31371035606a8b0b130e0354025800b07a23d6457287cd1ec103560e380d5039e012c00583d1079e0f141cf81d903aa0e220ecc04b00160f4409a813b0c69075606a81cf04c20064270821f0dc61aac86884a3149e23ec39e8c250836307a0e3c0d50096002c1e883cf078a052e6488c49168e106c62f40d5893e2e6c24f8aeb039e012c00581d903aa071c252814b01fa04ec0a8839f07a20f145c78b2301aa2e4c3fb8b968297127c5ab849f0096002c07e814b07a22c8a327c16514950e2663b8c5716aa106c65541cf838e0754579849f171207640e78c030096002c1cf83d107122fe45fe8b3101921d42251c01914a112863c887aa893f075424f84a3038e193c4c38b1902a2112c5b984a1192e2c2c00b838909b22a541368f49126a30ac21087c318f5193e327849f0946196c48b87a116323d8248bc1d903aa071c0e78c028caf123c26a450f81323c6a12ec25d051d12860ec81d5038e073c6018b0b02762dca12bcab91519012e02584670cae193c31783c704ad012e28784a10096245a250c49f09422b544bf846908de26624bfc4a1093e2b544ca84751321095e2878a231526095c581897e953f11a42378471133214e44cb497f954e11c44bf425798ae107412b497f893e1284252897f08ee2a7a581c3db1606107461e839f192d095e6228bc504ad2c0e5818257178a31ec1cf8c26960732143e18c3c954f127c25084a5130211a44bf4a939526316c5e28c7704af108c12b4a93883a31da511c50f12ca1284581846d1445012e287849f0942012c5ca898a8097127c250847908e62ac2012c025009518d6327865b029617a47ac8b468a1f143c24f863515262a9c237835714812a9e5538a938c6a143c2508357145918d62508a230c6a28ac1ab850e8c6b127c2358a248a1f128431a850f145a28ee515846b144528b623a84691475143e287849f094612845168a3507fe2892287c50f08ce071c0e781a5178a316a287c63508ce071c0e781a721aa127c2878aa715262892553c49f094228d2549c49f094a11bc55388e307e22a4c56c4b03893e2892549c3d31841143e252850f08d211ac54983ef119d143e25084a515fa0fbc2874afd918e11d446f463588ce071c0e781a70cae193c1e986348f9b03f40a54695823a2b42217c5bf20d61c24217858d0d2a13a216bc22f05ae0e1c79d906e8f971f3438e87cb0eca2bf2384c5bf223d0de63848553060219241bc4aff8a6a1352570c53717ed2ae61f783f115711c5609d8714950704440ab4a7f8c063b9a4a3cae11d5643ba31fcb8b0c7d24f62d1810519a522f63408afe911f40fc0d1488d80fe147c14548518176004a426c1ef12f121261f8888c8813039c2044847a19a0f2c1fb45018bf211ac3c38777161113fe04a80d4897f140425f84fe8a6314c456940d9917a0362422c11d0cf24032421c6170a591b5e07285870dad1f9e0f287e68643079419046a98ce21aa2269c43d17d50b6626982d885ab05cc16a46d58cf21b52420c5510fd120fe301915680a3048c028402f83e200ba1c3c129070d20f633c8a82905301d460c4827814e) (ReplayFast.packedGroup 6 0x13bc56c8bc68a3324dc11d8519176a13523e7c1df020a11ec3e745e39c46381c27285e295bf02b44154ad980462c12554cb7f0fef01bc76985790fee42042a8898700c52856512889b07de28523fbc7f71d2e01bc0119013221d07560ef81d48e2b108438a47cb88de1f2a035c37d00d505be333816e931f24cc4c748dd83be2372071c29915d9006e00d80e2953f19cc57b44ff815a13fa52cd0df20dd04c62e881308fa724cc3e94a558cde2b624e0c1e51d85196e05a865a931b19c47ba497795fe01bc31f49339bce18fa1c4c2270711137e1bf84de82df0c440b746c786be1b1a495c1731809237608e8c008c3f19bc30f4717868a1c5a415c84b21651fde0378f648fcf281c4d282b511351f065e28a10862b0c545ba479f937a270419089528e9b0c044258ea68e932ddc10982fc8c4f097c70c45e39c2a388c6a5824f1b8d102e333840a8b9b1e7c52a40f581ea076a21acb29206a3b92218c54706750cd61688334878704ac218803e80df10d403742f585e207ec17a406f80de201c1e181fb00ba0bd22e1c67d1f2a3c3c3a6457b9716170c52c43c3a006197c03783c30af63e2c2ca85cd0bc608bc53e45e380de0f0c2bd85cd0b2a197c0a784351255173662883c28b1f0c5c50e43cd921a28fc18b8a0c878715e41e1805f15450f0e554806f162e26bc32f89a111ee0c5c1e688c10786084c01a8b9321662f940568fd312550f361e183cd086b017c55443cda1ca2aa21e1c74911822c5c32f806f100e268447b89b1135e07a418b802317ca26ac49587f7133a1a644d240218cfa089c010821317190e8e2e682048607089c010803516890a2e145890c85ab2ee448142a9868a1f9a145c90312264384474424397662832037caa900ba400c011806e847f186469041198126004a037c24900de08941219013062a42c2037c57902322f9480985e3049208944608b670082090c11f83670abe02fc02a828b060608ec27883a301a2033c1e69087013224c404a82d503b617f400980f715f60aa44c6825f00dd0e8e2788579099a090c18a8249044a2d9c2af851915be0e941e783c7086a42ec49942a990563dc415489031426189c5044303874613ca145c0550af204645f290130bc623045b3823f060608ec46e823f00aa178c1e1833f0a320a2c1ac82cb17110c164ca8c0b153d0a2e1218315047e0d9c2c790c9132a043c59f84671816451a08ccbe52026178c11f8249060a1f041248fe71f8a15e411f8b67126e0a2c08c8f3f0bc601541b380b10b1e090c18a82250abe0e941e78791126725dc4998e8a958b2ebc48147c180aa0d9c7f380b10b1e3f1480988c106b20a0485945e384921912182c57900aa230411f830501a2033c04a8b3c860b146458985e3060a13543e382cd0a2a1f021d1c3a31b7d0c0e1b3830303a22d5428c42438af22a8c62886830afa09241218b30847f2c5c0118ac504922f94809857d141a240c4f28a110cca19f40f58b311426050c11f877b0fca2582562c3070492089485883a518b10aa61b582490552454c4ef8ac512b52cc61248225049508fe0fa8b310b2a08fa183c313060e23fa5e2c96f068e291a574c34115d12f0e84c813e9773244c1a18900976737945204bb1821e004a5d7c913068e23a25cec10d002529a65348a11060e27ca5cdcdc71c46099467a4315862a28441898910862b0c5418c8902878740fc1e14ab7934223dc184899c8b872fbc2e18b0e871300841c44a9f9482243451f8a2508a625aa4caca0d1422240c5099141140d26462378a3484b3136412c411986720a0408c406f9b86373c6e5806f1b9926367188def1c8601bc71c498b8512069e81f81a6931305d422f4977932a26444bb8ab7131a262c4c44995953e2b544ca8990973342d44a94b97839202047534133a07e04ca56fc289079e2b7a5cac2cb0a39105e3078416967b0d9c753801303b603d41824abd8cd63dfa55bcb3d21c22ada4cac47513292ac612e811293232ac454f8ad513212ac655e8ab1131711ac2398a9f13151ba649886e8882f105c2324b938aa2090a5aacea70b1e2acc1ac82cb16a92e3e234899491df08445c7433d86b20b2c19e473f8e0e23ba12cc2590e7d0f0e39e835880fb01f40ba83c28e2b005c38a406f87b60fe4652806e84db376c1368ce0971f07ec11c428b80f60a3414581730aa22f525c6c2370a663c3c59a4b8991820c025bbc5cb06012dce08d8bb3215115762ae8358966301547f74ad98ce2199c56c4609867a18245984b718ba21da24c9c9931c4114863298520915311e44544b65801614ea2f4cf970bd2171c1234b5f81263c62290c5210b952d6e3078ddc96b30b7c19e817702e629825abc5370b95237684380950132004c1ac817311b92d561b381c903a214642c7908716a90b56843809505a92d5619e8358877b0ef439a4b4b9ad2176c6b54b4988960e9a5a3c039047d2d162a38038967f07d40d142d585aa004a576caed03862cfa5a0d0bb08252cfe8aa84cb09412cde0e186631d792cd62e58204806f00dc1224987801a261a596c5c7161d016e2a8829100b60da43418bf704092c0e06689c695032cb40a1877a91cf0a4402d823b175a2bfa470c06102a12376168833c8b9b1d342e684d491af08cc26a48b190e622c446490e1119d21ee46b887b11ce237454d88e094ab)) (q (ReplayFast.packedGroup 6 0xfc44a1498d8a8a1e2a438ca550cd619d456d4851816e2142342c64d0d091eee32684f283b70fb4438419f8f76297c2df8ace8337067c0cd81da93033c3c319495789463d324aacb9913792546325895088bf05c422f49518ca619641d1494f929e25544ab853112a125062ff887707e2260232ec6530cb219741d1436786ce3b72498cd31019235b220bc277044905ee0bd839905a2105a478c7cb181d233e2fd884c8ca319442be48c7818e348244cca5301960334659487393a20c2c4e648678b963faa424cea51e9d201e04b8ea482930524252809a900b2d6c44683f68e2b176c26c871481eb03d460a47f590e6231c23988ce8ea326744d8899f134a26a431d89a68dfb23a4184895c8bbb177442b46e5921a283418489ee8bbb447444b459792d621bc1f789628807215c45288a117b6224a151c1d1172d098644b88a5062e215a11ec3ef134508e65ac835881e70bac0798a60843b078443341d38f6a17720b3c2e922160bba091c0f905d501460288167024601d40e9805080eb01d406b41d386f62dfa006c00f001907165348b7882cf01441bd816716fe06b63808c3282cf1a243fa4123879e320a03ac20307a212da028c5ed00ea21240b38135134226bc02880bf1e8a04944ce830b19ea388c1128b871b8d014642489af13560144291816702ae03f40d6894d02460cfc4d2898d1f0a1de40b187af133e18941a789b0835b2a0c0b34123909226bc03a89a11356201c0288167035a055c07e8f2f129a269423b898d0ef21b2c0868f89133e123c5bf910f0dfa196c11e407580ea059c1bb806f02ce07f402884d1043901d6402863f02ce07f40ac812300a206b47978377047201d41e3893080eb0f4c028c16702ae04440b381c503a601d402841d3838a15e45bf41c582ce055c0e28579035a21247cf80fd135626b44a681d310fd087627f859683a701343bc86cb03a60ddc4d841d383ca11e45568eb6838b15e40b390d303a62dfc028c57902ce07140d680511e8a049415189be83a7059c8698579043907160e281d302b108765bf8075842a06b47f98f4500ea3a920d6c1c31f61059e2f6822502ce098418a8b9f135e33d44d689a10576388c27b84f51b8e08740d686dd0d2e385404488ab07ce0f1c7124261909226bc4d588f702ce26b433a849704c2314c1bc899f06ba1b9481c8f0d1362266c20185fb0a8a269c2da87890eca2f5c1c183a68dcb089447b826118a6059c4d6887f135601343bd87650eee1d043728ac1134e16d43bc86cb0e260de44cf81eb0cea125c4048503176e253432289b108f223c43b985c90656438c2cd85410a8a1f5a130c167135a33d471184f704c202fc78681ad044a371a0d6c1ad0ea237845b48e068dcb0e0c5eb8941134e0e444d142619356059c4d6887f07e638520b3c8990baa1a0c0b38f37093e0984402830684c3157c11282610dc922660378805062a33d4711910f04d626ac44c887e900b157c28186b1176e0d2c4248805135620244a689b1133e25fe80f89c08f4f24343d3890e90d328fc43488a492eb3ce44ba40f581ea244418788fe84db44b47c94261973609b4131826092770d2c358400d801a05f401c49378b960bfa498c8f30101226667a8e1501920fbc6a5897f134521a61f78a1c90930894535426184c234aa372ce2319ea371c37284be887710ec3d948398d0e3e7239bc43b07c5148619b833905021cda28ccad508ea2e3a265c4cf0a750d1e7278e4d0ad238fa18ec93b04090c367368df11cc20c746fa424b9456281c1a3896481a30fbc50240638c6a0fcc44c405590920154031851901a23c22031c84900c6036603789bb1865018e02a8519006a018c0688f090a3200d403180cf01a201bc8738c330046036412e80f31f5a0bb202ac51907420e94424805501a2033c290815b09963c1c81c864b0c9a0fa40378041044a092c53a88070619132e10983a50a42056c28c8849019e034402a806f07420104112802307d23c1c81c864b061a20e453a430d804601bc28c830d0f7e132a290c519109201bc1d28225062a0f4c77a84cb907226b224ac6590a410d9e24a844a861b033c068806f06ce2f1c04a893100262cf40ed84cb1fce05cc1468fc881eb314c18689f281e703cc07a454d92ee153427946fd96fe3b1488742bd8dfa0af2323c0231f9230ca05ec3e5017a0f8a12dc26904b637520a0c14103d6191a42fc4db165d189e3138dc48c6b21a431a885e90f321e444d44cb899624dc7f34a778cf62b924cbc67b0c65260e1b38b3491b739046af81851b4d1fde53d90888a330e9428c46399f6a3cfc31c45e38b8e20aa183c307156d14661d085190fee1efc2f1822511b5178e11285e2860f0c1c4f2830d1205248e7e88358910b28946048a2a90f328941f98a268f5b224c1f989ee8d6743a404586b30f5914663fb8519109240e424282251e1a2f1c7f3824b06960d441bd85230c8b19144a648499eb63b4c3fb8bcf00462f5241cd0a118b119164d589b10552267a2ffc98310f20fbc4cb41c7910a248c4428849038d146611285190fee191441c89bf186600d47aa84cd05d20bbc07785ff0fb120e63fb8bc71eaa26fa322c51905122aa43fb8645107214dc5ab84d514ee08ec61946458fee26fc3fb8bc715523f9c49b853a8a332aa43fb89bf1866191487385191eaa) (ReplayFast.packedGroup 6 0xf44231843f06960b6a445c1fb05ea22a22aac55512d91e7e48b847708ea25c2254c4a9144d14c626b85691116292228dd10705dd0b6e16d879f0a62253c28d89b514991e7e3cf89b512a5245e520847b12d514c64e18959136627144db84710a6122ce5028963068227e2305c2891e1e265a24ac4951fe111768668f3f051a182c22e48a980de3c2c619452f8a5e2c52145d0a5051521762b09026805f00bc42e41e7805e22a40f388b2922b26c423c89aa843b077c10e48a9805e2174490445b9416284c22d89608d7f22a435f48f58b4609fe520827f114d1fa601187e91e35230e117906c917722ec45243a38a6e0e8a45dcbed14850e461c88736915f22bc53883f3125122e650489e5141614c44fb485d83de217243ac893114a215c85788a0806f3edc01b82a090e3256c155894c90c726144cc83ef10f903460688a0c908722544508897114e29e445244fb89b213ea419c9e112b6273c15489da8f770b3c4bb47ad913621bc44988a7114a063c42b4627922a24721f8c6df10d60aec1f8891684b7096c313474582360bea399c64b0f751a1623788748c3b2eac11b87448c2734a40638d668ba7294c4d14265998e36641328d708b73070c0e8866302a9090626d824109f90e561ca861c800f094c0034519894e146207bcf6f01ed0b5e49982d6817702ec8264575812e3f5228dc4a710e1038e0e580e2853b146c14e4217842e210a2abc63f00de20ca217c11f085d14fe33585b88a03199c309449989321402279c9b9152503de07b8b2289670b4c29044338a7e150436c4123824602041dec05500a10a2e5208a3508e625aa091c081079e174c1e983c70516056c5348375176e048c32484cb2176104c493873285170f3c1458081077a065c25b88f3038606ea1dec557078e0f3c04083bd11e613cc21982e312fa0f9c259443385d603e42ba43bd9e360f9c82d83bc824731cc1b98375099614ec5df81bf0382192c28a843308c63d7409145d38a060f3c1458081091a0f4c1e38e9b0e6a12ce78d84b3045e0ef22abc55709d515d678d8bcd07ce249c4c54557878e0f4c1e78249010205fc5508e9b05161cd44938e5f1ba6155c6ae42578aea095c45c43bd924e053c70a412b82560ef22abc069043513ce7e88603078222fa259c0231e360a941508a591446072c84588f282d7284c5f18a44810302040b5848b0f522dfc0b5863f010219fc24586331e1e1a1457187a9073e13cc1198f1a82d705ac0408f2b16fd05ae265808108722efc29d8515096642ec4798bc71e5618fc1e983a502d62f3413e8f1b05ae263c0a781cb12ea2a4c449855710de063c453416b9e5618fc0b58f1a8967020425984cb178e3cac21c85d3010223cc79588c28bff33ec20e8cf2872b0c5c52b412b872a2142040c12b176e04ac04088bb124d020643180810449069e1ba88f506e5020609581a70a7614541e988f30a4618fc1ba83730c962f1c0df81c31526020453787690806238c20184370bfe1eb4154890117b6278a45dc8bb14d30dd41b9864d21ad249e4938a19a23222841f88a1892830e7c1f147ad93b60acc51e45ff947e0aa4500443793c2229c1598a44825704ac5bf43678b960a8a095c12b07aa069c2bf809b051601c40ddceaf1e3504ae0d3863f08960f3c1d2839f078e04ac40f81ba85171a1450b41bb88960bac07c8fd117560d9c5d1412b83762bec2fe8277044e04ac53481db051603f43d6428b94f6173c5e6412b844e2bec31f85ff01fa152c095843715c6053c14545ff91b627220edc5ff12820fcc0ed4a7b94aa062c0c48d3683b717fc0ed894094eb0a9451181cb1e95218e0d384ea86cf17441b38a8b10c50a2e2fe8a75051609f45b98a5f93e20aec4f248c3a0b63c6a2e9c5d316ca0da478d4863846e2c2a12bc3f304ad069e28181a68437007410d47ad924e1eb44618a7516e60fcc31a41a796fe0f4c0d3416b899623cc537816b10c5069e52f844b0c7e06a407e885b05c63b741d28277044e3c6c11881a703ba053c4ba8a7590ae224c5b988a494df2f1c265898e94d3173443583f30dbd297e24884cb07aa18fc4798a5f021e218c78d4a5f978e132c0d0898f1e35296e12681c682d3256c0b4896c91c7256c159896c91b7238c46d4a559afa38040c38d4094a703340658cbc943b03ac21b42a385460c024e4c96112da0aec437497d8a2e296c80b492f80460a8478d486d914228f415d8a0c853b0a748aa4865845e2e8a431c7fb1e763aba32ec64b0cb9218602a8a6a90b70e9413c4125824a21662e5892e8c7725f40ac455790da218c42c886110ca18ec42d43938726155c1f147339ce6357471f898b03161cca4ddc9bb084610746d149bf89b606ba471c8e3163526f64dd8e6d0842369a4ddcdad1ce2107c73f49a99b623a3c2108e86924b2e9c0b88924918f231c6b2442988ea10a246ccafd11b1262e7398e79083a39aa03ec1cb07d201f245ac1f71315214642883e8877b004c42883bc915f22bc45a495580be017402a42db9392255214fc7d305b60a7a457c8af1165238e0c4818b1a750a7e3fd829e91b32324471846f11b1268e6af80c71a35177e33885de8337066c5a9494b8cea1f22492cf4d174e13343c841a18396070c0d0486d90da249415d894a92871fec75748af87da0fcc457492987e229ba31ac6351252))) (q (q (ReplayFast.packedGroup 6 0x16c102897709461a240b48276840b296414f88a902e608945b588f304ee15f41d0873282d30184048c14f0609003e14f8a5902e62dac479800f12662d9c290407d846208cc25984d480bf154450b4047844e41b201dc047007625ac1bd8762808f011c474803b097a25aa01dc04711d2017443784a70076165c1f9896c807700ec4b6804711d2017c86e896080bf01f402f803b12da25744b8804711d2017443781ef162e25bc18582f280fb01f44b0804711d20174437803b12da0ad44a687ef045e21041c387fa80fb011c474803b21ba25b202fc07d008e23a401d896d21ba258436a87830e4e1dec386867d00ba21bc0f780230ff20abc4ad857b12de15dc299805f105a0cfc048865d0b96259c4ae906b217e0b0c1138a7481230da433e820506ca3c3c1198c1080bf0c2c16b895c8077011c474805d10de00ec15d805e80fb011c474805d10de253415a805f86ee258201dc16912ba011c474805d10de157c01d89670ba2017c5ec88e280bf011c474805d012100ee03e896f0b6a011c474805d0abe00ec0b4895d12e2011c474805d10de07bc84687770cea125c02f83790eea0ee44af416992e201f44b7804711d2017443781ef211a1dec3dc8965041605a21dcc97d21c50bce34c896484170cfc02388e900ba21bc0f785a312f22a7c2fd89610696257a0b4c04711d2168c54f90d312c101f602388e91272017e02388e900ba0bcc437404780460ee403e896f008e171c82e8168808f011c4b6805f10de257410582f385762582105c11b077201f44b7876d12d6011c4b6805f10de0fcc18e89710cd607ac24b813500461a1c28889670b7e4234638877b0eee0e0c38681691e12070c1528227217e2f741f4895f2146258a0b4c04700be05a203ec76d12d6011c4b6805f10de0fcc1dc807d17b6257203ec3b9008e25b402f886f057625843ba88e280bf0ee43b6896b0ff2017c03e820b12de0bcc1008bff17b6192c4ae84ff0ed10bce03e820b0772011c3b681350046155442a8227045e24aa105c3b9217a258402f80470eda25ac18e89710cd604d42aa82f312ba1bf408d820b15a2259c07e843d0e610ee6023896d129a0ee4023803b0f120804258c0b112a501f6023896d063a1db44b5802307da258c03e80b31d424292023c023008e2a1c4b743e9918618e437e8bdd12c1011e3b6859700de21bc2af896b063a25c433581eb092e008c27d8967023a16d4258877b0eee1d945eb8383008e25342e18317062225844ae8b2b0eea0de40e1895b12be438c2a483e912c5170e08e80470cd607ac258877b0eca2f5c3dc876f0b6a2e8420c86950f322d8c02284d92256039c35e4047808e0c648a5459780de25ac011859689f70c744b8876d12d613ec2e8895d155e259227dc5c300de1db44b580230b2e25843b6896b0baa01bc437855f063a25c433581eb026a12c415a877b129a0abc3dc895b05ae257449585e5212e13ec54f45978b2e260403e45c380460d8c34582050be60c744b8876d12d607ac4b286a312f10ee615b896084171db44b586d5108a1dec020870d04150c7618e886f176e258415a894d13920ee42bd896e87730c74304876d12d625945db89610daa1dec3dc886f00461fe456e82af12ce256c1b4884f0a66170c4a8823307711826437876d12d6008c1f985bd12d90c763b6806f12da259401188712072258415b894d063a155442a8227045e182218ec961026a0c7459686fc863b1db44b581eb00de25b433a84b112c20adc4a6867b00be1dec38680230aaa0da4058885505e6089c4ae811b217e319c18e896690e301bc4b6896b00460fb44b1807d016611a475089688f13256c4a68871055a25623b6c02306f62f943b1c96d12c2155415d82b710de0e144a643b986ca30420dbc5b50bf20ffc85c87630eca1db43c481b71f6501f64b58995077225a41dd87f9078a0f241e389650256003c4cb839f07d211f4844807d22aa21bc1f9896d206216f4765896f12e21a2c2fc8961109a29e419f833512bd265e6b38e8d132e11f4065886e932f0e846948e8b019215a44ac49958f661cd41f1886f016e0e7c1d0809b14c52606233854f0ff226044c2c3b920ca0e4c0d8498192d211a44b2497d8a8a256a4acc96d00de21ba3e2c05d1fda1f124a9c05d00aa036a4a7c1eb159604fa4a4c05d0f8b015406b41bd941e017403781bd13e117162e287c48e0712a417a81050aa9114688d890c876f143422884090e060eda495c8e912d62574857896e925319fc2458980924328141f68a0e923b124431b404980923d1c58049178c962522477c6710cea290a442ca0d203a28f2128c3d304a1182602e806f12da25bc4ae88e9120a25aa182c305132a1e7c44243a38c5618a41d144d1978e1344479860891d726ec4de48a980220b4445f42b193c2284c1588a448e8f1d1c507488b907e2f1c3c845558aaa25820acc06f02b11e9e02e806f0f4d191e5e08a1285eb0174037907483f70ac44ad8341139d05660118a07144e215415889d4815f0174037890f147a290c6308a0e80bb017456b80ae8243048447540af80ba07ec05785e102b10b6e168892a815f0174057424d80de191a057c44903f6093406d80ad015e23ba126c54703f63c2c17a888b06c6036c0578bff0c921214325903901ae2b7c5a3824d067e0dec041806f0792) (ReplayFast.packedGroup 6 0x74407d83d1014e0ff419f80b3016201bc01d80cf201204e455a84771109033e1e483d107fa0cfc10890c90162070c1ac81fb1fa203dc09c40ad8422432404e82df0396074407d83d1014e033c058818d015a02641e481fb050f3dcc58740ad813202c4067809d042243240e581d105be03ec1e880a7031a0cfc056805d00de020c01d83c903f618445b58f7320120a1c3a680af029e386c70e8deb1c1a221426e856d215a251a0fdc1c306b23f4414580f7896e10e407b418d9c2e346c6d3813b05e9029e0e581d101f60ff419f80ad0386020c81c8f0917fe140c1bd834b0c9619241e4874d08c60a2c09c80a71c2d04e601d80b300de020c3d38ab5020a10940ca86cf0ebd029e01d805d08a2029c0b1803b034a221a053c90113c60c44500409d85ca0844864810f03860dcc07880ef01fa02c40e5806f0106147404e80a700de2d8401d81fb13ee191c0b186372012119c4a58884814f38f472384a9083a0f44720409d80ba070c1b982112192043c01d83b90162072c077851d01e203f406780b3013a01bc04180a705aa0bd42548139081215bc4ee89ff06c2058c0c644099cae392420e84088273046c08e84150ade381409c8d00882b28bc76e89f085ab00ec02e806f168622cc5b083ed14ba3f8459087c105aa191c2298bd286671b843d28332872b0e54313892c8003000460d872c88130f4472943f58ad6031c21a43eb9352108c20f8e8887ab01bc3814049805201221cccf3f111a0e6448f438d8fea21f423888de870316e41524071805201c21b4c13b19350cd62588fa6807f15cc01f4077870201da092c53d0249079e0eb841a82e705cc19a402f83ce129c017421d83ca0872079c0f305dd0d8e21790be8663125c29f4133822204ca151c84b05450bae0fa8b5e852b19ac24c421586222dca0bdc72902f505961448520810311e433a81650bf2193c2b7862280f3058c334836105521f542b782950e3100fe2e38768802319fc175822b08863cf40088629010100467f081bf09161ea433f8f3d05d610e42218fe30a2e085401f807900210a8620e8cce802322fc00884150a96145c429822b042a008c4c1814f00762f3447585cf0bfe0fd423880c9113d00fe24587a904563c6c175848b04560e7c7f081c303821ea410a82810542004c01f823116fd0a867f081bf05410bae0cb88f2854300444548b6b117d097e4aa87008457255455141ab87aa1f120c2ca7b14aa35340c28d86834b00ec3cf8a2b08f228920d0c1a507aa06820ced06d09e2422203cc93f1e7e222c1eb4005800a0674669407180d2005406480711dc100161508dad1b6e01e469e83d31b7206ac6cf8973000a097a0d5c39f1b6501e66db8083018e010403c8dad01ae448a03cc579035601e4669826b1b6d06ae03c8cd300de06ac150887e835708ac03c8cd3054206aa115c07919a608ac150c0cd1b5906ae0378d8d0a4601e40d582a1045e08cc3e685dd153a1704355898e835701bc0d5893b205e2edc450889500760aa445342a19b1a01bc15087cd0f021772150c06f0c7e08d41b182610a6a0492149c36d112d08ae037887f04ee01e611580ab1a7a36dc03c8d7309b636b42bc81af078e3682115cdb700f244a20cec22b049206743c786931b6e0e846cf84e51b5a01e46b9824f066234f475983db04bf0f246d0422b9b6e0e846cf84e51b5a01e46b9825f0ae2093c4d680ab1a7906766db83a11b3e13946d6807907d635ca03cc225004608446db826f1b1a35dc03c8d7b05420a4c0308955033a1d0c4ee85790a6a404c54382df126e0baa03ccdb704de35dc2738d8d04922554030807906d236e426b856b170a243c3c787970f261c1437f879d1dca3684446829104560c2415f436984de23cc0078bb71e3501e60308d8d04de008c108857900f2145c49d8aeb029e0b2c49b419d9b1a36741b689d10d622aac4ee81231db1066646d803a829317e42358abc81ab072c0e181a2812f435c44740718e561a4c01483db01aa0e32018c1d700622fa40388149022501de107910c80e73e4c17f40718062026c03b807105c601cc2bf863f03ae152c0a383d3092a025c1d38b2500462aca04bc031013601c403981d70a96051c01cc27700a100c60eb8199033a18fc0878097002600e40188416825b04b417e43638d0617a2018c199021e067431f81d7012e00c20ebc40903ae0da41b18f1a8813198432843f9945a264452043f59a9210746a843e58d123ea20aac1f3089204440aa908f00ba18fc403429d87c60a741f243e9879e15e207bc41301ee133c8aa43df84ea01421e1cdfd1c86176c72341d792aa075a0fdc1fb16c10ee60ef81e312050d6e1af835b13c90eae35f897a86cb079423c84b88667161446a433190be0faa182cc8107f105260a6805d02910bce4aa87dc85d721cc53341bd80de06f214fc6810cfa2dfa105c5fb068a144a102cb6d07e907263258aa4833709cc02a4169803a440c5a8416781ce005c27286930eae10cc36c8b1508120eac46883de80bf059c17482d106661f6202dc27900a1003e00780231445003e4998369044a0a7c140800f0cb2193432a8f3b00be0a74169834f0c6616645b58521073207241758ba70336015c1e18f2e801f0a7c28b822512660da452c82a502e622a40e88b6b10b223cc007833f05ca0d34198834b01f6)) (q (ReplayFast.packedGroup 6 0x17418a823d88a600da0f6c03700ba01bc48188f7056e243a0e2c03700de06b424a80d9044e07145fd90af189907164d689f10d52290a0d6c03700ba015403781ac833b00dc02e83bc8173017402a89490a8e431449f403796fe15e45bf910f0e96443c01b819d09c613b40f681c507ae0d5411283cf07a602e43f388a7114a11d42d18d6d1bbe093c74a41c591a62dfa05cc2b5047900de0118b7f006e443c05c84ed05ee0f1c325868912ee0f9c290403796fe07b488783e50fee25dc01180370a2e164c14683d709da07143a58107053a00ea290c2cf1fe23b74039805516910bde2958b7e853b0d5487089b105ee0a72276cb1716fd07b65bf8023150e15e40f6831500aa3864678826b10fe0f4c4ba425b88ea174a0f6c4ed044a2dfc0118a87038a443c3a583e504b6268443f89b1135e26744d587e703da1a62276cb7f0af214d4887827111ce219a17bd0e106a90a16142824912722182142c249044905de1328177091e1354142902281a3148429f857901a22e8c76e82370f75034658b80230a7a40bc58b85210a561a2429f854905ae01bc533826122760c5c45682f701a101ce76e839d09da01ca17bc2d700de18fc17b88c10aea1da22a4c53f16ce232a29fcb17205e053a1f7c3ef0729148658b85208a7b2f9422545339cfa186473f4521a05e0c5211ac11d21e504b611a812c8a03423c1a68b94886714dc21944ff83fa412a27dc41b024510667c9803d0831139e0138892898322944498027114111ce65b80cb1a1d007e00f847289771abc5e444738be21b8c35d86db0eae1d3c39084731dad12e603481691792130489344b587761cda0dbd06905ed00ae01581b6896700ac42e44a980563baa252c02b0a01128e01586c6894300ac87144998056418224bc02b0d3d124601586d0888300ac3c5425580561e1a0f9c49103e6313a10bc2170e9907ce21781f304aa0d5c0b68ae3161e048a0f9c67d088230c202bc1f303462a3c0e580571ecd054e54781f302a6068c0e5805688d311a444f435591420ad44d54255885e0d545bf874b221d011e16a8224804f215c0f58311004e011c3bd84ad08ce09544538355007611b444f8603117909562db87d0808f16dc188811b0ce21b0c38687b9213a0be412a8041044e09dc43f40278b6e0c4408d867103d6225c24c8497008e1b0c38687b9051e04fc35282f9153e419c12a8027002e161c21184d90b5a40043d84047912e1264453877b0daa400c02344978622046c6058f8f129e0cfc3bd80fd092d12662db831103d61f4224bc70d03f5100e44985b710ae0c442ea81eb0046129c2018497008e15f433e89d2892f16dc42b831103d62edc4e94047894e228c78d8927008e241224ac9ab147a0adc50643af9ac215ac6b1402b875e00ac1e88814875f206c24a880b1002185c26e802b102a208c1e488030ad60eba015c49510161ff41cf83a510461ffc0158826892b0f4c3fe839f102a208c3ff8c550e5e1ce41e38759100506365708b0e80af017431f8057031910d603083a6885f255456b4419802610343e14159883205640378a27056e2692175c2eb1701056620c842f00ba01bc0ac822f144e10d4229c22b1de905661b58158886b27a4184890681e707d45d880f2886731ac191442f88320dac03784a88833281c78689d482cf07ac08e85b50cde4234638900d0ef61ddc01487b90e8204742da81eb18e21dbc337909b08321a54806858509ee005c0b38ee087af034444b41bb804606ea193cd7f1b0601c46c0407f9c3a384c0388e0a802301fc33f848b0976070c25a83271fae40240118f1b1d5e0e94008407f8cfe122c25d81c3064e402431f8fd70c6e18bc3f8834f0c0201fc2178f1a80ff0a34414807f07ad0c9e19385bc885f156475742a19a4e00141508cd0884b00ec0f181e1112d0fae1f589a9000a10746d740198f0a00643f6439b8a9e0e6a0ebc1d715610e8e0eb83a2883f075c4ab413383ae04ca079c1d701e500360eb800c85d7075c175441b83ae2c1220bc1d7157110560eb8b468647075c191400b83ae002a16ec1d705b910260eb84a4880b075c251439983ae12820a3c1d7028d09760eb825c871311e40f28b1f1e261dca16ac26f001d0a7615a82b7114e01bc522428f83d21d6a132c03b04a72ba432341df83be41fa0fdcecf0d4906360eb81f311f5060638c859b027316cc3eb40ad93821dec3dc85450efe1ddc23c84970cde0c4438885b70236241483390e31d5202b44a784e709ee17dc36b40f7871209da067cf6d033a2232059c8cd157e0fcc55d403fa112223414e40079b32364c0038d71007e331c3c28007007e09940598d9b198e35c42b486dd0d2e22ac261828e807f0e946ca40079b32364c01f80f71aea094c0598d9b0ad6135c5c2878f0f261bbc382879d000e2d346bc8d9100463cfc4468a5907420b441cc403f816615e46cd856b007e033a07bc0b30af2366c2b5803f1f5a033e5c18cc6807f364c0598d9b12aa331c01f8d7101ae060428383c91b2100fe4aa805d00de02cc6cd82251afa035c242856f037a283c4878317012a00fc52140b3879e08ac6cb8d930166331c1d08d8f00460f4c1e38d391b220f8c0658754816703341e983c7035200ec44d847108ee11ec44f88a1080a229a056c3611319029e04c80ad0422432404e82df0396) (ReplayFast.packedGroup 6 0xc1e383d307420e94116819d09d508b60bf81391c9a355471b84071ba2007413184b880070e841d28e4d027209a47268e4f1c7e38bc26b879b0f261e745a68e370f2a1d4c35a8347078a0f247258d55045a14b43d580cb0a0a000c35b83fa847b018411241db83b60414031422d9c7e38bc726900b1c9d07fe19985f0839b176c8384197824e174c11d418d851206320c5ca3d141e438452241539a960894710818b007604440a94139832e04e470a8579019608b20cbc1cd1c2a065c0ff8926845b0f4c6a541ff83fe33d41d0803f1bda4224703822d047a3892116c1391c4638542b4850913ba0aac805419783fe33d41d081cd02b6065c8448f1a832f385471181891c4a15a40ff8cf50742381c50d8197091a0f6c5138a450076383c23d822c827309140e68e231c2a008c2b888a3202615f45b386890cfa22841e38139114e00ec1e78e211fbe11ac44f42459c2a388c7128569039a15e4451423d87a607346a58e150196448c711422d878a38820ffc1cd1c2a07fc7128579015d07fe0ff8de1008238541e98d4b0192073411683a68477210c44d422d878e00f42788189042622841e7889b1c422c2c234418b830e062c04482e51bfd07fe1138041007107b62d885f50b36199c12a8b7a839b0bcc6a581cd07a638920e6ce231c2a15c44aa854705e6352c03781cd03e614a41e48a3d07a220fc4c98a26839b389c0378e231c2a15c452282f31a96185c1e88e2080c7018c31a41c59ede2e8c5d541a39762068a0dcc0a701b506b66d38e171cda346c73d87151cfd06ae68b83db1a19062646981970311067603080268313062424685ed06f623cc5df819d00b60e9c01c803d079e08e40ff8122833b0f3c0ce803503122efc4798bc7091a17b41bd81ff096e23e409181bf067a091a0cec18911e60dec4974189835611fa0c0c0611e5d050e3fa838d08f61a1209cca31112d049e1fc8a3b144903d60a882a481b3168c74740b98c2e3902057c56f170500360068244815b0924013409b887e24d2044c089198a0e946c2408d8492026a044c08d0af236246c180cd0ae2228c04685791b16362413580411b0615c406b809907a20f24513803b1b0e3604044847b0a0e14c46bf408d9b1209ac1e983c71a6e0c9c044c39f1b0900de0e683db0f1a1cba013c037004e0a14044863d1355022601b8027050a1a1c057855f004602244ce90bd1e122a14555849f179e21fc0e181f705860cfc1978eaf07e600ec4cf827b024d022601b8027050a24e447b811b006e009c1428bb715563adc1ae8037004e0a144d8893911ee07ac0578675094e00cc784803b040227040b18915068a21fc3bb84830186125a013c089004e21fc05c89ab03de02bc2af8c350cde2f3c01b8023009a1ddc389808d176e0de428189b1133e191401d835d0bf60d147e6856302c612642d78254811b02bc044802710fe02e44d5804d0ef61ee438687830eee0fcc0f7855f186a19bc5e78291133a0d7c2db80ad01ea23dc0468ea9212e42a4352811b0aca13d402180c5045a2b4412a84a309221bac192873e815b02bc044802710fe02e44d5804d0eee157c61a866f006e0ddc869850313620d2c4cf86450ac61282013c0af0abe02245e78291186a02e401b82b9114213e415c80ad11260c3c013808d06ee1ef428188a70efe270401d40ad8fc619bc5db83790a06229c44a8b6f0076058c4e085c905520c843bb859b0b42158c2b780d90941022605c80af006e017410083732072022465d80ad055a277c27c831913c220444ed833f06a20d2c01d89cf1066058c19084790b9215bc26e81810e75036609c8718815b01740578089197600dc1008f070c960dcc19f9039017220244d789ab133626c40f58351069600ec4cf80ad02c624543f285fb133a01e43bb81b9093102be04d80370cbe26b204dc03701360d2c01b82850286290c79580af13e2434c6398883148a00ec51e81e50ce22a0448740af806e0de404dc09b0076140c01b409b804605fc05780d902862f3c559809a81b303640a1c65f006d036605789ff01b2243c0a1868d006d050e01b81fd106a20c451e8f07053e25fc52240d9815e228c01b8285186a04d418c805512e902be03780af147a02e61bd8036815f01bc4ff8163006e25240419039148a0d1419040899e1a00de01b806f00ba0364126822b1866015414c829103da02240d68495015e283c4d68313017227fc5d2803b1f1a056205cc0b9175200ea05cc06f21c229141a78a72815f00dc0378c33052205640f680af056e0674044843d134e047433b803700de06b424a805d00aa30cc2f08ba900763e34573899f075a0c1a057c9a1006e017402a822b047a099c407408983da00dc0378c3300ba0c540d68495015e02e433a8bfb0ae202244909089009e0e0c35c8a08811300dc03781ad092a02e40f680d9044e2fec482805d00aa30cc0578ba90a8e0adc4ce808914ca29f205cc03700ba01540378c33175200ec0d6849503da07ac06c8227141e26b45218673017227c40a187e1042a1dec0c48f8e817300dc03781ad092a017418a805518662ea401d8a0f21c2291452189490106151c06c824d0532254c138823b051a02e4605859d0a3e119c3c88a36815f00dc03781ad03da30cc06c81c50476093c0578335051b01bc0df81f50e8e43145b0424f806e)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc32f81070271001632f816d000a15e41728b17044a0f3c29a818b015609241e383a500fe2a2429c818d002e04ec0bd8d6f1ab2356c2978a4e831b0e9469881ab072a111402b8923051505ee03780c90f9905b658b82250af20f3c29a818b015609241e383a500fe14e4358816d1aae340c71980711c7505b61d2806f0f9a053c222816d087e092c132824302f61464498418b80de18fc42c81310382049480c844a82ef0bfc167854c80ff354403f8cfa82e7249422f4167873209da0accdfd19d637ec6f48e03006e37e2029c14700a5054e0a38b06803f107400f409d813a00c20a3c04f05e90016172800480fb084c03e408183ca0202015c46f005505062b384b2821b16241db410790d60fbc2e640f395562c5c02f40f184e6009a071c4430311011e21c81888043011c013805f04f2010413980350042199432586490cfa1a0c34480612272299c417855f01fa0a2458380e3007603445d8814108ce0f0409340e3a06e053c18b8553103220744fb897f1425011e295805e8043009c02f828905ae008402387fb180e09e4139853901c605cc1328002808f0084013827900463abc013805f00420a94144823101e6145c16b8aeb029e0e9409c4021804e017c16b802301fa0a240188047001e08cc11880f1099e2bac0108eaf04f6041c0888b9d0076109432d807b082e14e40bb8af3148e28a40998a00820f017c29c805f0512133c575814f00462f94086810712ea08ea086c20703ad0086007802705ae198c071802081e3009c00782330f8e263c331802080bf3c6c07884cb178e017c02388f3131e0544010405f81e2132c78d802700460ba407789430ff629643f4823100bd03c60f9803b021a00c4078410d821a0634091410d9e36009c0118289021a198c4a18a59046203ce5ce807b028e09e2078cf1b004e008c1448047001e08cc11880f1021a198c5ce8943179a01ec14d8417079e24a413e886d15e611dc309829302a503c60138f1b001e08cc010829b024500860118225006200840788f1b037624bc4a18a51046605cc5e680f3079e182c09140f3807605ac132847b079e3802078c0230afa0a2429a8aeb05c60f1c018836700462f9429c80210c920cdc0788a672272139c09c83a512e903c6018804712ea229442184e7119100860188023044a0b8c14480f10a2a008478d892f0a76416c1198323029d008628a802305120344575814f04c224dc3a4802104de08dc7538177113103c6018822505c60a24078853502b103c601880230512014c78d81bb125e3ed4118905b128629440e580b50466020c0a780f102e600ec18489450bda281c23280f31416171423888b882b30d9c575814e826711ec38b40fb84f2009a079c43d0739034e2e6839507da1b7a058c1ed0db1024e03790bd1485020e52f889280a730e4487404f804e0e1401180271592020c02e80532072053c0f9803b009e08ac03782911dea243c51e811b11de2b9c0ac408380a6009c33d894504a23fb2029c0271ff2255402980830046009c56480a9045601bc12f8ba900763bd40c5408392aa3c34029805d01ae020c02789110b6e008c0138855044e2b240a78ba91206244c01d8ac507723c7439187250e1a1b3417c81b3032611ec483405380a6017412f890d12260a440ac8475004e42f448181f100de243c334804f00463f2413d8855046224cc4aa85470bc22ea406b803b158a020c55980130126242454d8f8f0906242c3bd81630eca240438483fd108d024e02e890d00de243c04984d30f4d024e01d84af0e3217ac3bc890101fa1b2c16880fb118a10344854053804e008c42a823101622b2449980f300a607d4099895505d5014e4aa8023004e2b2485e803b126602c47e48855046203cc02e854b00a6080c04981bf0076009c0118855046608ac13c82e509e6094c0a2405384ba079c02980d281e70a440ac802700462b24115895517521c0401d8105217a36a4049c06f147a283c52281bd21c1013e01380231592017402789f3217a024c4aa80f30e021b92079c023004e2b2402789f3217a279402e88ff0456165401d80f3151a0d3c4f18f8d13d103ce013895501e606fc13c8023004e2b244fa85950076013c4f990bd13ca024c1b6806f13e23f2413d8855046608c4115893302ce278c1ac8e990e31059e1488281050613cc53084d515ca0cb448b840f082227ac4f68a9b02b103ce4aa8f0a812725540118027159201bc4f8804f13e642f44f2867700ba23fc115809303e60c74546834f050e278c233824d039d024e0118027159227d449988550162013c4f990bd13ca01bc4f88231045638ac12f89ef1942438419f803b1702024c079404f9e1a255401180271592017447f911513ca01bc4f8866f10aa08c40588933070a059c4f582eb0076093c02741678046009c564838513de017447f89e503d2445403789f10cde204c40b80bf0492059c2b88ba90452093c01d41678cde1a540b38a3308421dba127c05d11fe093608289e8809f008c0138ac913de008c0138ac921c227d403789f110aa08cc7e48955049a426402789e707da328419f834113c60a0c4aa85470cad093603789f115a2253c1f6846d0a8e279c58e89ec848b19cc3378a0e845b199c3db8620833306a40cc400392aa0e94001822d044a011c0308af30bda048c3588a66845b) (ReplayFast.packedGroup 6 0x1b41708039033a0154028830120ba03ac095811880a300e401e8f070d0e1a2c5db8bc706e601b40ce805500b20b941a585030456056c291819b048e00ec0289069025901468428a01148e082c51f403980720142036c03d176e3c1c34584cb00da088c27f8121044a146a036c3bd00722edc01e8f070d1601b416a853b0a2a0ef401c803d1e0e1a2c343822b02b60e8405e811880db0ef401c8059176e00f4783868b178e1a1c115863f02b60bb41e383cf1616041c07c83ea807b17b45db81c303fa0ef401c803d023e0dc403684cb178e04a402c815b04e603344c78246819b0ef402c822b05ae033408c412d924e22da036c1fd077a00e401e812900b20704115863f20263ea40368273176a169208fc22b023d04a611582e50bda047e358812280db1a2c24e403d83fa0ef401c81c3038208ac0ad85230bda008c809812306e20d2c01e82ed023e01b48678eaf11520b7208fc22b124e0e8403f403d8026148c16a826f05be01b445d90ff05fa0fcc2014039976e056c2f683c707a60f3c01e80390d6100f606b82f111e600f401c8122807b07f431d403981ae0bc402d8039074e0b94278803d176e140c16f815716160a2c2e9811f020e132c1f584131dba1eb208fc03d0d1615f47638fa900e6169208cc927116e22ea083c879116e28a2080c61d038903a61ed83b081bb203c06383ae819b255431f83a1158e20ac16c84b50b9501b60098f1b176e140c1a5837b086e00ec41990ff041601b205ac56b0025024e13b8026811b168c2fc85b70459010602e814e802f10f42f640138082005c51e837b0026009c011805d0fd23c6c05a8b37045e0e1c5ea4013944e005c51e8041004e0dec50780931486155c4878317019a00ec30a8105148a02242a58b53103e085c0098b710b5e03b40468a2e819b024c5218017147a0104013837b141e0c5c0f480230aae07cc0fc8a450b46033446589ff031a17ec57a840b0b5e119c237905d151628dc28781710782068a066c017147a0104013837b0046194c324905d09263c6a049c017147a179c020c9f1002e28f41bd8a0f0126243c020830b088e290a020c017147a0dec04981471e36228c0208a2701ba03342458017147a01041bd8093028e228c78d890f144e03747b480cd81fa00ec00b8a3d06f6283c0118557148a1d1c23d8f1d0e4a1c7c3668713019a1bc40ca8a37018e12043078cf7219a0f044c38c3a81bb024c4878017147a0b1c01340cd8076291423d8a0f03c627fc1ac8aad22222c9a049c017147a0dec50789f1061204d4020803b144e0414044881f022603b409c844308721854517819f148a023646e81790f45010621788a313e201045218a270b6e005c51e837b141e0abc5e5890f061207a40f98a45011a05bc2d1877d02022bd43de87b502720d0c3b3870b06c610e4517404193e2005c51e8bcb121e0dec5078309088604e200bca27008203742ea80170d0e2aac0498f09127200cc19f88a303ba243c01d8511145e0474065c0cb018e0334898913e8197041434e813d01961b04365913e802f03745258a0f002e0db40138a27008203740118557121e0c244f88f8f0b8e2a2c3bd87770ef241743b286f90ed61b2c78d8b2d148a03a42cf85a7020e27fc7c6803b023e0b3408c87c4823f171c545830103a204a408c8efc820f27742e3831b075a44b41658115145e0bfc1138107023e10b432185bb025a28dc3078b5b119609ec01d8297036a1bda096c45908ae06d41068296823f0ff41ff8805146d041e32085f9085a28dc1fe880481d3008c01380dd141e005c18489f1165a291451380410b8e417478d8f8f0ef61d741b68b5d01d217cc2fd83fd13fe109c46583d481d33e3c3bc87af16ba19b42fd8a3713fe0b2c40240dd948603740838a0f01d2290c06e8107141e289c48781eb023e228c2429039067e2914557897913e217ec1bc89fe823f289c5218041121e07ac256877b0d86009c096811f13e104b65138a430082243c0f584ad01ba041c50788351062140c1bc8bb7007627fc80f8a4481d3289c02e90d31de2228c19f868103de29144bc85fb01d1041e1b580171e360c5c0a340dd9486289c013804f01ba0dac00b83170616243c4f8806102a21fa206ec041009e228c0f784ad0ef21ebc3bd870d0eca1b0c148808d004e283c15f87750df627c438280dd020e243c08fcb0317b5041e2db808d004e018486981fd1de20b9c19f8681145e2914384811f1fee076420084e90b160bea074c34b13fd005e00b8a27008311dc23a817b0075005e1b585571f1e302c013877b067e0634361801713e244b416586d3145e04b41178f1b028e0a343b880fd0e7a43142808746802f302c7c7877b031a0c6c3868765067e02340f8836b002e243c0a388a3055e010452180e9145e05b45138699148a18142c140e9a0d61c24074836280830cfc0aa87470c0a041a00bcf8f0ef61b0c09c870d004e0a3c00b8041148609dc11390bf087a28ba0c6c36b16c227fc0f983431489005e7c7877b0f721c3436186790236419c4e38bdb21522a7c4a78017019a09620bdc1f3148905b6253836b0d1e290c0b6890f1f1e302c3bd833f03e61b0c386803b123244b44f881df01fa07ea0b6c43f0271041e318867b07b901fe1e38acc800b01bc58b82250af20f1c5448005074e10d40c48fad1182)) (q (ReplayFast.packedGroup 6 0x176c064887b016500261e983cf11e6132c5df83c700a2249c0c48445008e038c3d483a5073e42ec5a0812306b2002416582e107e22f3415085cf006e050a028c3cf11e62efc49387a900aa15740e581ba8033285c1e983cf078e18fc493812b021e0142004c02705da08ac1e9803d078e092403f8b17151202b406f83cf034a35b474a8e5d1bbe39a426d801900123a3a06fc8f5142902b61e38a8910d101fe115807f124d00f6176822b05d218fc1e78189088a00f482a881f15222f9201bc0c91a9e350c6a280371a7d00f617683cf03120f1c00883a50f52011c22283d3177e132c47990bb015a044c076803c815b0044792834d0c960a8c42d8a6b0ea101de1e78b67031208ac31f83c70a720f4c584813901a20a2c7458e671ace37644df8e7280530e7c014406b94da0f82034cb03215d012e2ad8ac8809319dc1228a10802b02b4047801d002a009c0248b110c6d0126008808f015a007400a8c7303922c3c1028049016a012a024cc7303922c3c102891d0092012e45b827c809300c4171800f00260e7c00b8ff11dea03743e640178226207c50e844a802b005429c83cf15c608ac58781231f36017a00ac3d3078e005411583cf00920b8c02580e3002e251458b84cb11e6017c7a690bb10720a2c186404b801e08ac52388a7154e231c06380e6809301241d288b70bda291a024c3cf078e0a2405a83a7116e17b41ef803509e22b0c58584891315005602480151c7d0126722804b1c8500860348000803b023c056801d004201ac00a80771c890056721839f1c5a0e9467e83d31aa6005472383c309b22264024406b811e01ac06f822b01e5037e00e80e880d70074074808f045601ac09190d300bd01ae010808f003a02d411283a50c2209dc11383d3045603f429a852b0d62062c469866500d602e4212824b0486168c21440b9822203444ba88748043007404780211cee01de07480b91c8d00862f683c700ee0b8c0108289116e0f7c1d3803509e22c2c07c898b1451008603b82e307a608ac013805900c213ac45a802080ef0ba42f6800f07a608ac0c488b700d728fc514825b114900a61d083df006a13c47c983e7048d00761e7801d1cee023c01483cf009500a61e78bbb1d010076056808f005201dc30c83a5079e01ac74183d1078a359400e8e6480ef00a41d28cfd1c860f441e28d53003a38d2014c3cf1c8a0f3c01483c51cc500a61e78e81005213647424029873e0f3c72d83a51a3e3a041e88d63002a00646eb810700520b8c6fb402980d20054014837d01be05fc2438bc90d5e1a4c03b838f023e39ba06fc069103e037c737834500ee12ea083ce81026a3d2458c8e1a81bf083c40f81131cde037c2c6869a803300a400c84df02d204d406f8ee281d3186c29940e79a3a176c678408f811e0b9405ac85b004d023e056808f001e0e8473a8e5909ca374c45b8240811f0b9402d4035806a246a035cd1f047e33f202bc06720b22be2027c06f0025012e2bc80b4803f01bc02782b0801f255411e80231f5a08941d083a5003e003c0a98f1b0af22a1c4608a67027205dc88a400f9f5a0e94007802d8af21efc009401f8046404c00985ed003e003c3df401f8046404c1bd821101d60e1c4288118803b135c00a83f48037044402b4009874a0e7c0258107078e04a4025801d020e0f3c1e380090036344c2118cca8037138400d8423035e346a00dc4e1025900261e9801d195a012c270821f0db61cac08383cf078e002400f8069003633446678ccd1992113c074401b80d20dfc270821f0dc61aec36d872b0412006c0478cf7161a342468d8d2307b6039c76b81ff021a0ecc348806b0306175c2ec850b005a12a2047c187011d007e6898ccb003e3442004c3d3003a32b402584e1043e1b8c35a86bb020e0f3c1e381211a26332c23980088243138409081af1a0d048603483fd195a138410f86e10f4a1b8c35d86db0e56048467b8b0d19a2346c00d83db07660ec4263850b0a1a11642d5871d0bae1764220412189c20484096c1af1999048603481870435012e00e8107078e336c673806919ca0f3c6718cc308460f1c66d8cdd09b2335c2ed839f19b2139402588e509f9012e27283db0096052a00ec107079e0f1c1cf801d19ae339466c8cdd19b6339c67185db09b2139403483db09fa1e3c349872b07160ec4215844d089e2e9c66f401d873e041c1e783c7003a04846768cf919ee33bc67884e500d20f6c11086db0d261cac1c583b1085611342278ba719e50486083839f079e0f1c09081299a4206ac3d08d1682430074270821f0db61b8439587a50242342c6848d050bb601a45de84c3098a0ed4440846f0b51048600e84e1043e1b6c3958693039a34546978d1d00d20f6c1d983b109861134227838b1a4a047e2158ba6820f0f1c1e98cb9198232bc6588cb709c232fc1cf85db196a0f6c35081cc81d7004c87f88bb08060fcc15988fd17b62732066c01307da24842c787a6817b133c1dd8390812f025c31e8a24812f009c44d801307e600cc01d82b313aa2aac3ba833f06a60d2c4fd8a2b0bf6058c58f851307121c643bb8779104220944f485250a4e2be438986cb0f5e0cc409790c30a820b14264406d8b6e0c442ef405583121114221812280a302ec04b403d89a20d6201cc15b045618fc01e83731e0e192c32686870d16) (ReplayFast.packedGroup 6 0xddc0a88a6e8013009c06c803900120f4c04782230e62272c0254039804e17b400280ab0072017c11140d9804e17b40028061027200e403b814f05aa433a06bcebf0ef61c34338831102361a948888ad081ab0d8405084908007000c26040d3800603aa04bc003012d017e001805e81a3000c87f40cf800621b2066c0031175020e00180828193000c0b540bf800606ea00ac015109102f600a873c8063000c01840bb802a2e7205cc015111500be001802e816f000c10e40b380062dba058c015025502be0018878815b000c50c40ab8006048a053c003086d02760018be88133000c3e6409580061772048c0150f2101fe001857e80fb000c493407780063c6a03ac015036101ce00a817480e3000c13e406f80062f32031c00317cd017600a8f0e80b7000c3f1405980061f7a02ac0031135014600188a6809f000c450404b8006215a020c003112d00fe00188a4807b000c44940378006225201ac01509a9007e0018890803b000c44f40198006227200ac63f0007009c001803720a5000e21780190456000c2428035009e005402e806f151a008c06987c50f660f2c31b40038006006424280410069006600f8289004e25543748bb5003a2162001c5d50032007c11583d9004e092400a80031d32005405f8305097d007e00f8035004e255406b803d0b8e2a2c01f403d890a013c01e403f812a178a00fc485006a013c00f4019890a00d40278265007e006400f826d0da50066013848504ca00d402e805100aa006432c87b3029e012c165888d066d0156242805d158a013c12187c1062e01bc41e82650bfa195430787b307560ea47d787770ed6116a028c945090a09940288c6b0f662554067843080a32554267848f05a606fc7858454807f1214132805112aa1fcc23e803f079219545a7833a80a3013c242826500a20b2c00f4051804e1214132828912aa1f142a3848f0672147432a860d11ae2152027c04f045600dc7958211040600544aa806f00a21f141d385e101b6402404c84392192027400982db04ca3a62028c955073e01d2027c95504f203c4101833509de25542a384b1082a0c0c101895501ae1784204882a8037006c6808005000633f42b88012807b005402e806f019a0f3200fc01500ba01bc009801f0f4e1b941848920806f08ac01a8037002a255403782e5002636ac407813b028d00de1158955040206e43e2401f93de0fb44f3401d877610ea00ac01512aa03ea00ac015006a013c4aa822501ae0f4c4078da90276051c24280a709350056047801d002a121400f403588a6013a014c52501610026002822b0011008600b80128007005c0018cff0042390c01480af1ca900a600280088037148c00b801a804308ac037801b828a004a00cc33f04ca2b142a980a8802f00142bc400d8a821f5a002cb170032005c1e983cf0a720f1c29a806f0c7e0624002800d1fa2003c00182ef0d6209947ef8e9d02e6181c1cb4017962e005c00cc3a511a600360068004802f0f3c1e3853500de18fc0c485ed000a3f44006800f0032023c176802700b204044c44005804e00141d2824900b2003c0308076801b0f3c1e38fd100de18fc5b38fdf0782118c58488bf004e06fc46083d30a720f1c037802915162cac1cf835904ca056444c87cc800b09dc00b83d3079e006c29c84bd05164374014843f089204d41cf83c7049214d40378b6704f204940cb800d006a00146af8e610042346a01ac07d08a900362e98f6f05c606b43e6800c80530f4c1e785390a6a01bc31f81890bda0e9c014827709e209e400b803909aa088c79782e5091e065a014cb67074e0f3c037863f07360f0420c8276802f0f3c0558b670a7201bc00b902f01a204e4014834d078e3f7c0cb4029815603444ba8277044e2d9c12485350a7201bc31f8e9d0352216405c83c7073e3f7c46c800c802f02ac32f8029006a230412485350a7201bc1e3839f1512005c0c58199029e25d40c2800d116221dc23a8862806b01bc4e58261027100a632f8279015609dc5b385350a7201bc16f8029074e272c01a8139078e08e443585ef00e500a629c865f0a6a0e7c19f8b4902620242006c02919ed0016004865f00120e7c5448019000a2c5c1f4800f001a0d647e8828b006e34bc67b85db10d100de004839f003208941f4824907a600a40048535044a2c5c1f4818b001e0f4c2e987cc8053382470880711a99006605a80f10012003431f85ed03120f3c01a805b16ce0e845848a89142a0fe413f80d910d1003629c80098046002429b83c70c7e00340078225006e0f9c05d83930e6a02dc26a81cb03860b640b3400d80120f1c008800d07420f8c493400d801214dc31f8a7700320f3c1e38011007a0ba4314862b08360e8c1ab834f1306107c59d8029074e2d241f1814d00a213bc13c800c80a309d452d403d8c7e0064077812b006f00240088926803300241e3801100321cd4493401985da00241e783d3078e00440e580d51f8603e400c83a1074a0f8c1f58256803314dc31f86ab003213342c8843309f50066355863f09aa0e4c12b806303b6022400c8279115e0c4c0e3401983862bc2004c8f3079e0f4c00480190312111407187a9024600dc06a81ba806f0b94170803c80130f4c1e7853b142e0f1c31f8009130a250405e83e303120e8414585ed02723a2c7478d671a52))) (q (q (ReplayFast.packedGroup 6 0x28244fb83f3018a16fc57785fb09421d1418f8f628063009c0108015000a0b8c1728031001e0dd455583730c9619240df81c106020ce400b8003034e06dc02380dc802b0dec2218027004211141d2801500c100d60138021088611141d28015006a403c0304035804e0084008803b06f60b5c01a803d00a600e400e80550b460752003c5a3000d00960608497026e0384012400d88f2149c006806b00d20e22015c1630cd20fcc23c802a80e300840028ef480df0e7c844402b805603fc3f5406d84e6003c13b40698b6616c43eb40659e461de43d786cb0eee1c4c0f786750bf61dcc54b8aad0e322c9c1a287db1e6a021c0728af9058a1bd437986bb0f4a04242d58045808a42ba015cf230ef21b2c0f7802b02062ab2006c7130cea1dcc2fd8b27152e12841a287190c3e3cd42c3800c808b16dc1af8f230ef21ebc3bd87b90e1a1b0c3bb867506221a944e3912f00da419c2c380e5008a13dc54c86ed0dd61aec3d28707021616b41648141152d00b61d280090059018677a8041829e0b5c0214019874a0062011c021003e0fcc4ed4019802a008440780010046009c77a8279006236a409d801d0096140c159807f013a250c47e401580360054002837b004e0084021801d007200f413b822f07a6089c054909900aa25d485385b700320104387870b03d21d9c36287b5178642e42108ea8802f005c069405f802e025a02ec017019d015e00b80cc803b005c00e4055802e020a029c0170191012600b88e2808f005c03e403d802e01c201cc01700dd004e00985ec800f199c2da8235000e1f2c60787610ac2074a015c4791e461de43d786cb0eee1c4c3c183f30cd60d7454b8b2702c61dcc2fd8719010a18842c3811701aa125c04f8056802700e400b802b06ae00ec1a783530892001419f8b2d050e119c0378013005e00f425586750ef21e0c3658727008e0dbc04183090039011e48189f7020a3e1a01eca0d121a1b945be4039889210f458b80af0cf600140158353162e29fc009835700760d3c19f8b2d050e119c45c867700720fcc48686e50b0100e600280951de900d62af80488057006c546401d8002014a00dc0e3000900560238004800f199c0154001804e00d40118015070208c41198a4b049204d403080090446060413c811105ca00c405d90d309e6019400d82651ee2213c0038013000234b200dc02704923554000801a802b005c01a8027004600544708eae802b11140098a4b006a009c16b8291049200140308a2102a208c400e839f21123bd46d4880f015a005406e803f007a0da418582bd0d4d005601a80231566005403f4035804e4564021837b004e437400980d106ee029c778866521a60154030805d0076002c4e084790ef21b2c35682e5006a2ce43b9811500710176281804280ab07f4021c01700ed00e60b1835d08f201e43ea80c3003d00d61608036803b044420b807b01da01cc05e817c801707940f0804e800f2d2c6a54005800a004c01c800b000e0aec00e81f3007602dc01a8043176e014a021c005002607cc01d847707e619d430882bb004e04145db8077103a206402a869d008a031c02187c902c2058c0af86910e360d240654055823a046c504886513c900d65db8a0c803b001400980070566002c01c80090a46007401a812700aa112c055833f00ba03444ec89e103de052202ec00509962f1c3e38013004e148c43287d3044e01745208a3f146a114404689ee80bb01340f7877b0d86017402f806913da05244fa405f94720524523405d922605244854055800a132c5e380270f8e004c15d843d04ee0154537822f1f6a070c78480cf005e03245048a050106282c1ad85430b7e0a5202ac00500260acc291807701a227644f08aab03de0cfc0a44035800a2f1c26580350a2a002403a8055087a0f3c85d4055800a2f1c2658035077e004c00382b3001602ac02a80050a4601dc1a5883280ab00145e384cb006a145453781cb079e02e200ec3a50011001e00483a5009e002c02581eb000a004c33a80390046009c02a803b020a11dc7ba87790d960174003833f0102222400e4007800a31cc02f800700820db404440818c060cfc315862d032203dc0ae809108c21454202803480bb00e400480050026013c33a800b009607ac02a803b1eea1de43d785230a7623cc02885150f9e00dc02e801d16b62e441fb833f1ede189421e803e80bb00e400480050026013c33a8f750eee1dac005804b020a2ccc0408019067e10f40554055800a148c0f9853b11e601441df801d02920cfc441805f034202fa005c039000a004c01380090a46112421f8061001600fc02780190cde16d402e8bc7099614ec02885a300aa0efc478801c80ab148c01d805506ca0cfc869405d800a004c01f866f03e600ec7ba877b0e1a0ddc0138023000a01dc04d851701ea04941138083013242fa005c02700c2002421f8039000a004c15d808f00ee033c504804d0ef61d94005809b00ba08cc13b405d800a004c15d805d00aa0f3c5d6808315a61c2450583fd0782117204dc00500ee054405f4055800a015403b400b889200145e384cb0a7623cc347800b20b6026a047c00500260acc01380610a46434c7788681178e132c281834b106601560a8898e80730014009802700de02bc02a8a25012e0acc51489d50eea27a45ed890700c2) (ReplayFast.packedGroup 5 0xf400380210a0600ec0048015000a04e422883f3163e002c3bd87770b4621343dc8c931d26190400b400d8042001c0048bb7001a00465208913148e0fcc015400d800e0024281803b001a0dcc0df8039007a015c02a827b00fe00bc00880530082005400c87190045005600d83451401003600382490012140c01d833f0696006c01c803d002a243400688cf120100560038021003e140c01d8009003600540078035044e008c1f98b1f215e002c3bb89e3102e204c012893c804727bc0c78a248017008423c800b11fe0194480400b804211e402289e3102e204c0114009800e007c281803b00162edc55586c90696002448989f514060d7c08d81630042290402682b30eee125c0518031143d0026003801f0d923c240e18aab06960cfc34385030076002c5db85110012017c0d28c6b007200b413d8041020a426409980cb13f901064868719120100e6159802080572f6c159803d13e9007e00280b5003d0036003802106a200ec1a5890d120223fc00683f308f2019200fc01f0041006e01088371076280451f802b122100664fe890101ae278a004c007006600ec023801118d602740584007804e0004010800700123bd402085ed000f008400c8039000d006603880410886006c1d280210086012404a86e507e6006406e403580da009a006c2910019001e01a800680af069c0034055952a001a029c4f3000d012616b800680870a44021403d8eea001a01cc29100c5007e00f86e6806341a4003402f8466001a016ceaf000d007e0138219005a09e2009c0a1014a022a008c01100420e9400287be8023008402383f3002604d4008800c80270084002890d144a04146d480150f7d004603789ca801b0004010804b0566001e006803d000e0d2c795400d80722744003834b00722744555803113b5001e00388fd1272001c47e800d005e1a344ed400d86ee23f2003c00713c2003400889da801b0124253801313c2001e003801f13b607dc784800c803f00ec4e780070042276c1a28811101a00ac00f4007804218f44ef8eb913aa275c00382a713b100e601c8020809300c401ec02113a200e615d801e804b11dc0f7835d02c623b47c28085010e0092018cbb7005f2784006c01f0086140c006804880470d14015400d801a010a00bc5630ad61292006c1ef0c22129c013800100ae008447e80171022008c3f283790eee1de44e788330d961ebc006401d83de07ac0254015804e216c000800f0126089c00a82e305ca03f40108027006201740178043003a19d416b823106b6015408d8215007a2514009843d0072059402990f508ea1dec3bb86c30e1a04f409f8309012a)) (q (ReplayFast.packedGroup 3 0x1a000c001004e001c01080050012000c01e854506c2012c027803f003a19d402c805b0a062edc1bc803b00a200dc05987e508f217ec0b182a90b921ddc3bc82550906149c36585af0b66175c55684990052040c35780128013001c555833f006600ec34385d5000a013c5ee8bb7006e01442fd86b7055213740108005009e00742fd847902c6012c33a89c109061adc3bb87790e261b2c194832b155a1bdc03381030d65001600080270042001c0048bb70022001c0068503000a0dcc0df8039007a015c02a827b00fe00bc0298007003e140c01d8009002a003c09c8a6308a21c6400c4005800e003419f834b0072) (ReplayFast.packedGroup 0 0x106f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28545 : (runProg 6 (evenMask 217) (s28545,get4 s28545 0) p28545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h88 h90 h92 h98 h100 h102 h104 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4170,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R (R Z5361 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2087,(R (R Z6473 u44 44) u92 92),Z2087,Z2087⟩,⟨(R u127 Z3152 127),(R Z7639 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z244,Z4769,Z244,Z244⟩,⟨Z1063,Z5748,Z1063,Z1063⟩,⟨(R u102 Z2376 102),(R Z6664 u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3294 127),(R (R Z7830 u104 104) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z463,(R (R Z4940 u22 22) u86 86),Z463,Z463⟩,⟨(R Z1390 u92 92),(R Z6002 u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2673 u36 36),Z6837,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3553⟩,⟨⟨Z676,Z5168,Z676,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6172,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,(R Z7110 u92 92),Z2912,Z2912⟩,Z3763⟩⟩,⟨⟨⟨Z88,(R (R (R Z4285 u22 22) u86 86) u106 106),Z88,Z88⟩,⟨(R Z888 u26 26),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2146,(R Z6574 u104 104),Z2146,Z2146⟩,⟨Z3200,(R (R Z7678 u44 44) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4795 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z5829,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6702 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3326⟩,⟨⟨(R u79 Z539 79),Z5008,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1454,Z6034,Z1454,Z1454⟩,⟨Z2750,(R (R Z6868 u104 104) u122 122),Z2750,Z2750⟩,Z3615⟩,⟨⟨Z718,(R (R Z5197 u22 22) u86 86),Z718,Z718⟩,⟨(R u100 (R u98 Z1848 98) 100),(R Z6224 u116 116),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2976,(R Z7151 u122 122),Z2976,Z2976⟩,Z3816⟩⟩,⟨⟨⟨Z141,(R Z4486 u106 106),Z141,Z141⟩,⟨Z965,(R (R Z5414 u22 22) u86 86),Z965,Z965⟩,⟨Z2278,(R Z6603 u104 104),Z2278,Z2278⟩,⟨(R u63 Z3237 63),(R Z7714 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z354,Z4880,Z354,Z354⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5851 u106 106),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u49 Z2510 49),(R Z6730 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3433⟩,⟨⟨(R Z589 u44 44),Z5050,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1503,(R Z6075 u104 104),Z1503,Z1503⟩,⟨(R u63 Z2811 63),(R Z6971 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3680⟩,⟨⟨(R u79 Z743 79),(R Z5297 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1906 102),(R Z6274 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3045 127),(R Z7185 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4744 u106 106),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z984,Z5659,Z984,Z984⟩,⟨Z2344,(R Z6638 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R Z7799 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4899,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1320 90),Z5954,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2550 49),(R Z6759 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3493⟩,⟨⟨(R u15 Z620 15),(R (R Z5077 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6124 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2860,(R (R Z7019 u104 104) u116 116),Z2860,Z2860⟩,Z3716⟩,⟨⟨(R u15 Z760 15),(R (R Z5326 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,Z6336,Z2002,Z2002⟩,⟨(R Z3095 u44 44),(R (R Z7338 u44 44) u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4191 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5367 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2108,(R Z6486 u92 92),Z2108,Z2108⟩,⟨(R u127 Z3163 127),(R Z7656 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4778,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1071 u86 86),(R Z5817 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2384,(R Z6676 u44 44),Z2384,Z2384⟩,⟨(R u127 Z3298 127),(R (R Z7836 u44 44) u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4946 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,(R Z6011 u44 44),Z1400,Z1400⟩,⟨(R u49 Z2707 49),Z6852,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3561⟩,⟨⟨Z690,(R Z5173 u106 106),Z690,Z690⟩,⟨Z1785,(R Z6188 u92 92),Z1785,Z1785⟩,⟨(R u49 Z2929 49),(R (R Z7115 u92 92) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4294 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z935,(R (R (R Z5401 u22 22) u86 86) u106 106),Z935,Z935⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6583 u44 44),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3212,(R (R Z7684 u92 92) u122 122),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z318 15),Z4827,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1187 24),Z5835,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2475 u44 44),(R Z6711 u122 122),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3355⟩,⟨⟨(R u79 Z550 79),Z5032,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z6042,Z1470,Z1470⟩,⟨(R Z2774 u38 38),(R Z6874 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3620⟩,⟨⟨Z722,(R (R Z5203 u22 22) u86 86),Z722,Z722⟩,⟨Z1871,Z6234,Z1871,Z1871⟩,⟨(R Z2987 u26 26),(R (R Z7155 u104 104) u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3830⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4634,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z970,Z5485,Z970,Z970⟩,⟨(R u100 Z2288 100),(R Z6612 u44 44),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3248 127),Z7721,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z366,(R Z4885 u106 106),Z366,Z366⟩,⟨(R Z1260 u26 26),Z5855,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2524 49),Z6739,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨Z595,Z5054,Z595,Z595⟩,⟨(R (R Z1522 u22 22) u26 26),Z6088,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 Z2826 63),(R Z6976 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3688⟩,⟨⟨(R u79 Z747 79),Z5309,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6282 u116 116),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u127 Z3056 127),(R (R Z7235 u92 92) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4748,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z988 24),Z5704,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2349,(R (R Z6643 u104 104) u116 116),Z2349,Z2349⟩,⟨(R u63 Z3266 63),(R Z7814 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4905 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z5962,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u49 Z2610 49),(R Z6776 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3500⟩,⟨⟨Z643,(R (R Z5083 u22 22) u86 86),Z643,Z643⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6140,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2871,(R (R Z7028 u44 44) u116 116),Z2871,Z2871⟩,Z3724⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2028 u104 104),Z6344,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z7423 u92 92),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4255 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5371 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2128,Z6512,Z2128,Z2128⟩,⟨Z3177,(R Z7663 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4784 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1129,(R Z5821 u106 106),Z1129,Z1129⟩,⟨(R u102 Z2394 102),(R Z6684 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3317,(R (R Z7846 u44 44) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4950 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1404,(R Z6018 u116 116),Z1404,Z1404⟩,⟨(R u113 Z2727 113),Z6857,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3579⟩,⟨⟨Z694,Z5183,Z694,Z694⟩,⟨(R u100 Z1796 100),Z6202,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2953 113),Z7120,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4301 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z949,(R (R Z5406 u22 22) u86 86),Z949,Z949⟩,⟨Z2217,(R Z6590 u116 116),Z2217,Z2217⟩,⟨(R Z3225 u122 122),(R Z7702 u116 116),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4852 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1191 24),(R Z5843 u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2479 u44 44),(R Z6719 u92 92),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3373⟩,⟨⟨(R u79 Z557 79),(R Z5037 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z6056 u92 92),Z1482,Z1482⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6880 u122 122),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3649⟩,⟨⟨(R u15 Z730 15),(R (R Z5207 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),(R Z6248 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3019 63),(R Z7163 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3848⟩⟩,⟨⟨⟨Z172,Z4710,Z172,Z172⟩,⟨(R u24 Z976 24),Z5596,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2312,Z6622,Z2312,Z2312⟩,⟨(R u127 Z3252 127),(R (R Z7726 u44 44) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z390,Z4889,Z390,Z390⟩,⟨(R u90 Z1267 90),Z5863,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2536 113),Z6744,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3460⟩,⟨⟨(R Z612 u92 92),Z5061,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u90 Z1538 90),Z6096,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 Z2841 127),(R (R Z6981 u92 92) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3692⟩,⟨⟨(R u79 Z751 79),(R (R Z5316 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z6292 u122 122),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u127 Z3063 127),(R Z7243 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5729,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2355,(R Z6648 u104 104),Z2355,Z2355⟩,⟨(R u63 Z3270 63),(R (R Z7822 u104 104) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4917,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5970,Z1349,Z1349⟩,⟨(R u113 Z2636 113),(R (R Z6822 u92 92) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3521⟩,⟨⟨(R u79 Z648 79),(R (R Z5087 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1648,(R Z6151 u44 44),Z1648,Z1648⟩,⟨(R u24 Z2878 24),Z7042,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3745⟩,⟨⟨(R u15 Z768 15),(R (R Z5349 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2040,Z6436,Z2040,Z2040⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z7470 u104 104),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,(R (R Z4058 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4269 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R Z5393 u22 22) u86 86),Z864,Z864⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6532 u122 122),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3195,(R (R (R Z7670 u92 92) u104 104) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4791 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1167,Z5825,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6691 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3321⟩,⟨⟨(R u15 Z517 15),Z4987,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1414,Z6024,Z1414,Z1414⟩,⟨(R u113 Z2738 113),(R (R Z6864 u44 44) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3596⟩,⟨⟨Z702,Z5189,Z702,Z702⟩,⟨(R u100 Z1800 100),(R Z6215 u44 44),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2961 u122 122),(R Z7125 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4306 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R (R Z5410 u22 22) u86 86),Z960,Z960⟩,⟨(R u100 Z2273 100),Z6596,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3229 u122 122),(R Z7709 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4876 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1201 24),(R Z5847 u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2503,(R Z6724 u104 104),Z2503,Z2503⟩,Z3417⟩,⟨⟨Z573,Z5043,Z573,Z573⟩,⟨Z1496,Z6068,Z1496,Z1496⟩,⟨(R u102 Z2793 102),Z6890,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3665⟩,⟨⟨(R u15 Z735 15),Z5288,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),Z6262,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3031 63),(R Z7172 u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4738,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z980,Z5630,Z980,Z980⟩,⟨Z2318,(R Z6630 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R (R Z7777 u44 44) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4894,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1277,Z5870,Z1277,Z1277⟩,⟨(R u49 Z2543 49),Z6755,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨(R Z616 u92 92),Z5069,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1550 u86 86),Z6106,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 Z2850 127),(R Z7008 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3701⟩,⟨⟨(R u79 Z755 79),(R (R Z5322 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R Z6322 u104 104),Z1977,Z1977⟩,⟨Z3084,(R Z7283 u44 44),Z3084,Z3084⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z5738,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2364,(R Z6655 u44 44),Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R (R (R Z7826 u44 44) u104 104) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4932,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,Z5996,Z1366,Z1366⟩,⟨Z2665,(R (R Z6826 u92 92) u116 116),Z2665,Z2665⟩,Z3536⟩,⟨⟨(R u79 Z659 79),Z5143,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1656 u88 88),(R Z6160 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7071,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3759⟩,⟨⟨(R u79 Z788 79),(R (R Z5355 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6460 u92 92),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3127 63),(R Z7634 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4186,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R (R Z5362 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2102,(R (R Z6474 u44 44) u92 92),Z2102,Z2102⟩,⟨(R u127 Z3153 127),(R (R Z7640 u92 92) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z247,Z4773,Z247,Z247⟩,⟨Z1064,Z5749,Z1064,Z1064⟩,⟨Z2377,Z6668,Z2377,Z2377⟩,⟨(R u127 Z3295 127),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z470,(R (R Z4941 u22 22) u86 86),Z470,Z470⟩,⟨(R Z1392 u92 92),(R Z6003 u104 104),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2700,(R Z6838 u122 122),Z2700,Z2700⟩,Z3555⟩,⟨⟨Z682,Z5169,Z682,Z682⟩,⟨Z1765,Z6174,Z1765,Z1765⟩,⟨(R u49 Z2917 49),(R (R Z7111 u92 92) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5398 u22 22) u86 86) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2155,(R Z6575 u104 104),Z2155,Z2155⟩,⟨Z3201,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4796 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z5831,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6704 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3351⟩,⟨⟨(R u79 Z543 79),Z5009,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1465,Z6036,Z1465,Z1465⟩,⟨Z2753,Z6870,Z2753,Z2753⟩,Z3616⟩,⟨⟨Z719,(R (R Z5200 u22 22) u86 86),Z719,Z719⟩,⟨(R u100 Z1853 100),Z6226,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2977,(R Z7152 u104 104),Z2977,Z2977⟩,Z3817⟩⟩,⟨⟨⟨Z146,Z4494,Z146,Z146⟩,⟨Z966,(R (R Z5415 u22 22) u86 86),Z966,Z966⟩,⟨(R u100 Z2285 100),(R Z6604 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3241 63),(R (R Z7715 u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4881,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1235,(R Z5852 u106 106),Z1235,Z1235⟩,⟨(R u49 Z2514 49),Z6731,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3434⟩,⟨⟨(R Z590 u44 44),Z5051,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1504,Z6080,Z1504,Z1504⟩,⟨(R u63 Z2814 63),(R Z6973 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3683⟩,⟨⟨(R u79 Z744 79),Z5299,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1923 u97 97),(R Z6276 u44 44),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z3049 127),Z7191,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3868⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4745,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z985,Z5661,Z985,Z985⟩,⟨Z2345,(R Z6639 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z7801 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4900,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1322 90),Z5955,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2594,Z6760,Z2594,Z2594⟩,Z3495⟩,⟨⟨(R u15 Z621 15),(R (R Z5080 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6128,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u24 Z2863 24),(R Z7020 u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3718⟩,⟨⟨(R u15 Z761 15),(R (R Z5340 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2024 u104 104),(R Z6338 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3096 u44 44),(R (R Z7340 u92 92) u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z3987 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4194,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5368 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R Z6488 u92 92),Z2121,Z2121⟩,⟨(R u127 Z3164 127),(R (R Z7659 u92 92) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4779,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1072 u86 86),(R Z5818 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z2388 102),(R (R Z6679 u44 44) u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3299 127),(R (R Z7843 u44 44) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4947 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1401,(R Z6012 u44 44),Z1401,Z1401⟩,⟨(R u49 Z2712 49),(R Z6853 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3572⟩,⟨⟨Z691,(R Z5174 u106 106),Z691,Z691⟩,⟨(R Z1786 u36 36),Z6198,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2930 49),(R Z7116 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4297 u22 22) u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z939,(R (R (R Z5402 u22 22) u86 86) u106 106),Z939,Z939⟩,⟨Z2189,(R Z6584 u44 44),Z2189,Z2189⟩,⟨Z3218,(R (R Z7685 u92 92) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z320 15),Z4835,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1188 24),(R Z5838 u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2476 u44 44),(R Z6712 u122 122),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3357⟩,⟨⟨(R u79 Z551 79),Z5033,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z6044,Z1471,Z1471⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6875 u44 44) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3642⟩,⟨⟨Z723,(R (R Z5204 u22 22) u86 86),Z723,Z723⟩,⟨Z1885,Z6242,Z1885,Z1885⟩,⟨(R Z2989 u26 26),(R Z7156 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3843⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4637,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z971 24),Z5495,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2291 u106 106),Z6616,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3249 127),(R Z7723 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4886 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1262 90),Z5856,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2530 113),Z6740,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨Z602,Z5055,Z602,Z602⟩,⟨(R u90 Z1527 90),(R Z6090 u116 116),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 Z2834 127),(R (R Z6977 u44 44) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3689⟩,⟨⟨(R u79 Z748 79),Z5310,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1959 102),Z6286,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3057 127),Z7239,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4749,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z989 24),Z5707,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2351,(R (R Z6644 u104 104) u116 116),Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R (R Z7818 u44 44) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4909,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z5964,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u113 Z2633 113),(R Z6818 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3503⟩,⟨⟨(R u79 Z645 79),(R (R Z5084 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R Z6142 u104 104),Z1606,Z1606⟩,⟨(R u24 Z2872 24),(R (R Z7030 u44 44) u122 122),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3733⟩,⟨⟨(R u15 Z765 15),(R (R Z5346 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2029,(R Z6348 u122 122),Z2029,Z2029⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z7427 u92 92) u104 104),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4261 u22 22) u86 86),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5372 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6520,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3182,(R (R Z7666 u92 92) u122 122),Z3182,Z3182⟩⟩,⟨⟨Z275,(R (R Z4786 u22 22) u86 86),Z275,Z275⟩,⟨(R u24 Z1130 24),(R Z5822 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2397 u106 106),(R (R Z6685 u44 44) u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3318,(R (R Z7848 u44 44) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R Z4951 u22 22) u86 86),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨Z1411,(R Z6020 u116 116),Z1411,Z1411⟩,⟨(R u113 Z2731 113),Z6859,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3589⟩,⟨⟨Z695,Z5184,Z695,Z695⟩,⟨(R u100 Z1797 100),Z6204,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2955 113),(R Z7121 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4302 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z950,(R (R Z5407 u22 22) u86 86),Z950,Z950⟩,⟨Z2238,(R Z6592 u116 116),Z2238,Z2238⟩,⟨(R Z3226 u122 122),(R Z7704 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4855,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1192 24),(R Z5844 u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2492,Z6720,Z2492,Z2492⟩,Z3375⟩,⟨⟨Z562,(R Z5038 u106 106),Z562,Z562⟩,⟨Z1491,Z6060,Z1491,Z1491⟩,⟨Z2781,(R Z6881 u116 116),Z2781,Z2781⟩,Z3651⟩,⟨⟨(R u15 Z731 15),Z5243,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z6250,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3023 63),(R (R Z7166 u44 44) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3854⟩⟩,⟨⟨⟨Z173,Z4714,Z173,Z173⟩,⟨(R u24 Z977 24),Z5600,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2313,Z6624,Z2313,Z2313⟩,⟨(R u127 Z3253 127),Z7728,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4890,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1268 90),Z5864,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2538 113),(R Z6747 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3462⟩,⟨⟨Z613,(R Z5066 u106 106),Z613,Z613⟩,⟨(R u90 Z1539 90),(R Z6099 u122 122),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 Z2846 127),(R Z6985 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3694⟩,⟨⟨(R u79 Z752 79),(R (R Z5319 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z6302 u92 92),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z3068,(R (R Z7273 u44 44) u104 104),Z3068,Z3068⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4761 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z5730,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2358,(R (R Z6650 u104 104) u122 122),Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R (R Z7823 u44 44) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4918,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,(R Z5984 u92 92),Z1362,Z1362⟩,⟨(R Z2645 u116 116),(R Z6823 u92 92),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3522⟩,⟨⟨(R u79 Z656 79),Z5134,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6152 u44 44),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2880,(R Z7052 u122 122),Z2880,Z2880⟩,Z3746⟩,⟨⟨(R u79 Z785 79),(R (R Z5350 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2050,(R Z6440 u116 116),Z2050,Z2050⟩,⟨Z3124,(R (R Z7573 u44 44) u92 92),Z3124,Z3124⟩,(R (R Z4059 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4270 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5394 u22 22) u86 86),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2135 u97 97),Z6570,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3196,(R (R Z7671 u92 92) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R (R Z4792 u22 22) u86 86) u106 106),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1168,Z5826,Z1168,Z1168⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6692 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3323⟩,⟨⟨(R u15 Z518 15),Z4988,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R Z6027 u122 122),Z1447,Z1447⟩,⟨(R u113 Z2739 113),(R Z6865 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3598⟩,⟨⟨Z704,(R (R Z5193 u22 22) u86 86),Z704,Z704⟩,⟨Z1808,(R Z6216 u44 44),Z1808,Z1808⟩,⟨Z2966,Z7126,Z2966,Z2966⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4307 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,(R (R Z5411 u22 22) u86 86),Z961,Z961⟩,⟨Z2274,(R Z6599 u122 122),Z2274,Z2274⟩,⟨(R u63 Z3232 63),(R Z7711 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4877,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1202 24),(R Z5848 u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2504 u104 104),(R Z6726 u44 44),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3418⟩,⟨⟨Z579,Z5044,Z579,Z579⟩,⟨Z1497,Z6070,Z1497,Z1497⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z6894 u104 104),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3666⟩,⟨⟨(R u15 Z737 15),Z5289,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1900 102),Z6264,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z3035 63),(R Z7176 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3861⟩⟩,⟨⟨⟨Z184,Z4739,Z184,Z184⟩,⟨(R u24 Z981 24),Z5640,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2319,(R Z6632 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R Z7780 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4895,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1280,Z5872,Z1280,Z1280⟩,⟨(R u49 Z2545 49),Z6756,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨(R Z617 u92 92),(R (R Z5073 u22 22) u86 86),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6108,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2852 127),(R Z7015 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3708⟩,⟨⟨(R u79 Z757 79),(R (R Z5323 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,(R Z6324 u104 104),Z1978,Z1978⟩,⟨Z3086,(R (R Z7284 u44 44) u116 116),Z3086,Z3086⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4766,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,Z5743,Z1023,Z1023⟩,⟨Z2367,(R Z6656 u44 44),Z2367,Z2367⟩,⟨(R u127 Z3291 127),(R (R Z7827 u104 104) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z455,Z4933,Z455,Z455⟩,⟨Z1367,Z5998,Z1367,Z1367⟩,⟨(R Z2670 u36 36),(R (R Z6828 u92 92) u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3545⟩,⟨⟨(R u79 Z660 79),Z5144,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6164,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7081 u122 122),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3760⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6464 u92 92),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3128 63),(R Z7635 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4189 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z794 79),(R (R Z5365 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2104,(R (R Z6476 u44 44) u92 92),Z2104,Z2104⟩,⟨(R u127 Z3154 127),(R Z7641 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z249,Z4776,Z249,Z249⟩,⟨Z1069,Z5750,Z1069,Z1069⟩,⟨(R u102 Z2382 102),(R Z6672 u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3296 127),(R (R Z7832 u104 104) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z472,(R (R Z4944 u22 22) u86 86),Z472,Z472⟩,⟨Z1393,(R Z6004 u104 104),Z1393,Z1393⟩,⟨(R u49 Z2705 49),Z6848,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3557⟩,⟨⟨Z688,Z5171,Z688,Z688⟩,⟨Z1782,Z6176,Z1782,Z1782⟩,⟨(R u49 Z2920 49),(R (R Z7113 u44 44) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),(R (R (R Z5399 u22 22) u86 86) u106 106),(R (R (R Z913 u66 66) u86 86) u114 114),(R (R (R Z913 u66 66) u86 86) u114 114)⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z6576 u104 104),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3202,(R (R Z7680 u44 44) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4797 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1180 u88 88),Z5833,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6707 u116 116) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3352⟩,⟨⟨(R u79 Z544 79),Z5011,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1466,Z6038,Z1466,Z1466⟩,⟨Z2755,(R Z6871 u116 116),Z2755,Z2755⟩,Z3618⟩,⟨⟨Z720,(R (R (R Z5201 u22 22) u86 86) u106 106),Z720,Z720⟩,⟨(R u100 (R u98 Z1859 98) 100),Z6228,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2979,(R (R Z7153 u44 44) u104 104),Z2979,Z2979⟩,Z3823⟩⟩,⟨⟨⟨Z152,Z4502,Z152,Z152⟩,⟨Z967,(R (R Z5416 u22 22) u86 86),Z967,Z967⟩,⟨(R u100 Z2286 100),Z6608,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3242 63),(R Z7716 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4883 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1248,Z5853,Z1248,Z1248⟩,⟨(R u49 Z2515 49),(R Z6736 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3437⟩,⟨⟨(R Z591 u44 44),Z5052,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1510,(R Z6083 u44 44),Z1510,Z1510⟩,⟨(R u63 Z2815 63),(R Z6974 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3684⟩,⟨⟨(R u79 Z745 79),Z5303,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z6278,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u127 Z3050 127),(R (R Z7231 u92 92) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3873⟩⟩,⟨⟨⟨Z194,Z4746,Z194,Z194⟩,⟨Z986,Z5683,Z986,Z986⟩,⟨Z2347,(R Z6640 u104 104),Z2347,Z2347⟩,⟨Z3264,(R (R Z7802 u104 104) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z414 1),Z4901,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1331 90),Z5956,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2597 49),(R Z6761 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3496⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u24 Z2866 24),(R (R Z7021 u104 104) u122 122),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3719⟩,⟨⟨(R u15 Z762 15),(R (R Z5341 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2025 u104 104),(R Z6340 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3097 u44 44),(R (R Z7380 u104 104) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4253 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5369 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2122,Z6499,Z2122,Z2122⟩,⟨(R u127 Z3165 127),(R (R Z7660 u92 92) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4780,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1074 u86 86),(R Z5819 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z2389 102),(R (R Z6680 u44 44) u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3300 127),(R Z7844 u44 44),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4948 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1402,Z6013,Z1402,Z1402⟩,⟨(R u49 Z2717 49),(R Z6855 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3575⟩,⟨⟨Z692,(R Z5177 u106 106),Z692,Z692⟩,⟨(R Z1788 u36 36),Z6199,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2932 49),(R (R Z7117 u92 92) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4298 u22 22) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z940,(R (R Z5404 u22 22) u86 86),Z940,Z940⟩,⟨(R Z2212 u44 44),Z6587,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3223,(R Z7698 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z328 79),Z4836,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1189 24),(R Z5839 u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2477 u44 44),Z6713,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3359⟩,⟨⟨(R u79 Z555 79),Z5034,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z6052,Z1478,Z1478⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6876 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3644⟩,⟨⟨(R u15 Z726 15),(R (R Z5205 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,Z6244,Z1886,Z1886⟩,⟨(R Z2990 u26 26),(R (R Z7157 u104 104) u122 122),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3845⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4638,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z973,Z5499,Z973,Z973⟩,⟨Z2295,(R Z6618 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R (R Z7724 u44 44) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4887 u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1264 90),Z5857,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2531 113),(R Z6741 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨Z604,(R (R Z5057 u22 22) u86 86),Z604,Z604⟩,⟨(R u90 Z1532 90),(R Z6092 u116 116),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 Z2837 127),(R Z6978 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3690⟩,⟨⟨(R u79 Z749 79),(R (R Z5314 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1960 102),Z6288,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3061 127),Z7240,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4750,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z990,Z5726,Z990,Z990⟩,⟨Z2352,(R Z6646 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R Z7819 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4910,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5966,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u113 Z2634 113),(R Z6820 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩,⟨⟨(R u79 Z646 79),(R (R Z5085 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u24 Z1617 24),(R Z6144 u104 104),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u24 Z2874 24),(R Z7033 u122 122),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3735⟩,⟨⟨(R u15 Z766 15),(R (R Z5347 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2038,Z6416,Z2038,Z2038⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z7429 u44 44) u92 92),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4262 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6524 u116 116),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3184,(R (R (R Z7668 u44 44) u92 92) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4787 u22 22) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1132 24),Z5823,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2401,(R (R Z6687 u44 44) u122 122),Z2401,Z2401⟩,⟨Z3319,(R (R Z7850 u116 116) u122 122),Z3319,Z3319⟩⟩,⟨⟨Z512,Z4983,Z512,Z512⟩,⟨Z1412,Z6022,Z1412,Z1412⟩,⟨(R u113 Z2732 113),(R Z6860 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3591⟩,⟨⟨Z696,Z5186,Z696,Z696⟩,⟨(R u100 Z1798 100),(R Z6206 u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2956 113),(R Z7123 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4303 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z951,(R (R Z5408 u22 22) u86 86),Z951,Z951⟩,⟨Z2240,Z6594,Z2240,Z2240⟩,⟨Z3227,(R Z7705 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z340 79),Z4856,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1199 24),(R Z5845 u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2501 u104 104),Z6722,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3378⟩,⟨⟨Z565,(R Z5040 u106 106),Z565,Z565⟩,⟨Z1494,Z6066,Z1494,Z1494⟩,⟨(R u102 Z2782 102),Z6884,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3661⟩,⟨⟨(R u15 Z732 15),Z5253,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z6258,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3024 63),(R Z7170 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3858⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4718,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z978,Z5604,Z978,Z978⟩,⟨Z2315,(R Z6627 u122 122),Z2315,Z2315⟩,⟨(R u127 Z3254 127),(R Z7730 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4891,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1273,Z5865,Z1273,Z1273⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6748,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3463⟩,⟨⟨(R Z614 u92 92),Z5067,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1542,(R Z6100 u122 122),Z1542,Z1542⟩,⟨(R u127 Z2847 127),(R Z6987 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3696⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1970 102),Z6314,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3071,(R (R Z7275 u104 104) u116 116),Z3071,Z3071⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5733 u106 106),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2360,(R (R Z6651 u104 104) u122 122),Z2360,Z2360⟩,⟨(R u63 Z3272 63),(R (R (R Z7824 u44 44) u104 104) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4919,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1363,Z5994,Z1363,Z1363⟩,⟨Z2652,(R (R Z6824 u44 44) u92 92),Z2652,Z2652⟩,Z3524⟩,⟨⟨(R u79 Z657 79),Z5137,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6156,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7057,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3756⟩,⟨⟨(R u79 Z786 79),(R (R Z5351 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6444,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3125 63),(R Z7614 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4271 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5395 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2142,Z6571,Z2142,Z2142⟩,⟨Z3197,(R (R (R Z7672 u92 92) u104 104) u122 122),Z3197,Z3197⟩⟩,⟨⟨Z300,(R (R Z4793 u22 22) u86 86),Z300,Z300⟩,⟨Z1171,Z5827,Z1171,Z1171⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6696,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨(R u15 Z519 15),Z5004,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R Z6028 u122 122),Z1452,Z1452⟩,⟨(R u113 Z2744 113),(R (R Z6866 u104 104) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩,⟨⟨Z708,(R (R Z5195 u22 22) u86 86),Z708,Z708⟩,⟨(R Z1817 u97 97),Z6220,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2968,(R Z7127 u122 122),Z2968,Z2968⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4310 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z962,(R (R Z5412 u22 22) u86 86),Z962,Z962⟩,⟨(R u100 Z2276 100),(R Z6600 u122 122),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3233 63),(R Z7712 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5849 u106 106),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R Z2505 u104 104),Z6727,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3420⟩,⟨⟨(R Z587 u44 44),Z5047,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1499,Z6072,Z1499,Z1499⟩,⟨Z2806,(R Z6900 u122 122),Z2806,Z2806⟩,Z3668⟩,⟨⟨(R u15 Z741 15),(R Z5294 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),(R Z6266 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3036 63),(R Z7181 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4740,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u24 Z982 24),Z5648,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2342,(R (R Z6635 u44 44) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R Z7793 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4896,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1287,Z5938,Z1287,Z1287⟩,⟨(R u49 Z2546 49),(R Z6757 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3489⟩,⟨⟨Z618,(R (R Z5075 u22 22) u86 86),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6112,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2855,(R (R Z7017 u44 44) u104 104),Z2855,Z2855⟩,Z3710⟩,⟨⟨Z758,(R (R Z5324 u22 22) u86 86),Z758,Z758⟩,⟨Z1998,Z6328,Z1998,Z1998⟩,⟨(R Z3092 u44 44),(R Z7285 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4767,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),Z5746,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2369 u38 38),Z6660,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3292 127),(R Z7828 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z459,(R (R Z4937 u22 22) u86 86),Z459,Z459⟩,⟨(R Z1388 u92 92),Z5999,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2671 u36 36),(R Z6832 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3547⟩,⟨⟨Z669,Z5147,Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6168 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7107 u92 92),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3761⟩,⟨⟨(R u79 Z790 79),(R (R Z5359 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2083,(R (R Z6468 u92 92) u104 104),Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R (R Z7636 u92 92) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4190 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z810,(R (R (R Z5366 u22 22) u86 86) u106 106),Z810,Z810⟩,⟨Z2107,(R (R Z6484 u92 92) u116 116),Z2107,Z2107⟩,⟨(R u127 Z3162 127),(R (R Z7655 u44 44) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z258,(R Z4777 u106 106),Z258,Z258⟩,⟨(R Z1070 u86 86),Z5751,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z2383 102),(R Z6675 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3297 127),(R Z7833 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z474,(R (R (R Z4945 u22 22) u86 86) u106 106),Z474,Z474⟩,⟨Z1399,Z6008,Z1399,Z1399⟩,⟨(R u49 Z2706 49),(R Z6849 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3559⟩,⟨⟨Z689,(R Z5172 u106 106),Z689,Z689⟩,⟨Z1783,(R Z6186 u92 92),Z1783,Z1783⟩,⟨(R u49 Z2921 49),(R Z7114 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4290 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z917,(R (R (R Z5400 u22 22) u86 86) u106 106),Z917,Z917⟩,⟨(R Z2159 u44 44),Z6580,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3203,(R (R (R Z7681 u44 44) u92 92) u122 122),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4798 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1181,Z5834,Z1181,Z1181⟩,⟨Z2454,(R (R Z6708 u116 116) u122 122),Z2454,Z2454⟩,Z3353⟩,⟨⟨(R u79 Z545 79),Z5030,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1468,Z6040,Z1468,Z1468⟩,⟨Z2764,(R Z6873 u122 122),Z2764,Z2764⟩,Z3619⟩,⟨⟨Z721,(R (R Z5202 u22 22) u86 86),Z721,Z721⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6230 u122 122),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2982,(R Z7154 u104 104),Z2982,Z2982⟩,Z3829⟩⟩,⟨⟨⟨Z158,Z4510,Z158,Z158⟩,⟨Z969,(R (R Z5417 u22 22) u86 86),Z969,Z969⟩,⟨Z2287,(R Z6611 u44 44),Z2287,Z2287⟩,⟨(R u63 Z3247 63),(R (R Z7717 u104 104) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4884 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1259 u26 26),Z5854,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2518 49),Z6737,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3445⟩,⟨⟨Z593,Z5053,Z593,Z593⟩,⟨Z1516,(R Z6084 u44 44),Z1516,Z1516⟩,⟨(R u63 Z2824 63),(R (R Z6975 u92 92) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3686⟩,⟨⟨(R u79 Z746 79),Z5307,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6280,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u127 Z3051 127),(R (R Z7233 u44 44) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4747,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z987 24),Z5701,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2348,(R (R Z6642 u104 104) u116 116),Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R Z7808 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4903,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5960,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u49 Z2598 49),(R Z6763 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨(R u15 Z634 15),(R (R Z5082 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2870,(R Z7027 u44 44),Z2870,Z2870⟩,Z3722⟩,⟨⟨(R u15 Z763 15),(R (R Z5344 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2027 u104 104),Z6342,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7389 u44 44) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4254 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5370 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,(R Z6508 u104 104),Z2125,Z2125⟩,⟨(R u127 Z3166 127),(R (R Z7662 u44 44) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4781,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,(R Z5820 u106 106),Z1075,Z1075⟩,⟨Z2390,(R Z6683 u44 44),Z2390,Z2390⟩,⟨Z3316,(R (R Z7845 u44 44) u122 122),Z3316,Z3316⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4949 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1403,Z6016,Z1403,Z1403⟩,⟨(R u49 Z2719 49),(R Z6856 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3578⟩,⟨⟨Z693,Z5178,Z693,Z693⟩,⟨(R Z1789 u36 36),Z6200,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2952 113),Z7119,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4299 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z948,(R (R Z5405 u22 22) u86 86),Z948,Z948⟩,⟨(R Z2214 u44 44),Z6588,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3224 u122 122),(R Z7700 u44 44),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z331 79),Z4851,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1190 24),(R Z5840 u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2478,Z6714,Z2478,Z2478⟩,Z3372⟩,⟨⟨(R u79 Z556 79),(R Z5036 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,(R Z6054 u92 92),Z1480,Z1480⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6878 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3645⟩,⟨⟨(R u15 Z727 15),(R (R Z5206 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),(R Z6246 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3018,(R Z7158 u44 44),Z3018,Z3018⟩,Z3847⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4658 u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z975 24),Z5506,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2300,(R Z6620 u116 116),Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R Z7725 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z380,(R Z4888 u106 106),Z380,Z380⟩,⟨(R u90 Z1265 90),Z5860,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2534 113),Z6742,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3458⟩,⟨⟨Z606,Z5060,Z606,Z606⟩,⟨(R u90 Z1533 90),Z6094,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 Z2840 127),(R (R Z6979 u92 92) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3691⟩,⟨⟨(R u79 Z750 79),(R (R Z5315 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u98 Z1967 98) 102),(R Z6290 u122 122),(R u102 (R u98 Z1967 98) 102),(R u102 (R u98 Z1967 98) 102)⟩,⟨(R u127 Z3062 127),(R Z7241 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4752 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z999,Z5728,Z999,Z999⟩,⟨Z2354,(R Z6647 u104 104),Z2354,Z2354⟩,⟨(R u63 Z3269 63),(R Z7821 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4913,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z5968,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u113 Z2635 113),(R Z6821 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3517⟩,⟨⟨(R u79 Z647 79),(R (R Z5086 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,Z6148,Z1629,Z1629⟩,⟨(R u24 Z2875 24),(R (R Z7035 u116 116) u122 122),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3739⟩,⟨⟨(R u15 Z767 15),(R (R Z5348 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2039,Z6428,Z2039,Z2039⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7441 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R (R Z4057 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4263 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5391 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6528,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3194,(R (R Z7669 u92 92) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4788 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1155,Z5824,Z1155,Z1155⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6688 u44 44) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨(R u15 Z513 15),Z4986,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,Z6023,Z1413,Z1413⟩,⟨(R u113 Z2733 113),(R Z6862 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3595⟩,⟨⟨Z697,Z5187,Z697,Z697⟩,⟨(R u100 Z1799 100),(R Z6208 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2958 113),Z7124,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4305 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z952,(R (R Z5409 u22 22) u86 86),Z952,Z952⟩,⟨Z2241,Z6595,Z2241,Z2241⟩,⟨(R Z3228 u122 122),(R Z7707 u44 44),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4857,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1200 24),(R Z5846 u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2502 u104 104),Z6723,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3380⟩,⟨⟨Z567,Z5042,Z567,Z567⟩,⟨Z1495,Z6067,Z1495,Z1495⟩,⟨(R u102 Z2787 102),(R Z6889 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3663⟩,⟨⟨(R u15 Z733 15),Z5254,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1897,Z6260,Z1897,Z1897⟩,⟨(R u63 Z3025 63),(R (R Z7171 u116 116) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3859⟩⟩,⟨⟨⟨Z175,(R (R Z4735 u22 22) u86 86),Z175,Z175⟩,⟨Z979,Z5605,Z979,Z979⟩,⟨Z2316,(R Z6628 u122 122),Z2316,Z2316⟩,⟨(R u127 Z3255 127),(R Z7732 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4892,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1274,Z5869,Z1274,Z1274⟩,⟨(R u49 Z2542 49),(R Z6752 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨(R Z615 u92 92),Z5068,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u90 Z1545 90),Z6104,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 Z2849 127),(R Z6991 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩,⟨⟨(R u79 Z754 79),(R (R Z5321 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6318,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z3075,(R Z7276 u104 104),Z3075,Z3075⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z5734 u106 106),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2361,(R (R Z6652 u104 104) u122 122),Z2361,Z2361⟩,⟨(R u63 Z3273 63),(R (R Z7825 u44 44) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4921 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z5995,Z1364,Z1364⟩,⟨Z2658,(R Z6825 u92 92),Z2658,Z2658⟩,Z3525⟩,⟨⟨(R u79 Z658 79),(R Z5141 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1655 u92 92),(R Z6159 u116 116),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7067 u122 122),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3758⟩,⟨⟨(R u79 Z787 79),(R (R Z5352 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6448 u122 122),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3126 63),(R Z7616 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4282 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u22 22),(R (R Z5396 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2143,Z6572,Z2143,Z2143⟩,⟨Z3198,(R Z7674 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4794 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1176 u88 88),Z5828,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6700 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3325⟩,⟨⟨(R u15 Z531 15),Z5007,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,Z6032,Z1453,Z1453⟩,⟨(R u113 Z2745 113),(R Z6867 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3614⟩,⟨⟨Z710,(R (R Z5196 u22 22) u86 86),Z710,Z710⟩,⟨(R u100 (R u98 Z1846 98) 100),(R Z6222 u116 116),(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2971,(R Z7144 u122 122),Z2971,Z2971⟩,Z3814⟩⟩,⟨⟨⟨Z139,Z4422,Z139,Z139⟩,⟨Z964,(R (R Z5413 u22 22) u86 86),Z964,Z964⟩,⟨(R u100 Z2277 100),(R Z6602 u104 104),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3235 63),(R (R Z7713 u44 44) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z353,Z4879,Z353,Z353⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5850 u106 106),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u49 Z2509 49),(R Z6728 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3432⟩,⟨⟨(R Z588 u44 44),Z5049,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,(R Z6074 u104 104),Z1500,Z1500⟩,⟨(R u63 Z2808 63),(R Z6934 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3670⟩,⟨⟨(R u79 Z742 79),(R Z5296 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1905 102),Z6272,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3037 63),(R Z7183 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3864⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4743,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z983 24),Z5650,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2343,(R (R Z6636 u44 44) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R (R Z7798 u44 44) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z406,Z4897,Z406,Z406⟩,⟨(R u90 Z1319 90),(R Z5942 u116 116),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u49 Z2548 49),Z6758,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3491⟩,⟨⟨(R u15 Z619 15),(R (R Z5076 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6120,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2859,(R Z7018 u104 104),Z2859,Z2859⟩,Z3715⟩,⟨⟨(R u15 Z759 15),(R (R Z5325 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,(R Z6331 u44 44),Z2001,Z2001⟩,⟨(R Z3094 u44 44),(R Z7289 u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z3985 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4768 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),Z5747,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2372 u38 38),(R Z6663 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3293 127),(R (R Z7829 u104 104) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z460,(R (R Z4939 u22 22) u86 86),Z460,Z460⟩,⟨(R Z1389 u92 92),Z6000,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2672 u36 36),(R Z6836 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3551⟩,⟨⟨Z671,Z5167,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6170,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7109 u92 92),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3762⟩,⟨⟨(R u79 Z791 79),(R (R Z5360 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2084,(R Z6472 u92 92),Z2084,Z2084⟩,⟨(R u127 Z3151 127),(R (R Z7638 u44 44) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4162 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28545 ok28545)
