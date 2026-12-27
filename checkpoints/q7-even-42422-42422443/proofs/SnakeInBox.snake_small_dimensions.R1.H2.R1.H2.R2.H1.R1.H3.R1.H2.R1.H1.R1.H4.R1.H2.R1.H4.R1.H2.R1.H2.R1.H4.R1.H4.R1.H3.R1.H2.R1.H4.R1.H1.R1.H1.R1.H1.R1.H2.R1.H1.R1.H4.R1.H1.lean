import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s35726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 1044938474623008828) (lf 57349)) (node (lf 8486322024707295297670) (lf 131955086458904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768011) (lf 882780300131205128) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315731) (lf 6936777487219280986120) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 13690757144) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 100059853537320) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 1099000915765919782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186360) (lf 765688907835981836) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1728659) (lf 927843788759089210) (lf 1728659) (lf 1728659)) (node (lf 66524816023577) (lf 1117015864970772532) (lf 66524816023577) (lf 66524816023577)) (node (lf 140752589668572) (lf 105015977639996) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067521) (lf 828753596270444582) (lf 8658067521) (lf 8658067521))) (node (node (lf 12684894365) (lf 112159849906192) (lf 12684894365) (lf 12684894365)) (node (lf 11806492703664705568800) (lf 1080981571735781462) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044840) (lf 127558314950736) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359031) (lf 9003056036550084984874) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3457393) (lf 1044942872938086468) (lf 1597575)) (node (lf 102816082649227) (lf 112160655343644) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 860278797688422412) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 846751502105542664) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887580933094851559428) (lf 963877533110681628) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916265447603) (lf 119860189937704) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133398278219) (lf 1004423674591936554) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 8560117989505461846028) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 138549404860480) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393259) (lf 109963645550650) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 945863680263340100) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 882796792335859750) (lf 3318163) (lf 3318163))) (node (node (lf 778255) (lf 123158725263376) (lf 778255) (lf 778255)) (node (lf 125907840344261) (lf 1117005970976735310) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742795) (lf 127558314950744) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 7305757431078695960632) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155205) (lf 3219847) (lf 127550597431384) (lf 1155205)) (node (lf 892989) (lf 1116978477548437532) (lf 892989) (lf 892989)) (node (lf 184725470322704) (lf 945832893937762316) (lf 184725470322704) (lf 184725470322704)) (node (lf 8121147447) (lf 891787500258377736) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 136350381572136) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 138553498501160) (lf 101717107957911) (lf 101717107957911)) (node (lf 191321265094684) (lf 122607492595762) (lf 191321265094684) (lf 191321265094684)) (node (lf 1153060609606975708) (lf 8560181039900245147660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054252200188107210760) (lf 119860459233370) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 136352864600128) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 945864779774967878) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 7305739408983605051434) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627507527822) (lf 98959536488472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 1008923978100293710) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 134155384815724) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 8560181064089500958776) (lf 3490127) (lf 3490127)))) (node (node (node (lf 7305658333200028598407) (lf 107212047908880) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1966254) (lf 7896134290838605381660) (lf 1966254) (lf 1966254)) (node (lf 16443482323) (lf 1004403883113906214) (lf 16443482323) (lf 16443482323)) (node (lf 66528305946681) (lf 1098953083654602760) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 109964250480692) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813337) (lf 981894682009878580) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218701) (lf 1004418177973239864) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105583) (lf 9003056020057410568204) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 1117010368419266646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916332548252) (lf 136354475212864) (lf 103916332548252) (lf 103916332548252)) (node (lf 15638257863) (lf 122609103208522) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 882798991359115306) (lf 3162407) (lf 3162407))) (node (node (lf 335877) (lf 1116992771199516696) (lf 335877) (lf 335877)) (node (lf 127556839309448) (lf 1135030265761988694) (lf 127556839309448) (lf 127556839309448)) (node (lf 13577380161132323242088) (lf 7305658325498614562824) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211609) (lf 882808886426894396) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 90119) (lf 3178857) (lf 990895279363031100) (lf 90119)) (node (lf 57728185999399) (lf 981897974504865816) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058123378647646346) (lf 74773166686216) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007157) (lf 7231952413996934955016) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 15033720856) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 1116992771199516712) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164759) (lf 882810541734133802) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615723) (lf 9002776796880513089548) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 1135009371618508858) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475188) (lf 918836590779252790) (lf 136351858475188) (lf 136351858475188)) (node (lf 140752589668512) (lf 1044957721713770556) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050873) (lf 828753598149492774) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719763613) (lf 918820095554453520) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 1080983770759037018) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 115455096979538) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 828760195219259442) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3195253) (lf 1044943972449714246) (lf 1335443)) (node (lf 837765199679471754) (lf 810733699129049116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 860288693293219852) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028021) (lf 8560136001704948105224) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86321394720901) (lf 1134996726765027356) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859460787) (lf 117661435084840) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510733373595) (lf 122606955888682) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 7305757406889440149516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 117661167280214) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 123158725607482) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 990899676537126980) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 891803992932794406) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 123158993698832) (lf 1319055) (lf 1319055)) (node (lf 13758931077) (lf 1117010369023246422) (lf 13758931077) (lf 13758931077)) (node (lf 16040943787) (lf 134155384815704) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 846777890921480248) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 981894680399265820) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 122604942458892) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 909801898767892488) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 837765199141748782) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669463) (lf 112161863499822) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709890977997) (lf 97863783407666) (lf 123709890977997) (lf 123709890977997)) (node (lf 1139548161054572732) (lf 8560199054298754662412) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959660571) (lf 131955087138928) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311925) (lf 119860458373184) (lf 68723839311925) (lf 68723839311925)) (node (lf 958565) (lf 990900776048754758) (lf 958565) (lf 958565)) (node (lf 3522845) (lf 8560118005998136262698) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 13690535960) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 1008926177123582030) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 6936606350433440595976) (lf 16175194347) (lf 16175194347)) (node (lf 3260753) (lf 909828287046959160) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740061023700435124228) (lf 123156242235408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1966224) (lf 1008923974744850460) (lf 1966224) (lf 1966224)) (node (lf 2007251) (lf 1004411579695415334) (lf 2007251) (lf 2007251)) (node (lf 113643749955258445145505848) (lf 7231871351402665394188) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956877) (lf 100066497396790) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 927853685504589876) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832738461) (lf 1044957721445335096) (lf 14832738461) (lf 14832738461)) (node (lf 2056431) (lf 7231889380094826070054) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875817996) (lf 1080983768276009050) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138551150149788) (lf 117661436018774) (lf 138551150149788) (lf 138551150149788)) (node (lf 16577781959) (lf 111063493083210) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 7453376411968333201450) (lf 3424553) (lf 3424553))) (node (node (lf 30239724216359) (lf 131948912050200) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 1117024664016584816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952553) (lf 8560036922513145774088) (lf 17248952553) (lf 17248952553)) (node (lf 3342681) (lf 9002893916859104002108) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 891820483728162884) (lf 1106053)) (node (lf 7046766601) (lf 123159932780568) (lf 7046766601) (lf 7046766601)) (node (lf 121509793849485) (lf 122604674023432) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727329300533) (lf 828737104132898824) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11476885643) (lf 783715955829489692) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 13690732584) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1004411579963850794) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 9002812825677532119052) (lf 16980599027) (lf 16980599027))) (node (node (lf 1482899) (lf 113262784528448) (lf 1482899) (lf 1482899)) (node (lf 16644513972) (lf 1116992771199598646) (lf 16644513972) (lf 16644513972)) (node (lf 942183) (lf 1098981670956818492) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 846767995316830246) (lf 17249018081) (lf 17249018081))) (node (node (lf 121508719730829) (lf 1116971880478474256) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 136354475868280) (lf 1728707) (lf 1728707)) (node (lf 136905372803273) (lf 1044950569250971730) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 8560136024794692288562) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73733) (lf 3252619) (lf 115455969345616) (lf 73733)) (node (lf 8633913991695749628042) (lf 837755296893321244) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 882810539720867852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549861) (lf 7453367386077380771848) (lf 16980549861) (lf 16980549861))) (node (node (lf 702640716170477700) (lf 10939269160) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443187381) (lf 138552156323880) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 8560136003903971360780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 15034024131) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 1135019268766662714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 107764958199876) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 91266713518118) (lf 3293453) (lf 3293453))) (node (node (lf 1269903) (lf 1117015862554853392) (lf 1269903) (lf 1269903)) (node (lf 12027664488512300269574) (lf 1117012568046501978) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1126030764498567338) (lf 122610311331932) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227975) (lf 9002857885863061717048) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 1135017067730141212) (lf 11745452175) (lf 11745452175)) (node (lf 14698602707) (lf 76973062479884) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 74774039101448) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 112161864310830) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 819754092523339828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 860290895269298232) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 1044912086343876620) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 138552156905596) (lf 10537361547) (lf 10537361547)) (node (lf 4094074909) (lf 138552156323904) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 108858899685446) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 7453331375972059414570) (lf 3473695) (lf 3473695))) (node (node (lf 10805813393) (lf 136347495235608) (lf 10805813393) (lf 10805813393)) (node (lf 110514274869385) (lf 1080987069696573518) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 630578719991365640) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 1098979471933440056) (lf 3195219) (lf 3195219)))) (node (node (node (lf 110510650499205) (lf 10939072536) (lf 110510650499205) (lf 110510650499205)) (node (lf 63225610018867) (lf 109962840096808) (lf 63225610018867) (lf 63225610018867)) (node (lf 2007237) (lf 122606687289382) (lf 2007237) (lf 2007237)) (node (lf 141303956283625) (lf 747674509863337996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805715085) (lf 112163273752630) (lf 10805715085) (lf 10805715085)) (node (lf 35737953542185) (lf 1135019268364009524) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 1098983324787834936) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 765703202024013862) (lf 2023647) (lf 2023647))) (node (node (lf 10478164998020239958028) (lf 136354475565176) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516143) (lf 136353133691000) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1099000918181838922) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 8560199070791429079082) (lf 3457325) (lf 3457325))) (node (node (lf 10847144907794660253702) (lf 15034023960) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410416455883) (lf 127558314950719) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 7231889363602151653384) (lf 7852679219) (lf 7852679219)) (node (lf 3539291) (lf 909830486070214716) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3260781) (lf 1044942872669454404) (lf 1597573)) (node (lf 3959808043) (lf 138553498501144) (lf 3959808043) (lf 3959808043)) (node (lf 112713499443340) (lf 74774039224328) (lf 112713499443340) (lf 112713499443340)) (node (lf 13724936103172250566708) (lf 9002839845076273135624) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1155085) (lf 107212853215260) (lf 1155085) (lf 1155085)) (node (lf 4094107701) (lf 136347495432232) (lf 4094107701) (lf 4094107701)) (node (lf 189124053770326) (lf 1004418177033715754) (lf 189124053770326) (lf 189124053770326)) (node (lf 16846315739) (lf 7453313345080875483148) (lf 16846315739) (lf 16846315739))) (node (node (lf 1482885) (lf 15033983040) (lf 1482885) (lf 1482885)) (node (lf 103916399648939) (lf 1117004869988712502) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 9002857875967457067046) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 112159850233872) (lf 778273) (lf 778273)) (node (lf 1459221259480481796) (lf 1135043458961997944) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117020816129425608) (lf 1098993765584724050) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473729) (lf 891810590002561074) (lf 3473729) (lf 3473729)))) (node (node (node (lf 565253) (lf 3449251) (lf 127550597431376) (lf 565253)) (node (lf 4093992973) (lf 9297996768450533867548) (lf 4093992973) (lf 4093992973)) (node (lf 62127843434513) (lf 1004411577950584844) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298276040563618513076) (lf 882780301003620360) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 918820095354028164) (lf 13691543592) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772796967) (lf 123159664312360) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1004411580500721714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 8560172032700990390284) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 48932092846089) (lf 113263389466702) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026781) (lf 13691846720) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 1099000917779185732) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 91266713583654) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 109961631989784) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 1117024662674407536) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408036) (lf 127558314983528) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 8560172056890246201400) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 123158993797148) (lf 16040452239) (lf 16040452239)) (node (lf 14698569875) (lf 1099000914021089292) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 1044909887320686600) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 123158389964846) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 112162266153012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 1004411580903374904) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 76973062422540) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 981902377450422358) (lf 14698111123) (lf 14698111123)) (node (lf 103916399665309) (lf 981902372551442496) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047274535) (lf 111057050402890) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 8560136020396645777450) (lf 3195173) (lf 3195173))) (node (node (lf 1368227) (lf 123157382332440) (lf 1368227) (lf 1368227)) (node (lf 110514207752328) (lf 8855419057754612645974) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040714415) (lf 6272640657369000624136) (lf 16040714415) (lf 16040714415)) (node (lf 3342675) (lf 1098979471933505592) (lf 3342675) (lf 3342675)))) (node (node (node (lf 109960357789828) (lf 10939269144) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816619602099) (lf 112162266054696) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587159) (lf 105014501408806) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315284712) (lf 6936741460621285212172) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 1135007172595253302) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 1008923976355463220) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843423) (lf 1004410481660166204) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 801732000385220646) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186381) (lf 1135039058432458864) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 123159128375374) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642281) (lf 14965997648) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 93465736839210) (lf 3457327) (lf 3457327))) (node (node (lf 819750800901554310) (lf 113263388508184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221707) (lf 1004400582565707784) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662547) (lf 765686709349597192) (lf 16443662547) (lf 16443662547)) (node (lf 3293533) (lf 103361341423676) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 103361341489212) (lf 90117)) (node (lf 3825541159) (lf 136353133035544) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478226456770) (lf 1004410478170505224) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315699) (lf 801715505831755784) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 13691805720) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 109963377033256) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038389123694614) (lf 1004400584847409194) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410180968632) (lf 765688908372852748) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 123157785894970) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 1135030263480287284) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709958095008) (lf 122608163684412) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034801) (lf 828753596807315494) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832378013) (lf 1116971880478343184) (lf 14832378013) (lf 14832378013)) (node (lf 565315) (lf 1117010368754810966) (lf 565315) (lf 565315)) (node (lf 13282196226605860028456) (lf 12818677840) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408183) (lf 1098971775352274986) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1098986069003436100) (lf 1204363)) (node (lf 129205167055019) (lf 123155771621404) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523139655) (lf 1004393985764278284) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662517) (lf 7748479262460251439112) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321394720907) (lf 123156242333724) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622771) (lf 15034023976) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357961242) (lf 1044957720505810986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 828739304498331660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 138551552344128) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393243) (lf 112162668806202) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 1004418178778546244) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 8560172046994641551398) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 1080973871396290576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 981902380201885782) (lf 15369576645) (lf 15369576645)) (node (lf 7315742763) (lf 12818677848) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 7453331383668640809016) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 134148204101720) (lf 13221601413)) (node (lf 892941) (lf 1134992876326354972) (lf 892941) (lf 892941)) (node (lf 1728595) (lf 1004418175020449804) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 909801896888844296) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 136352529055784) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 1117024657037197352) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846287716380) (lf 1004423675128807474) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606975676) (lf 891789699281633292) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330573028833030774792) (lf 15034056867) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 68723570860061) (lf 138551887888448) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 1004418178912763974) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 828755795293700138) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 100059182333976) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 8855401038958056620110) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 6124949611188743929864) (lf 7584210991) (lf 7584210991)) (node (lf 3178833) (lf 891813888537444408) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 109964250185744) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 8043708243428550230044) (lf 16107552912) (lf 16107552912)) (node (lf 1810643) (lf 1004406082137194534) (lf 1810643) (lf 1810643)) (node (lf 66527500640313) (lf 6272640659568023879692) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389081661512728588) (lf 123157383241780) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136309) (lf 123158725558324) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890863261) (lf 105015709204536) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105567) (lf 1098955282677858316) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 1135024766928781398) (lf 1286173) (lf 1286173)) (node (lf 138551150198964) (lf 138553498501184) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638257831) (lf 990902975072010314) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 8560172049193664806954) (lf 3211559) (lf 3211559))) (node (node (lf 827433) (lf 13422297112) (lf 827433) (lf 827433)) (node (lf 1663051) (lf 1080987070501879898) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 7453232278088559411208) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3227993) (lf 882808886963765308) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 1044938474891575356) (lf 155655)) (node (lf 57727112241161) (lf 123159127375896) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 122604673957896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 7305739390291907379208) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624254603) (lf 15033983000) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 109963645501480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 882798991828877354) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 6936777489418304241676) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 13691543616) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475188) (lf 109963377115190) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 105015977803836) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 9002839861568947552294) (lf 17249050865) (lf 17249050865))) (node (node (lf 12684861581) (lf 79169132494864) (lf 12684861581) (lf 12684861581)) (node (lf 1614019) (lf 1117012567778066522) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 122609640079442) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 9002839868166017318962) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3277173) (lf 1098987168515063878) (lf 1597587)) (node (lf 1053944579064422562) (lf 1008905283046899740) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 1004403881369075724) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 846751503984590856) (lf 16712114405) (lf 16712114405))) (node (node (lf 112709673787525) (lf 95668450738216) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443154611) (lf 15034056744) (lf 16443154611) (lf 16443154611)) (node (lf 138003407855819) (lf 1098971775352168490) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 7453331359479384997900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 117661167542358) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 1080973874214862906) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 1004423676336767044) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 8560199068592405823526) (lf 3227913) (lf 3227913))) (node (node (lf 1564833) (lf 1117004867438575632) (lf 1564833) (lf 1564833)) (node (lf 8412634141899923931268) (lf 1135024767532761174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846250187) (lf 1044956066809110620) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 8117414170323392626744) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 123158725361692) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 990868890211549196) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 74772696924168) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 95668450885678) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 112163609231406) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 122607492759602) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609204125884) (lf 945832893065330700) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107144219) (lf 136353133387896) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 15034056768) (lf 4362575901) (lf 4362575901)) (node (lf 827461) (lf 1004423676470984774) (lf 827461) (lf 827461)) (node (lf 3359007) (lf 828755797172748330) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 113254932480024) (lf 2214797329) (lf 2214797329)) (node (lf 8486466154191170060422) (lf 8855419053356566134862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 7231754255613330292744) (lf 16175194343) (lf 16175194343)) (node (lf 3293521) (lf 101160975990840) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740061028098481635332) (lf 123158389719056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 1080987066341130268) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 1004413778718703654) (lf 16443482309) (lf 16443482309)) (node (lf 136905775554793) (lf 7305658327697637818380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956873) (lf 107214598045750) (lf 9731956873) (lf 9731956873)) (node (lf 31339772715033) (lf 963882482523619380) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 105015709368376) (lf 16980353181) (lf 16980353181)) (node (lf 2056415) (lf 7305676356389798494246) (lf 2056415) (lf 2056415))) (node (node (lf 10478164998020239958042) (lf 1135026963804553306) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 532543) (lf 119860459274330) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 111057922941002) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 891806190077001770) (lf 3162411) (lf 3162411))) (node (node (lf 56628540153895) (lf 136347495432216) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094792527882) (lf 1135039062526099568) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541480) (lf 747672312182259720) (lf 140753663541480) (lf 140753663541480)) (node (lf 3391835) (lf 8560181066288524214332) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 891820485607211076) (lf 1138821)) (node (lf 57728185999369) (lf 1135026961187029016) (lf 57728185999369) (lf 57728185999369)) (node (lf 121509793800333) (lf 1004423672310235144) (lf 121509793800333) (lf 121509793800333)) (node (lf 13724936103172250681444) (lf 8117396129536604045320) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624369291) (lf 819744752848519196) (lf 13624369291) (lf 13624369291)) (node (lf 3825639475) (lf 113254932676648) (lf 3825639475) (lf 3825639475)) (node (lf 1108007568553853078) (lf 909832139498405930) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 6936804511016068513804) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147990661) (lf 117660831105088) (lf 12147990661) (lf 12147990661)) (node (lf 1531963) (lf 112163609296950) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1099000917242314812) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 8117414160427787976742) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615939724) (lf 1008905282241593360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 138553499123836) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 1044957723190165586) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375425) (lf 9002857882564526833714) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 127550328864848) (lf 4630585349)) (node (lf 499755) (lf 900822190524940316) (lf 499755) (lf 499755)) (node (lf 1071978770998050958) (lf 882782499154460684) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664461493) (lf 882780299124572168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7526974222789667537028) (lf 13086752808) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443220149) (lf 123159127375912) (lf 16443220149) (lf 16443220149)) (node (lf 8191345281055680184474) (lf 1004406082942500914) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 846753703007846412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 131954818023491) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1008919578711539770) (lf 1548349) (lf 1548349)) (node (lf 1597603) (lf 107759388057668) (lf 1597603) (lf 1597603)) (node (lf 3326221) (lf 1098969576328790054) (lf 3326221) (lf 3326221))) (node (node (lf 1564827) (lf 1135030261064368144) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 131956429389936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 1098999263142862940) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 7305793459875714990136) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 927853683893977116) (lf 16040452267) (lf 16040452267)) (node (lf 16309215443) (lf 122604942622732) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 1098953083654373384) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 112163273687086) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 1008906384169156660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 1004406083345154104) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 76973062357004) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 963883580894396494) (lf 12550643867) (lf 12550643867)) (node (lf 8389107765) (lf 963883575726948416) (lf 8389107765) (lf 8389107765)) (node (lf 134155989721284) (lf 122608834936902) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490079) (lf 846770193803214890) (lf 3490079) (lf 3490079))) (node (node (lf 15100813469) (lf 819754091852234776) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147913) (lf 1117015866715603022) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 630578720528236552) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 945857084065988664) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79174032212100) (lf 13086556184) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225878454323) (lf 123156979630120) (lf 63225878454323) (lf 63225878454323)) (node (lf 134155184259268) (lf 1004423674323501094) (lf 134155184259268) (lf 134155184259268)) (node (lf 141303956283577) (lf 8560036924712169029644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805715081) (lf 981884785264377910) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542169) (lf 1008919578308886580) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 1099000916973879352) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 8560054953404329705510) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 136354475827320) (lf 10537361549) (lf 10537361549)) (node (lf 1564859) (lf 138552156946556) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 115455096930384) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 909820590465564714) (lf 3359023) (lf 3359023))) (node (node (lf 10847144912192706764806) (lf 131954818023448) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129206509478091) (lf 630578720997998600) (lf 129206509478091) (lf 129206509478091)) (node (lf 7718199347) (lf 7305676339897124077576) (lf 7718199347) (lf 7718199347)) (node (lf 3178845) (lf 103359999246396) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 107759387934788) (lf 1138823)) (node (lf 3154468875) (lf 1117024657037197336) (lf 3154468875) (lf 3154468875)) (node (lf 120960038027404) (lf 122604674187272) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104933028083) (lf 7231970428395444469768) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944059559947) (lf 112161126055964) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852204085) (lf 138546787123240) (lf 7852204085) (lf 7852204085)) (node (lf 189121973370904) (lf 105014769680426) (lf 189121973370904) (lf 189121973370904)) (node (lf 16846315707) (lf 828739302619283468) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966516678788) (lf 131952334995520) (lf 98966516678788) (lf 98966516678788)) (node (lf 103916399648923) (lf 1008919578443104310) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 7305793449980110340134) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 1116971880478670864) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 963883583645859918) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621465800) (lf 1099000918718709842) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506497) (lf 1098976173398556722) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 1099005860212703312) (lf 9463472261)) (node (lf 7315365931) (lf 109961632284700) (lf 7315365931) (lf 7315365931)) (node (lf 184725470322766) (lf 1004413776973873164) (lf 184725470322766) (lf 184725470322766)) (node (lf 2023543) (lf 891787498379329544) (lf 2023543) (lf 2023543))) (node (node (lf 918820095555379332) (lf 15033720872) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93696104730989123407855638) (lf 123159932780584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1004413779524010034) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 882782500026875916) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330428900450345598984) (lf 117661435715670) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 119860189937728) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 1004413780866187334) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 1044926380263669798) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 112160655245336) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 1135039061183922288) (lf 113812943986823) (lf 113812943986823)) (node (lf 1957999) (lf 1099005860212703327) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 882806689282687032) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208417415) (lf 783715955024183312) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1080976071224852508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 860280998456541222) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440393833) (lf 74774039166984) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892968591) (lf 1080959579020197934) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 123157382430772) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1004413779926663224) (lf 15101305037) (lf 15101305037)) (node (lf 115457138689183988937637950) (lf 1098955282677694476) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 981902379597906006) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021045) (lf 123159664312384) (lf 139100906021045) (lf 139100906021045)) (node (lf 6912794663) (lf 122609103142986) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 846770195682263082) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 100059853537304) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 9150566962934502342742) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855513644349823500462) (lf 6789149491433807593480) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424599) (lf 990893080339775544) (lf 3424599) (lf 3424599)))) (node (node (node (lf 109960827576454) (lf 13086752792) (lf 109960827576454) (lf 109960827576454)) (node (lf 100617462112403) (lf 123157382332456) (lf 100617462112403) (lf 100617462112403)) (node (lf 47834326425623) (lf 91266713640998) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 7231889365801174908940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237139) (lf 102265520652346) (lf 1237139) (lf 1237139)) (node (lf 66524279119897) (lf 1008926175378751540) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 1004411581171810364) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 6936804525309719674918) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 702640708586242064) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 1080977173689270350) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 120952655151184) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162419) (lf 8560280135584721895466) (lf 3162419) (lf 3162419))) (node (node (lf 1035927981531652258) (lf 117661435084824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206375243915) (lf 860288693024784392) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662515) (lf 8560054936911655288840) (lf 16443662515) (lf 16443662515)) (node (lf 3318163) (lf 1098981670956695612) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 1098981670956761148) (lf 155653)) (node (lf 2751782921) (lf 138552156323864) (lf 2751782921) (lf 2751782921)) (node (lf 8043708269824413548682) (lf 1004411577682149384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16309182643) (lf 801715507710803976) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 117658683621400) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 112162400288808) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 860288695306485802) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 8560054939110678544396) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 123158390063162) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 9150666023434607001652) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564941984) (lf 990895278490615868) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 8117396146029278461990) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638221) (lf 702640711002193936) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 1135024767264325718) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 7248535632) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424567) (lf 6936804531906789441586) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3539313) (lf 108858899562566) (lf 1335435)) (node (lf 129204361715851) (lf 1116978477548240924) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644900102929432590) (lf 1004396184787566604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028069) (lf 846751502642413576) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112709673787531) (lf 123158389817372) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025331) (lf 136352864600104) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 105014769844266) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 9002839847275296391180) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 13691846851) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 123157785083962) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 107758515585092) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 882796793678037030) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 1135017066924834832) (lf 1319067) (lf 1319067)) (node (lf 13490495621) (lf 123159665279062) (lf 13490495621) (lf 13490495621)) (node (lf 7181262891) (lf 7248535640) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 846777890384609336) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3391869) (lf 1099005860212736104) (lf 1613957)) (node (lf 7315365901) (lf 112163609083932) (lf 7315365901) (lf 7315365901)) (node (lf 50033618214931) (lf 105012756414476) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 909801897425715208) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 138549404860456) (lf 5301723147) (lf 5301723147)) (node (lf 101717107859607) (lf 1135043453861691432) (lf 101717107859607) (lf 101717107859607)) (node (lf 191323345494044) (lf 1044957721042681906) (lf 191323345494044) (lf 191323345494044)) (node (lf 9445872513900345000124) (lf 9002902897670079692812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 15034056899) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 113263388508224) (lf 4362575925) (lf 4362575925)) (node (lf 893029) (lf 108858027212870) (lf 893029) (lf 893029)) (node (lf 3440925) (lf 828755795830571050) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 4295295000) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489772093634) (lf 9150548944137946316878) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960527) (lf 6272523563778688778248) (lf 7449960527) (lf 7449960527)) (node (lf 3211601) (lf 909828285704781880) (lf 3211601) (lf 3211601)))) (node (node (node (lf 22541666164741) (lf 112161125957648) (lf 22541666164741) (lf 22541666164741)) (node (lf 16107552912) (lf 1008919576698273820) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 882796792805621798) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445950943288) (lf 6789149493632830849036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389081661512728584) (lf 123157382455348) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558569) (lf 1117002670831239220) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218653) (lf 122607895248952) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 6789167522324991524902) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 123159933378650) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135011022429913244) (lf 1117024657037197376) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040911047) (lf 1004423676739420234) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 882798992701292586) (lf 3309863) (lf 3309863))) (node (node (lf 1315106070263562244) (lf 13690732568) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 58829979639883) (lf 1117015867520909402) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209296) (lf 747672310303211528) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3277145) (lf 8560172059089269456956) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3260777) (lf 9003056046445689634876) (lf 155659)) (node (lf 3825541129) (lf 981902372551442456) (lf 3825541129) (lf 3825541129)) (node (lf 121509793849541) (lf 1004418174752014344) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727329415221) (lf 7453313342881852227592) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476787339) (lf 136352529055768) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 123157785034792) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553951430) (lf 1004410480452206634) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 7305712370893166362636) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147990675) (lf 13691805760) (lf 12147990675) (lf 12147990675)) (node (lf 136351858475188) (lf 112162400370742) (lf 136351858475188) (lf 136351858475188)) (node (lf 942181) (lf 103361341546556) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 7231970444888118886438) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832345229) (lf 112159850037264) (lf 14832345229) (lf 14832345229)) (node (lf 1630403) (lf 1135026966287581274) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 990907373118521426) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473723) (lf 7231970451485188653106) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 111057922883658) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 9150395794262824747036) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 846753702135431180) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205941) (lf 9002857859474782650376) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112710479126669) (lf 100066497314856) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685090997) (lf 131955086458920) (lf 12685090997) (lf 12685090997)) (node (lf 120410684874907) (lf 1099000916034355242) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 846753701128798220) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 119860190535770) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 1135017069743407162) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 1044942872669577284) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 909818391442309158) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 1008919575892967440) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 123159933714522) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1044957723861254236) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 8560136028093227171896) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1080973872201596956) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668770955282) (lf 1004423672578670604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 990866690986868744) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 107214061174830) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 123158725509166) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 1098976173398679602) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 76971720179724) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 136353133650040) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 131955086458944) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 1044943972181205062) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 7231970447087142141994) (lf 3408159) (lf 3408159))) (node (node (lf 4362346521) (lf 15032713240) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 9150566958536455831630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 7305541231908302716936) (lf 16175194319) (lf 16175194319)) (node (lf 3342673) (lf 1044936275599687736) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740061028098951421956) (lf 1134996725959720976) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 32439284441139) (lf 1117015863360159772) (lf 32439284441139) (lf 32439284441139)) (node (lf 1810629) (lf 122606687223846) (lf 1810629) (lf 1810629)) (node (lf 136905775554745) (lf 7453232280287582666764) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88520417976457) (lf 109964250497078) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136297) (lf 123158993993780) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053652125) (lf 101162318291000) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056383) (lf 7453250308979743342630) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 131956429054064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 15034056904) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 122609103372362) (lf 15503777959) (lf 15503777959)) (node (lf 3375405) (lf 8560181056392919564330) (lf 3375405) (lf 3375405))) (node (node (lf 30239724199943) (lf 13691846680) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519691862294538) (lf 1135043460572610680) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 6789167505832317108232) (lf 1990771) (lf 1990771)) (node (lf 3440987) (lf 891816087560699964) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 909834884116725828) (lf 1204357)) (node (lf 10920940896786378440712) (lf 131956428636184) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027460) (lf 1044957718224109576) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724918087124272316468) (lf 8560117987306438590472) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 13624500363) (lf 13624500363)) (node (lf 4094074931) (lf 15032909864) (lf 4094074931) (lf 4094074931)) (node (lf 9076798001593970114710) (lf 105014769614890) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 7231952416195958210572) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286277) (lf 119859854393408) (lf 1286277) (lf 1286277)) (node (lf 94905178124558541550665754) (lf 123158725574710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13060808272824844976194) (lf 891820484734795844) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1157563659344281824) (lf 8560136018197622521894) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 270363) (lf 9150395787665754980368) (lf 270363) (lf 270363)) (node (lf 178127595151426) (lf 1117024662405972080) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117024664621465828) (lf 115455969452114) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408193) (lf 882803388868755506) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106501) (lf 3408249) (lf 7248478288) (lf 106501)) (node (lf 352269) (lf 918836589034422300) (lf 352269) (lf 352269)) (node (lf 1071978770998018190) (lf 1004410478438940684) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549813) (lf 882780299661443080) (lf 16980549813) (lf 16980549813))) (node (node (lf 918813498284261508) (lf 13423108136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675520925874) (lf 1117005965339246632) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675162) (lf 882803389875388466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852565098911132447113276) (lf 9002857861673805905932) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870385950048390) (lf 136352865214584) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026805) (lf 8043744288718243676218) (lf 35738222026805) (lf 35738222026805)) (node (lf 8929278100447367282850) (lf 122608700719172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 945847188461338662) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 85764591550488) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 136354475901048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194661) (lf 1099000919389798492) (lf 7584194661) (lf 7584194661)) (node (lf 3293511) (lf 882806687403638840) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 963882480913006620) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 1098983321835044876) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 945830694444744712) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 981880387217866798) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 1008908583192444980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766861) (lf 1004410481391730744) (lf 139103053766861) (lf 139103053766861)) (node (lf 974959) (lf 1098955282677628940) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 123159128072270) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 981897974504865856) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 1098987168514957382) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 846770194340085802) (lf 3522847) (lf 3522847))) (node (node (lf 15100813457) (lf 98960341893144) (lf 15100813457) (lf 15100813457)) (node (lf 128106595131529) (lf 1135030265225117774) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 8559919828922833928200) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 1044936275599753272) (lf 3277139) (lf 3277139)))) (node (node (node (lf 900799099506311300) (lf 98966985670680) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920813158069854226) (lf 819754091852234792) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1761367) (lf 1044926379995160614) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 747674511205515276) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 720655664502898824) (lf 123157517459510) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023605) (lf 9150512901047276126260) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 882810542942093372) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 765703203366191142) (lf 1958111) (lf 1958111))) (node (node (lf 12684861595) (lf 138553498820732) (lf 12684861595) (lf 12684861595)) (node (lf 1564855) (lf 963883583377424462) (lf 1564855) (lf 1564855)) (node (lf 62129454243881) (lf 122609640030288) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408175) (lf 1044928579018293290) (lf 3408175) (lf 3408175))) (node (node (lf 100617059360903) (lf 136352864600088) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813212455051) (lf 1004393985495842824) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896691) (lf 7453250292487068925960) (lf 16577896691) (lf 16577896691)) (node (lf 3244381) (lf 990895278289190972) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1098986069003206724) (lf 1204359)) (node (lf 7181033515) (lf 85766202261532) (lf 7181033515) (lf 7181033515)) (node (lf 990904631520952460) (lf 1098953083654496264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114419) (lf 7305757404690416893960) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944059559941) (lf 112163273539612) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852236853) (lf 13691846696) (lf 7852236853) (lf 7852236853)) (node (lf 189124053770264) (lf 122606955724842) (lf 189124053770264) (lf 189124053770264)) (node (lf 16846250203) (lf 828739303156154380) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 131954482479168) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 1117015865104990262) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 107758515519556) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 7453367402570055188518) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 112163608985616) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 981897982155374670) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621449416) (lf 120952655151192) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522881) (lf 97863783350322) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122437) (lf 3539321) (lf 134148204101712) (lf 1122437)) (node (lf 7315218445) (lf 112160655540252) (lf 7315218445) (lf 7315218445)) (node (lf 184723389923344) (lf 76972189941772) (lf 184723389923344) (lf 184723389923344)) (node (lf 8121147507) (lf 891787498916200456) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171471) (lf 15032934440) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 131956428636200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 97862910869554) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 891789697402585100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330573028833030774806) (lf 117661435977814) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124085) (lf 15034024000) (lf 4094124085) (lf 4094124085)) (node (lf 7047258181) (lf 108858027147334) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 6936804527508742930474) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 123155771523096) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 1135043459230433400) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211051) (lf 1099005867393450088) (lf 7584211051) (lf 7584211051)) (node (lf 3244363) (lf 9002893914660080746552) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355901063) (lf 837759150552727568) (lf 13355901063) (lf 13355901063)) (node (lf 16174669969) (lf 1117004868243882012) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 1004396186532397094) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 990866692060708872) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 1135002774548742190) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 1116991671687970868) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 101161445752888) (lf 16980386013) (lf 16980386013)) (node (lf 2105595) (lf 990868891083964428) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 123159664943190) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 123159932780608) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 1004418179181199434) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 7305793452179133595690) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 109963377033240) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 9298140915524447191126) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 6936723444023752441864) (lf 1974385) (lf 1974385)) (node (lf 3490135) (lf 1044936275868319800) (lf 3490135) (lf 3490135)))) (node (node (node (lf 109960827576452) (lf 13423370264) (lf 109960827576452) (lf 109960827576452)) (node (lf 133602945179827) (lf 1080962874132037672) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215151174) (lf 122606687453222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 7305676342096147333132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269907) (lf 107214866481210) (lf 1269907) (lf 1269907)) (node (lf 35737953443865) (lf 9150566944242804670516) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 103360469008444) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 7231952430489609371686) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730843) (lf 79167521751056) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 981902379933450326) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 122610311200848) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 990885383758381098) (lf 3309875) (lf 3309875))) (node (node (lf 1035923583015338118) (lf 119860458373144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 1004403881100640264) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 765686710691774472) (lf 16577880275) (lf 16577880275)) (node (lf 3514795) (lf 8560235109484052758588) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3309923) (lf 8560280145480326545468) (lf 548869)) (node (lf 7046766631) (lf 963883575726948376) (lf 7046766631) (lf 7046766631)) (node (lf 8634004080183119200394) (lf 105012487913480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056519836713138) (lf 6936804508817045258248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403029131) (lf 117660831105048) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 123157516566568) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 1004403883382341674) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 765688909715030028) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 1080966176089964602) (lf 12013756563) (lf 12013756563)) (node (lf 12416630964) (lf 9298276004821570879540) (lf 12416630964) (lf 12416630964)) (node (lf 1153045214564941984) (lf 1004423675799896124) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 8560118003799113007142) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682637) (lf 900805697044971536) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 123159933681754) (lf 614467) (lf 614467)) (node (lf 132506789404873) (lf 134148203995216) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522871) (lf 828760193877082162) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3178869) (lf 108858899628102) (lf 1597579)) (node (lf 129205167022219) (lf 1134992876326158364) (lf 129205167022219) (lf 129205167022219)) (node (lf 100949364644899552838074382) (lf 1004400582834143244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980582645) (lf 8117414143935113560072) (lf 16980582645) (lf 16980582645))) (node (node (lf 112710479093899) (lf 1080953531236483100) (lf 112710479093899) (lf 112710479093899)) (node (lf 12685058227) (lf 113263388508200) (lf 12685058227) (lf 12685058227)) (node (lf 121510733439179) (lf 93465736896554) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 7231970430594467725324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659591) (lf 113263121031246) (lf 5838659591) (lf 5838659591)) (node (lf 138001260109995) (lf 1135009369000771642) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 122608700555332) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 891803991053746214) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 963882480107700240) (lf 1319063) (lf 1319063)) (node (lf 15369609413) (lf 1080981572004216918) (lf 15369609413) (lf 15369609413)) (node (lf 16040943819) (lf 14966161496) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 7748479288848530505784) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 1351139265865924620) (lf 927851484870721564) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12470512453668972421186) (lf 76972190007308) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 8560199052099731406856) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 810743601377476654) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669479) (lf 9150395804158429397038) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 105015306715186) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606779068) (lf 909804096448970764) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1946378259) (lf 131955086876784) (lf 1946378259) (lf 1946378259)) (node (lf 35738221977629) (lf 117661435084864) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564549) (lf 122608834773062) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 8117396148228301717546) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 13422100504) (lf 2214830097) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 9298122896727891165262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 6789032397843495747592) (lf 7449731119) (lf 7449731119)) (node (lf 3244369) (lf 8560199078488010473528) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666230281) (lf 112163273441296) (lf 22541666230281) (lf 22541666230281)) (node (lf 16107552912) (lf 8043744272225569259548) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 1004410480183771174) (lf 1728709) (lf 1728709)) (node (lf 113643749955258445950812216) (lf 6936723446222775697420) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 79724190736521) (lf 123158390014004) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558553) (lf 1135017069340753972) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353229) (lf 1004423675531460664) (lf 16980353229) (lf 16980353229)) (node (lf 2056439) (lf 6936741474914936373286) (lf 2056439) (lf 2056439))) (node (node (lf 10478020867438799962124) (lf 123159933640794) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138551150198940) (lf 113263389507662) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 1044957722653294666) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 9002893906963499352106) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 15032909848) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 1135030266030424154) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194345) (lf 747672310840082440) (lf 16175194345) (lf 16175194345)) (node (lf 3293529) (lf 882808888305942588) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309929) (lf 1098981670956924988) (lf 9518817189505810874372)) (node (lf 7046897705) (lf 123159664312344) (lf 7046897705) (lf 7046897705)) (node (lf 112713566560397) (lf 74773166751752) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 828737103596027912) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 89620666974236) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 13422297128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 891817740988891178) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 801717704855011340) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286291) (lf 113260637044800) (lf 1286291) (lf 1286291)) (node (lf 16644513974) (lf 123157516648502) (lf 16644513974) (lf 16644513974)) (node (lf 876647) (lf 122608163848252) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 846767994779959334) (lf 17249018097) (lf 17249018097))) (node (node (lf 14832607389) (lf 123154966315024) (lf 14832607389) (lf 14832607389)) (node (lf 1663171) (lf 131956429357168) (lf 1663171) (lf 1663171)) (node (lf 136904835899593) (lf 1004423677276291154) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 846774591849726002) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3342709) (lf 1044946171472969802) (lf 872488965)) (node (lf 1053944578863022218) (lf 9297969746852769595420) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 1004406080392364044) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114357) (lf 7305793433487435923464) (lf 16712114357) (lf 16712114357))) (node (node (lf 112710479093893) (lf 102265520603176) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859493557) (lf 136353133035560) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407790235) (lf 860288695843356722) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419772) (lf 846753701665669132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 15034024099) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 123158994042938) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 1044957722250641476) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 1044926379995037734) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 1008923973939544080) (lf 1269911) (lf 1269911)) (node (lf 12027736550504854511682) (lf 1080983771027472474) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 120953527591004) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 846777892263657528) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 1117002669220626460) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 1044957718492545036) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 1044909887320621064) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 109964250431534) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 1080973873409556526) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 1099000916571226162) (lf 14832853197) (lf 14832853197)) (node (lf 1056863) (lf 990868890010124300) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 138552156643452) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 136353133035584) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 1044957722384859206) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 7305757423382114566186) (lf 3440927) (lf 3440927))) (node (node (lf 4362346513) (lf 131948911853592) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147973) (lf 9298140911126400680014) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194287) (lf 7453115184498247565320) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 101162318168120) (lf 3162451) (lf 3162451)))) (node (node (node (lf 110510650499207) (lf 89620666875928) (lf 110510650499207) (lf 110510650499207)) (node (lf 30240126951443) (lf 1135030261869674524) (lf 30240126951443) (lf 30240126951443)) (node (lf 2007261) (lf 1004418176765280294) (lf 2007261) (lf 2007261)) (node (lf 136905775456441) (lf 747674509326467084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731940489) (lf 112162401181750) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136281) (lf 1117004869854494772) (lf 66524279136281) (lf 66524279136281)) (node (lf 9298167940976811278492) (lf 122607895412792) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023663) (lf 765703201487142950) (lf 2023663) (lf 2023663))) (node (node (lf 10478164998020038606860) (lf 131956429316208) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516151) (lf 131955087179888) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 1098989367538212938) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391789) (lf 891806191956049962) (lf 3391789) (lf 3391789))) (node (node (lf 10846928735012546469894) (lf 119860189937688) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 99740291233317385788735498) (lf 105015709261880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 6936741458422261956616) (lf 7852679251) (lf 7852679251)) (node (lf 3490139) (lf 8560199080687033729084) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 107758045757508) (lf 1335429)) (node (lf 1400875) (lf 136354475212824) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 105012488142856) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13724936101522781798452) (lf 828737105475076104) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7453250302387237781643) (lf 89620667170844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171315) (lf 131948912050216) (lf 7852171315) (lf 7852171315)) (node (lf 66526426882073) (lf 93464864358442) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 7305739392490930634764) (lf 16980598971) (lf 16980598971))) (node (node (lf 1482909) (lf 15033720896) (lf 1482909) (lf 1482909)) (node (lf 94905178124558541550600218) (lf 1117002670965456950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1004411581708681284) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 846767996659007526) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 109960826978320) (lf 270359) (lf 270359)) (node (lf 178125514752004) (lf 1135039060915486832) (lf 178125514752004) (lf 178125514752004)) (node (lf 1080992019110461640) (lf 122609640243282) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440961) (lf 9002893911361545863218) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 134148203937872) (lf 4630618117)) (node (lf 892971) (lf 1008908581581832220) (lf 892971) (lf 892971)) (node (lf 8781650092016033906830) (lf 891789698409218060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547829) (lf 8560172030501967134728) (lf 16443547829) (lf 16443547829))) (node (node (lf 918820095555379338) (lf 13423370280) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1499191) (lf 981902372551442472) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1004410480989077554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 882782498147827724) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48932092911641) (lf 113263389204558) (lf 48932092911641) (lf 48932092911641)) (node (lf 4362575931) (lf 1135030263882940474) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 1098986069003329604) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 1044926379995103270) (lf 3440913) (lf 3440913))) (node (node (lf 1237135) (lf 85766202163224) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 138553499156604) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389533805) (lf 127550597431391) (lf 8389533805) (lf 8389533805)) (node (lf 3342663) (lf 882806687940509752) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 981896879422521372) (lf 16040452263) (lf 16040452263)) (node (lf 16309248211) (lf 1098955282677751820) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 945830695786921992) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 123156980588590) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 9150422829054728552500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733389981) (lf 891817741928415288) (lf 121510733389981) (lf 121510733389981)) (node (lf 974943) (lf 1044912086343942156) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 123159128334414) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 123159127375936) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 1099000917913403462) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 8117414162626811232298) (lf 3178789) (lf 3178789))) (node (node (lf 123156108116112) (lf 112162266054680) (lf 123156108116112) (lf 123156108116112)) (node (lf 127556839325892) (lf 1008926177660452950) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911023) (lf 630578721870413832) (lf 16040911023) (lf 16040911023)) (node (lf 3293523) (lf 101162318233656) (lf 3293523) (lf 3293523)))) (node (node (node (lf 900799099506311300) (lf 100066497314840) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920815357093109778) (lf 98960341893160) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 48934106587207) (lf 1044957720237375526) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 6789167508031340363788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 123158390030390) (lf 1204243) (lf 1204243)) (node (lf 31339638497305) (lf 8043744285419708792884) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 882808887433527356) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 6789203551122010554406) (lf 1958079) (lf 1958079))) (node (node (lf 14832345243) (lf 138553499082876) (lf 14832345243) (lf 14832345243)) (node (lf 1564847) (lf 981897981886939214) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 6376063056) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440943) (lf 93465736773674) (lf 3440943) (lf 3440943))) (node (node (lf 127005875364007) (lf 138551887888408) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 860280996443275272) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 765686708812726280) (lf 16846332147) (lf 16846332147)) (node (lf 3277149) (lf 1044938474622943292) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 107759388000324) (lf 1335431)) (node (lf 10994736881380318601226) (lf 109961632088092) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 120960037978252) (lf 1099000913752653832) (lf 120960037978252) (lf 120960037978252)) (node (lf 136905641320629) (lf 7453331357280361742344) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1946296333) (lf 927831143905607708) (lf 1946296333) (lf 1946296333)) (node (lf 11363716799950966136882) (lf 113263120072744) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 990885382885965866) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 8117396131735627300876) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 136352529055808) (lf 1677910035) (lf 1677910035)) (node (lf 103916399583387) (lf 1135030263614505014) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 122608700489796) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 882796791798988838) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 981894679593959440) (lf 778263) (lf 778263)) (node (lf 13758963909) (lf 123159128408142) (lf 13758963909) (lf 13758963909)) (node (lf 1925227) (lf 122610311200856) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 7231970454783723536440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 9003056058540317540434) (lf 13221568645)) (node (lf 499725) (lf 123155771818012) (lf 499725) (lf 499725)) (node (lf 1513271052884099088) (lf 122604942393356) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147479) (lf 8560181037701221892104) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973575) (lf 15033983016) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 136354475212840) (lf 101717107957927) (lf 101717107957927)) (node (lf 191323345494106) (lf 1004418177570586674) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304224522429) (lf 891789697939456012) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330573028832560988168) (lf 119860458971226) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094124061) (lf 131954818023488) (lf 4094124061) (lf 4094124061)) (node (lf 860261) (lf 122608834707526) (lf 860261) (lf 860261)) (node (lf 3424537) (lf 7231952432688632627242) (lf 3424537) (lf 3424537))) (node (node (lf 1826959) (lf 1116978477548142616) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 8043744299713359953998) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211047) (lf 134148204101727) (lf 7584211047) (lf 7584211047)) (node (lf 3260747) (lf 891813887195267128) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13356032135) (lf 89619861864464) (lf 13356032135) (lf 13356032135)) (node (lf 1425552) (lf 1135019266753396764) (lf 1425552) (lf 1425552)) (node (lf 14832787653) (lf 1004400584578973734) (lf 14832787653) (lf 14832787653)) (node (lf 66528306077753) (lf 1044909887589253128) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813353) (lf 1135006070465888308) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 122607895183416) (lf 15101304989) (lf 15101304989)) (node (lf 2105591) (lf 1044912086612508684) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 123159665205334) (lf 14698373275) (lf 14698373275)) (node (lf 139100905971869) (lf 131956428636224) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577798375) (lf 111057050468426) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 882798990822244394) (lf 3326245) (lf 3326245))) (node (node (lf 434217) (lf 112162400288792) (lf 434217) (lf 434217)) (node (lf 127556839325832) (lf 1080987070233444438) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129722695761) (lf 7231871349203642138632) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178841) (lf 1098979471933669432) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 13691543576) (lf 1138699) (lf 1138699)) (node (lf 102816485367955) (lf 1135006070465789992) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 1098969576328912934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521933496) (lf 7453250294686092181516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1466515) (lf 112162669617210) (lf 1466515) (lf 1466515)) (node (lf 66524816023593) (lf 1080987067951743028) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 1004418178241675324) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 7305739406784581795878) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813389) (lf 79169132363792) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705601568) (lf 123159665246294) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 127550328922192) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391797) (lf 1044928579286925354) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981061849222) (lf 15034056728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439435) (lf 1004406080123928584) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 6789203534629336137736) (lf 16577880243) (lf 16577880243)) (node (lf 3162467) (lf 990895278289256508) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p35726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e43c2512f8d422bf2896c61522570e743d4882ca253136c580512784a20234116512580a6017c1ee512380be15b41e6469183ba1a5c348828e81af035c069802ca243149401090be8a0b1374282511fa22e17aa4eed11f13ba271c1738a8293bb0bf44ee511f93c62c2c1758a8e8e931e7c3a4511d8d2e0caa88dc223065544662b18598a22f172c2e48534906f20e441b48b39166445c4e282e91385445e18082ef150122ce18182ed05fe276a439d11710e60c04459511786060bfc43d51158ac61652889c053222300f4039510f849e08aa886c2570bce0982544c6df0dce1b024f0ca8913c1442e27e8651077a124a461c70b215a43f429a488d9186247c17e888ca2130e3c2d78534a20f010403e4b118a4a00840ff432d86e60cb2544cb1105fa0b9c5444b1195320bac58849e193c2274417289eaa20b00640108072a20700740395101851e00b4110815b065d43fe02981fea1fb15ac2b386f8a1f71a5c19650ad8e1642b24eec9dd05ca278a87cc80f0e5b1fec39650f785ae04bc03c50f583b2158c0fd50f381820932197c373065d43c61b98697065d43be0a98192a1db16bc04a822ea1d714f42bf50e98bae174c29a45098e261422873c99d013e2912872c49717210e6e29e839a873300dc1cc47a98ff61ea2871c5e90bce1be282cc56d20b110ce27c80d10865207e4228847103d4386380837ca1bf0e0c1ccc5430731437605d87090df1436e1c684ff09fa0f3286cc66f0cee1be23bdc83f0ef5435e2db8bb6a1ab034407a50d3841a081477e50d18a92151481150cf8216117215dc36f0575433638c87a2a19700cc1cc50c9871a016406d83cc83fb076402f825703f9431e15f9058a18b022c20250c382aa054420250c18f261dce4278772835706ac0de80f48e87211c3a140bb8d261a4429a40b7816e004c05d50bf83b207f285ec08b080d41660ec9058a17715343138594a173066c07150b782961292365c4ff01b61b2a85ac08b081142ce34c8457096942c602080fb005942be1b9869f215b172437c50ab89f2137c28250a389f60dcc35086f8a14301141d5509f8c0a042c145509b85fa0bac586508f8a7e0792845c55b009a0ed283ac0910a4e1494290823102ae00b23b0c0690e531d6438cc8410e51039e7eb80e704823ea438c82431d3a338c6728237211641d48508f451e060814708803b21461c86077807281cf039c7ea875d0e421ea42a7908e8e33039c7ea854f1f6e00e42a68fd91fae14dc28f851903ca08dc845909a81cf3f5c0738e1121563c0c0248559042200c428f8519046e422c7a2909f045a1d5c12487190ec207c2855cfd720eb147c28c8237211641d47a250a988463f2a853c44308e51a0e34b86f88cff1a0c36f867ea1331c2c360509184863a72846d0911e89039e0738fd6872b0e0c1ca40e7a116426428f851d211a3edc01f802d01ce3f5a850c51f0a3208dc85040e799c633941218e9d0482039c7d45097807603bc05a508d807a00e484c90971fb214dc28f851d005a0e743d487210eba42a47a2908d214e0792854cce319ca08cc7d4823501ce3a72853c29701fe3e1a1cec383073942861178f4481cf03b40c580fb01ce02c284cd099006a3a7485390a11f51429e1208fd6a14b02c40b9817f0381428e028804f002203b418f81c0902f20c440b5099a132014c84f8f02a1430144027801119c6339485040ed830a03b405850a181de02c40c281790381427e84b8fd90a6e147c28c8fd7040e079411b909b84820a5c84d8f44a1333f5c84c909d846e3d1284cc5190a3e01547df855700a63c0c3ab87190ec2011c10381f1049208b284bd097213215447db80391fae14dc28f851919c63394121823704823a747a28fa9045a093c1288f03040e07941488041031641ca84dc22f1f520c647c3508d8a3e145c103908ca133422c7eb50978eba1c843d48551211f3edc01c8383211d1c7e38f882b0c2d42563d0839ca127195409982d4a12308f47eb508f8a6e0e723dcc7b9107e1e82846cf03049e07f2845c23704863d140448e9ca113180c350828ca10f195409984908cd719ac33886f8a10b010c1d55083824a18fc0a0866921031d043fe883a80fb0224058407b80fa004403d507f89f2142283cc38f20f141f62b182c500b607fa83dc0fb023541e62d78095080d41c60029070a0ef022483ac24f045941ce08d802301f603c405840fb81fa03ec0e0506d8916195a831c57f209b41b43b046cb8bb210ca364c6c90dba1b2a003c1dd05564132001c0070006418a838c5f104e91d9e27f84328e4b1c943b347b58ff61ed2837c83f0f711eb638c87aca0db20fc404476b907e1daa835c7af0f751f5638f87d4a0d3001c000880b8aae0eca38dc71b1015419e2bf85110c2541962f882768f5f1c6c3d750638b420faa3b1c8410ec5418641f8760a0bf001c002844aa0bb04b4098802ca0b704bc095802ca0b3017c0ff505789f60fc421950558f12213c421437f86d60dfa829c2a301fe0a2a828c09f01c1413e827905105f60b8c4ed5051a09e2c4417089eaa09f0bd416e82f313c1413607f85fb0515412e0d381af032541260d481b103253e4e7c58f9320913a2e74582971d693e4e14d82931f253e2e14c8f8aa09341247c5c29d052a3e2a824cf85052e3ec2823c05700b607021cbc383072d) (ReplayFast.packedGroup 6 0x28b404f81c715ba0d2c383914d231a1e6c0cd91c78e8e059a563c995145a027c5638adca157074c38990aaa38b074c27191aaa3870dfc0b691c18e8e1e6a8d8c4e7083d42e63648471083d2b1e4ca81c722ea1e6c3a38739069e46c407190b9158e030c25e8af515de457457e51bfa3320e720a7c14f02a200b28cec145029646728dec1c10596096a878c15321e146ee34b86c6a373193437c51b78bfe1be28dac5c7049514163868504a367052419c816ca2eb0d3c8ba51b18182038a8d7c6ef04b546b60a4868d062d46ae3898506a3531c048d251a7873e10528d2c37f23471acc8d0c82b0f29467e1cf83e0a33b12dc57e51438e1a450a8cdc70d09c244da8ccc75f0f55465e1be9195a23605028c9d05b05ad464635084b8a31f079c15e4147828e05aa8c6c37f228a038a3a6c7430e99462e3a4884aa3133ddc740c2431d013a0e74182431ef1461e31086c0a30b13a48a35183873e10623fdc3e307e21fec57e51818ac645f28bfc3f1082945f602990bea17342e40b651358e2644d28bdc5cf0bd545e62b190bea2ef04940a051758e020dfa8afd15f160145ce0aa84b6a2e315b41e5515f95de457c8b7c4e322db074c281516b836203d28afd15f0e1a0da28b4c14b097a129634584a4a2cf084472851658976140a8b1c1d309be140a424c7911091457e5808aef22be45862708500a2bf2bbc1b49159160145761f886caa2b70eb41ec515983a6138c283515783aa455626d8506a2a70fc48a8c15f0d4212da8a7c3b7086a1bbc249514d8392452e383837ea293075483f5147873e107a8a2c7390f35450e27291328ee31dc43cc51418c621b0289fc0410171415e06890568bcb20842f2513d829205b289dc08b017120963ce8824a2731c5c3d0513783aa141a89ac1d50a0944ce0e98506a2371d043cd510fa16e01da126c5c7049944062b190fe8e77039439d85e4a1ef1f543d350f38d16128a870c5dd04d1432e3d48752a16f013c02881c0a15b0454087802ca14b068c402509581c6178c39dc73b1049420e2e68434a0ef00ec0589073803601ca833c5472259145640e8514a0a317342f549e1876e124a3fdc68b0ff5230e0858605051922ce0ec88c2911b077488048738a8e425242ac04120e5214e02090a490a314ec833484f86ea43da426c4972105211e0e390508a0b13e4282484586ee446a1cdc0330735210634990ac907f21cc446483983b2443a418c37121e5208e45989e090170dac87047fd8706432a3fdc4f3216d1fbe1c2880a81db00ec076479f83b641da1c0c36b0701092e1b8824a87df0e1c1f743af870a0eba1dac38507690af61b782bc849b0dc412643eb870e0faa1bec36b06f90dee1b5837a86f30dac1bc444b8712112a1d8c38507610ece1c283b2888f0e24223444f8712113a224c3890891129627984a48e9f1e7c3a7479d8f3e1e723c3c79f0f0d1cee3cf873a83471ff40d147478ffa1d1a3e0c7fd0f811e463fe87ee8e731ff439c47418ffa1d02007c791001d1d7e3c8875e8e671e44399472f8f221cba3fcc7fb0ff11f9e3fd87e68f971fec3e547318ff61cc23ebc7fb0fad208641188208ef3208c3bc477190461dc23edc8390fb520ae42388448fd7211c3f5478b908e1e2a3bfc8470efd1dbe423876e9007213c4014723909e1c8a3c4c84f0f111e064278780903b207441547f7903a1fda3f2c81d0fc91fd641887f48f8f20c43e347bd90621ef23f0c8410fc11f1642087c48eab20fc3aa4717907e1c5a3e7c83f0f9d1b6e42a86da900f214436d480590a61b6a401c84d0db5145640285149003200c28a47ff900214523aac7ff0a291d4e403851483471d4c0d147518ea2068a3a7c75503451d2e3a781a28e471d2c0d1400f8e46003a38ec71d001d1c5e38b800e862b0db418a431786da0c5a251c4f3094511f627a847c88ff13d423f448389ea120a240c4f50901109e27b8426884b13dc21243e9870e0fa21f6c38707d90f9e1c383e6889b0e24226512783b6449a88ec3732239142627c8508a1ff076487f510983b6442287dc37321f5431e2b690c6a1870e3c86150c5871e4312867c605219d42d61c790b4a247074c855508983ba422285ec38f2179422e1c2908aa1430e2c850508587164212859c4fb2165096e1bb825a886f13fc21b422983b608a2116c1db045908ae0ed822a87570e2c1d544b189f612c2205c38f081510161c7840488070e3c201505383ba414a218c4ff086110be27f842e886b13fc21a42d386ea0b4a16bc37505ad0b661ba82d886630dcc198432b86e60caa194c373065107fe0ec81fe83f707640fd420183b20802117c1db045d0a1e0ee828685170774145445d872211720fcc1d903f10f2e1c683ca892b13f424a449389fa124a248c4fd09210b461ba82d085ab0dd416a428f83ba0a3a144c1dd05110a360ee828c8463076c11843cd871a0f321e4c38d07910f161c683c4878f0e341e34407871e101a204c38f0811123627e848c891f13f424750578b9a415a25cc4fb097112d627d84b4896713ec25944b789f612da281c4f90a05140627c85008a0f13e428350ed871a448a588c1db21d914ce2998b10a10f13f4843509f83ba427a849c375212541f60ec907c8e7f20e439f41fd8ada07f23a6c74d034544c62a685950a4618e23b4c8390ed11f763fe87dc8f0b)) (q (ReplayFast.packedGroup 6 0x1340f852d78ac64aca96ac24f217d316e0408c5aa5a708d46fe52d18ac20f22967c28d0faf14a4117477d8fae1df2966c70f0cf24b2e37785eaa593112c00583b4a58f197424c52c58d2a12c2961c65d0af54b0611692bf8a4242fa95ec5af08114aee127822ca5730c6414652b7810216841f552b58aae012c1d952b3857e07fa958c55923f54abe37386df255b18cc36152ab8126025419752118caa4842954c3c5079a01541f04dcb806a00c46e552a7a1ee0e72952c1e503e61d8e3b18758a54715242f881e504ea1dec3ab5273a2ea1c8c3c951c38392470a92fc0f90be61132925c79d1079129e20884a68ccf1c14333883d0f3a0e02680c705070108c6118854b0a8a34c267ac01b016933c601d927299a3005401180b299130e74642d0f70895315627a844a97f70124866423186e60dd492591f10a520a9c5fd8c3119ea08c41198c8897f70dd41b991f105460a44610837700723154417875f03ca080c5fd925f185131561ba837323e20a8c148924b0bda001c6428c55185218543308c44990b0dd41b991f1054e0a8c148924b0a5209ac951823119e233446428661193533461198cd10cc23402678c03918424a94678423186e60ddc11852a386ea00e41b991f10522308495192a5840609ca951c37506e647c41518291249617b4135861519e12fee6108203040a2fea950c65f0c29316e25083ec98431bdc3728c2118b54a7e2ab929d8bbe15f294dc06921f215f2835cc89046e34c2001c423000641ac83452998aae15f294bd06b07d533c61ba8cf1000e32ba94ac5f90a694a4e0c580b8a5230a6c0f250cd80660e748668068a51f1eb4946c7a107394a2e397806aa4970dcc1ba80ff051d29d69258a74a513012c03551bf8a5218e2584c03904e746fc0f24231811208c2138c37306ea09cc1388b08a50f0dcc1bb85af012a08c2942c031052e423a93bd27f1749308693b8c20a50700441d552818b4a0faa93fcbb5092e27fa93ec3b5089649ee3ea87b2a4f3152414b81e4935f125c4d7527786ea0ddc87a52758b2219e2939c075003602ca938d1c102d549be106926d827201aa935c557075d129e25390b4a49b01541e54c79810616941f64c5b86ee4932610cc2118b608dc63c4c21a4ba3082934c10b0c0a0a3a933c3d524cb00fc1d552638d4a498608b8366a4bf03bc12f525d86e60ddc92dc089045149662ab804b076943ae2ab90eaa4af00e41cb52558be603e42255253903a1852928c615103a1d6a610cc7904863082927c5f10c2949362f58260a497492c17282eb13a9492e4e082e714ed11fe24b847ea4930db43468802a48f1e043c952458e0e46360e7918ca4872e3c5bc8439134146de30191b6a4831a34359523f8e2644da91ec6df092548ee0d48766a47306bc25c5237815a07440c95235806208342a4829b0e5301ac39481e4a4670124019806b219a0e5a918c15f0d4212d2917c7090c4e19f2916c7110cf948ae06580cd005948a626f92278e2244ca912c847244745141c0431582921a3418a52218ca60b6290fc71120fd04a63218129057946b61ab8219235911fe092863f08fd487682d802d04f60b52858c08903b642c290dc64105de199290cc2ef0246190415e50d7a1ae2eca90bc5791fb9411690b8fdd0cc2411290bc65d0cc63f7a90ac9f1242743945bf521182661252084c109020a0702907c45109190d260e683490e020bcc1be520d86e6054c0e0520b899a141a904c153065d481e0aa83f7096d481627480af0752107a56ec22d0ba22b72901c5d901b610d2860c3170f161e5285cd0b907391dc63b882468497430412550f186ba43c22cec15321f5166e2cd85170b39480601d80b0a3ff114424851fd8e7e04ea8fdc04903e547e62d6822ea3ef1a2c35951d3a3a605aa8fac03d00e947ce09582d0a3e303fc14351ef8266124a8f4d1e923db114437384b4a3d70e441c784b2a3d31144259849107f241728f3c01d023547961f891dca3c7027c84a51e182b207028efc74702d5477636e86e123b712dc8ecc1b10ecd47568c5816ca3a71d1c3c751cd8e9a05aa8d5c041016146760d884b6a32b1144843512f8e661eaa85cc57f1e271c6c3d14b07815a42e2580d04903262c0407a4b0583a646aa580c03d00de053a0cdd1d3033645b45804afda32a0e0257ac03d216e00b24cad0b700e5066e0cd899523992bbe71382051e2526564ca8aee95cb1cfc3cb8380932b139c4ca8aee95bb16bc3b34a2d83aa14224caca2d15ba072458391750f361d1c1a784bb099e2bf4270c14b02d5066e0cd84e116021c3428044e183362bbc2708b0083372c1c577899523a62c040cd8b050ff71c4c280419ba3a62c045168add039245d43cd87470f22066c21c8af515ca02643fd84bd15fa2b5e1f885030a02069436e84b68ff70d3c0e487fb02da46cc0a5919d225e2b5a572c19b08722bd457291d3145a475425e8afd07e2475e1cf8416a3ab066c21c8af523a628b456e81c922ea1e6c3c887fb0835474e58084db15dd11e63c8814b0d16068c23c84a2a3a338ac1028f16a39f05542668192a2530754282419b95de44a40cd91cd9602472e0ea8502a39308dc7a9515f8e161b1a0cdc19b160245bc5774ac79c9e081c6f2419b932a457c516809f158e2c1c0cd8b050e162b741a58ead016e4584580419b932a) (q (ReplayFast.packedGroup 6 0xf960628da9006e14f41ce87a120de35c462d87ab0e5e1eb41c186f10dc619e45d884731946148c69783ad0eaa0f9464083d72426353c60f8d6784224a226a7c03d1423014c03c43e589f213ec845844b092e0f945084d2f89fa13fc9548d569a1314f428885590aae305401b84fd09fe0e743d3881d0c261a9c674cc7d21da354a60ac4fd09fe32048768d56976300dc29e8383013213ec60a8d71073a1e848378c5b0eaa331420b8bb0998b13e427f83e517a5328e27e84fb25e5316e27e84fb0a2617b462d92f31b35305601b853d073a1e9c40e8c1508e5313e07f828c982b14f427e84fb0722433c080845d0bda184c30a86a717070a5c6654445898a031427e84fb1aca36d4040853b182a11146958b831b1e0e448678cc31b3e17c432e829722592e0e6b284c5010203146da8c15214e11160628db50a761b8c37884671b1e19e46cf865d17e20e1c27c84fd09f613fc5c184771a9643b49918c7318260124105857f10121c5c2228be4970713f45c1839f175130565f88001000a00dc0178d2b1826119c9918d8f1b3e352c2f7847724f92fc627e84ff0ab2155c63990ed1a95284e250925e935f17ec07f82ab0519131623484710486026420e84f909f635b46d88d9709422eb2062c0c52625031e00a9102818b368406280c708de36b2063c0c509f613fc4d787a10f9e031c26284690082364c23b8bf11a9e4c6c08d44c5935e1e9c3fb8163098a062c68486ad1b71031e4d787a10f9e01040638bf10236062c5094bf1818a06ec37882ab056218bc6748a6d85aa208a063c0c508d2364c07b80ff018d284e9958db8935f26bc69783950a8636e24d7c47101891ef620890c4889701342ad83b2818f33142f9844a818b36843de80c51a5e36f437586e309f213f40638a6d08262fc2063c6f10dc619e40628d2f018e13e44d747bd818a34bc06386e309f21bc46d086790f7a26be509839f21c91ef66de80c51a5e1ef46d086f10dc619e499689af1ace1bac27c84fd14da10345f8cdad1b721b043538be094db13e427e8ba4935f4c8c6a780c7135e36b422f8d9308ee29b42118d8094db13f427f8b9b178a0e7c90949af8942119c6c947bd8dc61bc46d08679182a313c06381bf09f213f40d68d8101ea037c4d7471d8e3a1ef495b40c580720312534cbb709d62962062cdbd265e17bc2a3839d0f4e207406384f909fa03145368617194636b46d08661092e33a45d28af909d24c545344a6d818a4cbc221839308e636f430780c709f213f46d08497174a139c5f040c59b7a4cbc2f7932d0a8e0e743d3881d0f421f3c1c180c717e21b8c27c84f10de213fc3098615194636b46dc86a91a12063c33c931101ee112c0928bd314da03140e2814b23994c46148811b00824c42998c18f06d14cbe9968dbd0a8e0e743d3881d09fa13ec6c98391219e33142f884631b4236b49978ca30c254cbe6d68dbd0be2031c24b829709f213f430b8af9097a045c534532d818e1b8c27c86f109f6368433c8be509f213f427d849717ad2136181884ca6570904684532980aa436a993c54307294c8e27e84ff26451c7e38f87a6a64b4c24239532380aa0f441e35321873e2e1a98fc0dd04bd4c76294845ca61713ec27f9303812a16bc20553018bf60a32063c0c71b41283e00d80b0818f4c0c6de86f10dc619e40638a0f09d24c0435284f9261626f450b866119d24c5615683571a114c0e2378a0ea6034c04063c4f913fd031606280c70e2d4c0650784f909ce2862509c6e309f21bc46d0867924fd283e5098a0f09f22862509ca1326024c54684835305624c0a98acdad09f213ec5079315260d4c461218c4ea61f46843574a139b5a36f45098ca38d4e36e2509cdad09f213ec50793072622062c627930f260636f427f8a13021e0a5c66293091b2612846b3931d051a14a4205809519454c766d68a0f261e4c0c6de8297198a13e427d93072622062c6278319194708d46515311a61e4c0c6de829d1a114c3e6d684f909f6283c982530989fa13ec9754a0fa61236b450784fb09fe4c4498c846908e236e46d08d931a5e151423b8039073a353c3d0930f0f9e4c6e011801d01fe436c662852124be102c2508d66a6331bac37186c0a62f0c641b05311a6224c560c59313989e090c6dc53118dd61b8c363530f89fe13f48768c77023600f460a9233840a48ca984d30926014c3631a86c4a6131bac37186c7055e1b02980d3010dd61b8c36086e30de24c0433d8dbd09f24c24985ca1913b2183c50b53099b5a13e427d9305822e4c1a980cdad09f213ec9809303260a18d4983c9bd142212f450c5305a602045c981c4f913b14c066748a0f037613f437884ff052633140038da108d20b5c8768d9308ee353a8dac0c923694bfe37586e325fb18d4360449b89364bee3f087a2849703242e3824aa5f31c1c2e081cf087217962f28380a5ef1c1c1bd4a0f89f213f450745e58bca1e6297ad1a10d61484e32c84f909fa484a979c10108b94bc615f8306a5df125c57c52ed8bde17c46218c2725d70e4486752e9987243b461152e78d42057c19750718a8e209c416877b0f5241c41ce51a58e021a2c8d2517180be45c2972c35b21f54b8e38786808d071c2c34152e19e2615f296fc53d25bb198c104857ea2d706948b549b18e2244da4d7c9af13614b6e0ea921ea5b3) (ReplayFast.packedGroup 6 0x4d162d085b8a673349c1c48575075a15c41f28c3508d2348c23b9339267f4cbc1ee533989f213f45bf53338bf618e294fc18b220d433e98582371849368618c82289837084460d4d09849e0c648be8c6d8a4208aa635c7550b3e4cb2611c2af06212dd63d1871b253d15d62ba8c7092531a942774575871215c4636892918ce13f427f83e51846119c9918c6f18d611dc2ba8b74925331b41c4806d0dc61bc42b8853d00720f94611892918de11a433c90cf1b4124a61c284fd08ee24a4495839d0f421eb43e78d09076a1d5402385ef0be6320462f82ab266531b61c483ad0ae231b41eb52e980460054058400180020e72636d2e918d631b41c452e987120eb42b892c907ca308a964d32307ad436e23b84a116f931b627c84ff18da108c1cf8b9ea19f320432e8c708aeb108c636439b873e02d21c4c5752682084429f84fd09f60e249a28391219e11a42339347182a2ec414b8b08871315c41f292e90aea4d04018853f00da0e241cd8c150bde4cfc63492c90eaa1d5c6c99285053a436c9a3852326714b262cf932d259234ea99fc4fd09fe43b41cd8c150bde0e242b883e525d214fc0368c7d26921d54404933ea693167c2d0932d18d50e6e1c4839b08e22ec21cdc5752682084429f806d09fa13fc1cd87a30e364cfc8768d53253a34fa99fc5752682084429f806d18fa4a746364bb189fa13fc5d84c5d857e0c222bac57509fe13f4876857107ca4ba463e823704823174631808901de4cf60c591aaa59316943cf8c90a1b70a5c14d9347267a0afc8294ce98cc642e2262c20f0a7e00e40f2875d0f5200e42624cc5807603bc03b457598d215c41f2932f25d101b62b885550ab2155c2ba806d26824ca46348cc5268e0a5c60a8d4f08e20f5a662c5550ab2155c0369341265215d4662933d26920a6460a8cfb135e0c646748d81846e3242662d3291b0101b610885550ab2155c0368c6921b64d1c2ba857107ca4ba414a933e80db15642ab90db268e4d2c99e92c900c615d428584fd09fe15c48768297052a0f9460a8cfb25d233a40c58471198a0f7403692131b42189c6d6406d80620e743d5872f046e01b464880dd220d4d2e1498574a1b74b2403185750522155c2ac85550dc613f437884ff0ae24d2c99e868102724d2433189f5182a17ec86d90ed07ba0e7c50150db83761bc463482d721b60074145534b8aae15642aa857107ca4ba4674934b182a001c15f8c6904824cfa9a5c5710ab2155c2ba8555053a4ce29a3c4fd09fe4d1a9a4c29b0aeb155c2ac857518b54d0e01f8a109b2708440f24d8198d2014c95945758ab2155c37885710dc615d433c8c150cba36046c98cc49b031974285851122592fc631383688aeb11c46628bf10a161bd437184f90ae20ac458485750bd62bfa5f8c5590aae4d249a2933d0ae2083c1f292e90a1614445848cc5264636042388c152686209c41787cf0ebe0794002844d094211b45f853498ab2155c99e8c5b0cc6142c288846908ce3054662912d807244b29a3ccb921da317a9a2c4fd09fe31bc8768d42a687142c28892a0a68313f427f8c0521da2fd299cc60907ca4ba437186f105220a6c99e933f18d20afc99c533f808213f427f90ed078a436c631801b00aa062c8cf80b8a67b13f427f8cd921da3182942c21125094ba627e84ff25d14cee8308726861b0adc186512b8c2e00e489553398cf20c2299bc08904594cd60c58daca667010437581b501fe26bc0168089065e062c08d472980921ca2977d2ef13b14cbe0779112a65b13ec27f808b08154cae127825ea64713ec27f840f21894c86404857aa63719745c853159b8236d43568d12a6270bcc988c13d22360df26b6cd6d0942365a964c5590aae316a95ac6a70c250f961f2930b195133a627e84ff0ab2155c67452a98046046a93ec29106c132a612182351951473607f811aa20703e413b50e58846112a789cf1307392e0e2ac8049041607c2262c53d07390f961f28243098a08fc68744c588c600d40c7846f08da365c6e085ef0666031469a853f046a32a41ce87ab0f4e1d7c40e8b83055a13125c1cdc121ca36b41b086a506322e0c30b50e599de031437186f11b8219ec32f829b033536f628886149b5b0ab41b444c583761bc4148908f041e081c1088c8719a631845fe82a700a6093c16a81f8888b106427743e5898a0f9422286e30de219e46c94445888a13141f28dad08ce0314872865d1b16128427c84fb1b79439627c84fb1b3612846ded321175936e66dc865f0cba33926dccda90cc633ca6d6c0c51ae236b46c9865d1ac136b637186f10cf1368627c8b909b2713e45c8839f1769360627e84ff0ab2155c63590ed1a753426289850f2591331627e84ff0ab2155c5d8cc6721da345a1f2c445098a031437186f10cf20f9468d8d391a4e19746848c671762156432e853b070e12846918ca3198a17b43ff871b1a5f081c2bf4d099a72349c32e853b070e13f427d84ff21da345c2ab8bb10942348c1c890cf194632dc66285ed0eaa209c14b8614976313e427d8be487cb1bc426286e30cf21114062853d006e0e743d087ab0f5a1d7c1f28bb10cba3424103908f052e4c946604d09818a13f427f8c7121da0f5c62d8c711ac2353c60892b5084635e25d8cd091761316e27e84ff18e243b46a343e5818a0f942ac85571829)))) (q (q (ReplayFast.packedGroup 6 0x7241a3943b2382059aa31c5a7080d518604380850381517e02180b0a8bb01641e4545b8b5208b2a2cc0910381410e14d9042a8af05cc05c545586ae065a972c27925ca06bc16a545387220e2c23954518022006c05c540b8266502c16c542d8b9208ac116835b012250b2a27c1b106611396272923ea89b006c1e4544b8b5208aa3eec7dd0f35512625e8b48a88f014409a538786b20a049c3413d824604f2a22c6350d85510e37086ef24e951063e0879aa87f15742cb543d803e0f22a1dc1c9068e0df2a1cc2f3033522ce37b86e90dea1bbc88b88b303b60774a155249a4921e4aa1bc2d505a604bc85f543582b608b2a19c4e70d8150c637486ef050a50aea1582d8a85f114c248542d8b921ba4196832f03ba0a041168027222d50ae0d78330a853115c1f884b0a84f010408d53918c6a4e42a12c1d903ba0b4aa11c5a9266d508637486e106be1b0aa0fc55d0b29474e18a83430292474aa0ec3b728054b262ea92c8a8370a0419654198032009c05c541782be0d9a840d081110d4c460e69310a82b1ba437784530c46181a988c3472621504e15686c2a823114ca07c491091a04c41e4540d87220e34246540b83ba0e443028534a81309f416a54078dc21bbc30f83050cf9501682e8492a807114c246540188a6421a9ffc08d0459462e345814b0d62462c0b55197824a465a9fec4e9083d4fee18c822aa7f304cc16c53f78dc21bbc33c53f59da2197c76a53f380aa10c29f8c1a509694fbe26d8500a7db09e497253eb835e0b629f4c12326b544f619f913c890318fc24050f9809643e494c53e781f604d29f2c32503814f8e1d186370aa54f8608381c0a7bf12ec20a53dd807200d475d53db82660b5a9ecc03903c94f5e00e8074a7ab00c401a8dd6a7a70d7436353d1806200e46f853cfa4ae405296cc55b25b14f360d38492a797069c83f53c9820e4eb2956c1c9069e202a3f5c7eb0f29065e0a591d523ed05be0b7819502e1050e37486e1255904fe0a18197027d4f1e32c859aa78b4ed402f85d9269d4f0e274841ca7831c148cb49e9860627a29dfc05b03fd4ae615492b8a32f07348cb539d810e4e729dec4150169230e46182d8a777014424a53b98b6e2dca9dbc15f06614ed602f90bea737016c9cd53b38b6e2ac29d8c55917064136826857ca4331c140e69218a75f07341be924b0cd14e4637486e127214eb618d828ca757133c2288472827b1cfc09e53a988c212329d3c22d274b004c00d8078a747190409190a4a743014c02882d8941f0044507539fa0b20f629cec17901614e36020938ca7370b140ff5399892e45da9c0c08702f202e2923c0132701486690c924706f94e5e18f822ea72b064405b539389ce13ac05b50f9a1f201a29c8c4dd0d814e3e32f9042a71b062c08d802301614e2e084845ca7130f4c02a92d0a70f054c1965385882242f29c1c08901694e0600d8074a6774cec034537f807602d29bec5f120cd4dee02a83c8a6f34b841ce537795360d5c50e4e5d8d563972912c01b045921ce1c18872a17314f485c4b07839e4892276c4ed160d4a8629d92a0a56b150495a529d8a724a72951c29725454cfe083933e9b2714fc6c9537581de4802341c3730d054b7e2ac92dea6e700dc1ce514189ce4502958c20b2561372e01c8dca862b0d0c18a537189b6140a905c1d32415481e26b9206a2eb07248ba51cf83a6473a422c69f10890e661c18398a6df03448414c778aea31da9b6c1dd03b64dae1b1936986d2054c19853678a7a1ff29b2c043081e44ea9b1c54707392c060e88b00a6c30fd406a8430a3df19548f7535f8aba157c37c52d58ac64b52933c54f24cd4d762a79084a6af134c9ab535b8c820aea9acc4cd16094d5e228935582aa12d29a9c6ef0dd2181c88b43c780ba0f1a9a8c5a708154d3e2b283c8a69b01640e0534b8192171c213534983a203340e0533f836a06cc99cd1b70519221e0e6813c910b2214443853492f707240e781cd12f51f4e3fa87d2853f09b414f52c98ba214d256bc4c915ad4a362db86ff0bc5484e044822ea3c31b8437486c0a3671c2433c50eb89f647826b8c1d1015a43526b3c62f0cfd33a60e491b299bf35c49858cac99130e7c03c43b588e20ed21f6c39f16f90ed61c4838500da15c499c853d07ca11a41da83ed1892369c6c58cc1007217cc6448755251932262cf85a1265a35821f6c3b50ae211a41f293390a7a0e241f68c27188617cc07c8477183700e464443ed876a15c4234838926720eb41eb83ed071215d46a78c1a990b11dc2f980f91909306e29e8039073a1e843d587cf0e5e359c6068bf916eb11dc92a43ed8a7a0e242ba83ed2426353c5ba8c0b901e1ea41ca4b758a7a01b4875857b1836177c1088c0a87db0e242ba83ad0ae24cfa1dac57107ca4ce42ba8007135e0afc66f83b50a7a01b46158039041e33a21dac389075a4ce42b889af0aea001c15f846916ea337c29e806d25924d246708cef19b600e423b85a1073a1e843d6906f076a00241f684a108de339a9a4d3390aea001c15f89af19be198c29e806d0072083c85c4cdf8a7a369c6728039041e0e743d5875f03ca0a6411b8d03063232725bac6f10ae21b8c340853d19be369c6728039041e35e45ba90de99bf13e466f86631721337e37a86e30ae217ac27e8ce119de337c23b85df1701) (ReplayFast.packedGroup 6 0x556617f830313c9555e7e682071e01555674d823d1e85554e750823d1e9154ee130951d2a9e54eaaa8c5b90f8a2052aa7ce812a2a177ca9e415582aa48da41fc6ef104620fca1282d304fa43a2846d08d1d3955362018096aa970bf45015549802a007403c5547846e3db2aa2c9711112125c4ae51899cf252da740ce81231208d47695391a722485289dc4112275550e82082071e7139ee12182371cf5550610392fc9cf3090473c553f8b4e100aa9ec243046e3a12a9dc949128e43a2a6cd4d91dbd39e612182371cf154e62ef94b8aa6f3c5c103900aa817502c8435535802e007c03c553380aa4d3aa98cabf1572125c4e645db8aba176aa97ceb1046a3d62788d001040e3c42a96cf0f040e3fda88dd11b06f153860299504a88b06bc25a47f58fea1e9297ec54b16114b9678682071fc92c96077814382862c94a098a2d0bce173c2e592fd25ca4f1670a8aa2a5cb1bbca7093c50ace47bc972921528963a0e7419444a5fb4bf459285e708da0f82a09c6e90dc20ac4a09552b85fe285a2f1c1c90bc554a60ea90d48acf159c0fd5509aa125292a93cf11040a38925adcb5b16c154965478aa505d22a0aa91ca8f154a0c044e345e38bc65292a90c2371e914bf637486e125f93a0611b8e80aa3f536c6e25519847e3a1aa8bc53f00961d82542c9c915220b9c54254df955e2a441748a84964b5464592814301ba1bbca6f951d2a2e0a44a8f82431b8d547ea6a8ee5047a3992a8cd5192a3b094c130551baa3608341018deaaa37385c1028f08aa332c940a194df2a2a1bbc0a19517a9a653daa8acea3046a3d2aa6dc24329b5544e72c82071bcd2c9637486e1164a18a4a094dc584863712a6dc20529b5544679882051ca1543e72d82051e7151167bc82351db12c960a194df0dde2c94a22550daa1a3cec1028e5eaa1b08441038dea964b526415082d9061d28de51b8b24aa132094a5154f7a93253da8a5d14b0bc720942f1528181064a02a76c2051ce550561878e149e1708341028f0aa677012499d4dd59b86081c6ea4143a9da050ca8486352829542e4e48aaf06022a42a84c6e90dde1bdc37a90e307c153f63d39256a83300cc9be41438c6a050ca0ac6e10dd211b43604143a9da1b840a186e9282a50643615415828653b4a0a94198c52507c1f0541586be050ca7686e10dde53f42ae85950cfa0a84a1994b128a250641ec82610bb243a4a0a9476a9fb0f84a764e15aa12385410782031bd13856a7e8e14aa13083410882051e0d541e29f85450a964082a82c567217d540e2ec8260a9ff159c12b90bea9fb081c6ed54218066419a0a1d4ed0746146437086e90c661b0413085d901e2537c074814306b6484ca10853729da037437794950b1e0f64a7e9477055a4f6c41194ff2a0337b411b8e16a9ff0a44a6b94faa9fb1bdc37a801b003a0174a2881c109aa0582a7dcf09046e3b92a6bc20529ad53e62f88616a9ef0b5c41154f58bde185aa79d4f31c52081c6ee54f3840a084478a54f18f720faaa6ac20529a953b6a1994eca9df38441028f02a88b1ba4a2254bf867252faa76d39116d953a6a7194e8a9d72ce417e89eca9c70834a7154e99e02081470754e7861e0a849fc54e58ba242d4a384ac7a9ba2b1aa71c2031bc9538631491b2a9bf095c13054dd842208147974dc5846e3712a6dc2371cc5536611a8f7ea5a74b4c6eb54d780921d82a1ac5a9045650d429a4e83846e3a0aa6ac04929a1534e37086ef293d53462a2876180621d840f254cf9eca08cc7f354cd8466400aa65c04b00923ca2a64c54503c943462a190d0a98f08dc77953679c56402c7f3919980664d9c8cc8d92964b2c9451f54c5846e37b2a61c2371e7d3c9e02580491e4d50ce37486e10c6a50caa4ac6330aa528ce5198a3b067e2c82a1dd495287553063b991b4964b0cfc5924a3386960cdc51954bf8292470aa5ed00304863abaa5dc2431fb952e61218eb0a96f3acc11a8f5aa96b1b848a454b3867e2c8aa58c017004a02e2a22c6e1288952be5258ce9165152b60e68888a95707340e489b8a953108c49354a78a962feaa52c70707012d6e5ad849713cd178e38385e2a86b0d6c1409434946f0d2c19b8a36a9471c1c2f054a18c5219eaa4fc6290cf9527638385e1104a452aa4dc0a50156416aa1ad11d286a43eaa4cc1a7036e03d223ec63f08f9525e1c6838b07b152560e681c913792cde59b833b069e28da59bcb37067229ba251c68b029612f4251547582b251d2a49c6e120fd524626886c0a91f018c8fe41f3809a07ca988c4972621523627a863f214945ce2669172a9031c14a405449a80a485281bd44916a126160e681c513093f467e6865d1fa140ce7e590370cbe40caa45c4cb0d814f369e6907ea91300ec03a54878e8e05baa0ec6ef283a4b22a42c10108e5461e37486e1230d520e13691d2a9031bf45b153ad8dee1bd437782d903824eb437b86f502064f82a3fc70706f951f6382837ca8f728fc592834316c53e6e14a8f9a9f1f3e3c14b8ffaa8f30cec5194bdf97d2285424b8bdea8ef15941e6547588b212e2a39c5fb051551c60688430a8df1c145af40cd819a01829d7c705275d51b68f79214a8d715941e25469819a04bc0305405a81a5012a1dc9e7038a28fa988c125262105c61a3943b238205c28f0c63123c1519e2a190cca8cb)) (q (ReplayFast.packedGroup 6 0x13dc2ef843aa1ef13d432e839525f61262870c4f7072a1e8c3e2843b0bbe36921f4c4f709e60fa26a0cd4121c243da935c18d235543de29b87fd264e3062870c7a30f8a14dc27b90f71a9310ec06e90e09a83113cacf853709ee13d4935804700aa0e543d087a70f5a1f3c3fb83b11b7635bc6a084631a9149ae9359110ab3f49ac92b87a10f5a444427b84f5008e01541d88d50a4d7037429b90f789ee10f46dfc7a5072936ee2f784f309ea111a6d9c05325a91f4e27984f50bde35bc3e984469adf13cc6b74d99811600b269bc4f309ea17bc69b90de9adf1a9c25f4d37a1ee111a688c7cf0fbd3336042808b0ecd31fe27b84f30b420f9a60ec0690e5e1f323f9c4f709ea49aa1f4c08107d1113e6df8c7f1a6e30746b784f709e616841f387bf0faa113c3f9804509ea11b42338db31b32130425f8a130892058c3568ccd01ee3444153811a889f13dc27984f520de1f3c1f383e90a26003422784671b31307663f8d3708da307262bc101005930766df8c7f1a6e13cc2338c1d2462315c2ee85df1b76153cacf839f170e13dc27984f50a02140c36f86e10e22069c0d485930922158421a8bbeab3f13dc27984f5175a2e745d190a10a060edc0d3848e98af31fc69b8467183a48c42798c57175a1fec5d74c5798fe34dc2338c1d246213cc1cf8b870ff62e2260ecc7f1a6e36fc60e840f0486315a60ecc7f1a6e36fc02284f7183a0eac2a78dbb0bbe35565b78b6716da1c4c8284c1d98fe34dc2338d991b7e13cc27a8c1d0fa2111c2f6959e983b31fc69b84f709ea1ebc3e2843b0bbe36ec93383cf183a355402583b0ab3f36646df8db309e613d4224925f2b3e03dc66682a7051e344436490870d5a2eaaacfc4f309ea1124223925f01ee17b41468ccc98ff13dc27a854b2b42307463f8d5500960ec43d687a10ff932ae27b959e98ff568460e8cab18fe017c1c681d909ee13cc92b87a10f4641bc3e787c5087a037c62b80412b4600b403f808b07d235baad1c4f309ea03dc08084491b31568601e84f724ae1e843d187ad0f8a10f406e807309ee13d4023805507623552acfd2570f4a10f2ac6c4f72b1932ae102959d01ba037c62b92fd0522152c01984f3073a1e9c3fb938d1a220d4411983531956130c883818d1b6556762a5959b840a2fea13ac5f304e956660178068ab2f0dd432586f8909b072c033884ca57b025495e559180be564291dd23b0a0556562c585850a69564e3708434a08f005c01280b48403411c10055918ada0f22ac7c651092547e619091f88c03148428c85988bfb18042fe86f8ab1b495c3d2843aab17158c0ff5589838a071c4c05055a0aa0c5aac3c9ed133a019c54e558588821e963e387a48beb17dc2fa86f8ab07071c1ab809f02d950a634c9428ab031a5c198557f8d3e16bc197557d839e55ee1a6837ea3c7071c8f155798b2217aa672c1cf066e0dfa126c0c90499338e6728ce3038155de1c095758f2e1cfc44355738c8e191429a40e5839e0392ab8c63f092e19a2ab7c4dd0a0155b63248678aad71924ab4c3b713c2559e0db8434aacb164497140e5a4460392240c125092e1202ab1c5890b1e02eaab0c7090d81557e1db9202aabb00fc03c555b807a01e2aacc61b23653e1e7c382971fb155563248492aaa70d64904554f8e221402a35c3c528d615a437c554b8e22141aa9dc1d904b55496588825aa35f46bc16c551d839e0dfa97ad2f506fd5106a20837e81c7488c07154df8f52495aa69c38f07161052a1ec527287901de03b804f00aa10d2a4ac3cb00b21d9aa3dc05500ed51be0e38357013e065aa1ac5ab080550ce37486dd0bd550be2c3858d0175230e09991ef210e46f4461542d8c6a1b22a09c627236550262c585850175500e1da80c4966f2cdca3d53e9958212f45114985839626129edc64d285d4eee381946ea76b193ca04539185de4fa29c3c64d2805499601993629b2700c46c952078d364e1a8f4c65527b546f62b693b4964b1a74903459d86ba167223cc4f308f12c5e8f591e88deb0ddc8de463380aa4eea0a1c63328261bdc37486f50dde534c0a190e30b35050ea0994d30c66050c37793a52a6a2c5c01f807900a601544279405104650cca6992652722039a58bc1430c662c9458b93a5083e106426a8b1926a12c5e3709149028618cca9a8b252826534c3778b192a66542c58b9215281a12342299495222e54ea58cc5d90b9a098258bc0e71f963f5474e8fd70bbe08f47a28b6f04a650b2585d4df05db2c2c1768b4e96170b9417f8b1885db0bb4586483faa4a20fc17682ff161520fe58b82e5168118ce0a1863307aa0e2ca0994d300de1bbca1a8823284a53fc169827d107e4f8c88b483f84c24f8c41f5435964a18cc0a194130dc24524a1983d107aa534c37486e10dde50d42e793e30c6a1b0422f848d285a49dc846543587a20f54a6986e90dc21bbca8e86350d82117c246908d2a9e2f7a319d41329a618cca19950a8c6750cca098b250286534c370914900de1a9414894ff2a9618cc1eb9495071a1594aa981db04a650d2aa9d5552aa518cea6986e90dc21bbc2f383d3283e18cc07386c124ee118c24655558a7255542ef95590b7239ec2d195411dc9556640d87a924ae530aaa5cfd71f763c2493f92fd24ae081c3d08fdd0f5a0f4c8458fc2aa17542caac954b169d) (q (ReplayFast.packedGroup 6 0x13dc4ab895509ea2f0482e802d092204443248af30c1e2f4a200c4f712aa255c60c84f517824d5c53284510332004c01184010a6a1f7c303811b04d60a048e98b3299ef13dc27a8bc108520fb41f48cf708a211cc686c4cf173d33de27b895712aa13d45e083d1007e1fce2289387241e123c3738651035e417429a8401097110a627b8b7907da10a422887f2977f1734a1f442989ea2dfc1f68453177e1bbc3748429247212425dfcbbf07da06dc3b38c5187e22db25dfc45307820e341f683e909221b9c326842b0ece0ff44978534885706c421584b888a7123c24681b70dde10d21f6c4f307da259427b8bc909ea2f5c4b3845307d22efc287941d2ace123a5dfc3ed09e62e1a5bbc1d121a90fb627a84f316ee114c5d184db07da11ca5d1c4f509e62e8a5bbc4f709e62ddc6288bbf173932d68d1837c977f2ddc6288453091a13cc5df4c5188a612440d3937096ef114c36f907f034e123c28084f309b62ddc5dfc3b716d52dde27b84f31739114e27984f518a22efc2298cc917b9114e62884f509e62efc5ac857f089e1b640cc8cb50e262f648b18a67069e114c353949c88a72efc6288453196a1c4438983e916ee15fc67685951b5533b627a84f309b62e8a65ac4f309ea4fbc5d14bbf88a60fa46288b77177e0edc27b84f3196a2f3c664c70d2add32d627b8453089e0fa42bf8c5116ee2efc1db84f31412458c5318b550db206740cc834f173a4fbc3888713179a2f2c180947d194f52743cd86a723bd2efe5df85030a12487c22f859507ad2efe27b84f3034e06a424986df0dde4fbc6534b7798ca41fc37084f709e62ddc5df910b077a06dc653c43517392efe291852109ee13cc27a8bbf08ba0ee40118409085d319627b84f309ea069c0d4910b177e0ee42ea843496ef148c9b881a722164bca229cc5107d2329c63284db0a02140c36f86e1034e0e4427b84f309ea2df45bb892d08a6124c3b383c11895329e0d48c7f8a0631ee26d8c6589e62daa628c4f3170e13cc4b284f7179213d45eb839107d2143ca0e89e1886a06dc5d6958f13c21bbc326842f18970fcc29a4c47836e1252620c42f08621ba48ce4c37896212cc37491d8985b057c8c84c198d321a7429a4c0f8b9a1d9a600c0d108691fce27a8b7e8fc71bbc21484948fbf157c32685348f9b093c8de457f889e15fc60085df09ee13d43f987cd08da1f7c3e98d890cba10ec3f184988f9b13d46928d210cba1f3424c47f3889e15fc2ef84f70fe6113c2bf8c011a4a303c22790f70afd303e22f8d9c980314ec6df4bf381b200b23fcc4f709ea2f14aa78bc08fc71f1c3f147df9b3a363463287cd9a2236ea3dfc7c70f6115fe6d2844f09ea197424c857f0fbe1f3c6dd84671b2915fe699844f0a764382287c4f709e613d45eb83b717910fa63df844f19ee1f3429b83e90afe11b42ef87f90a1e358c1208d05102b062c9b247f989ee31fc21d87bb8f8a1eea287c5df09ee1a9c21d87c50f96205440785b90a1e084494e47cd99ee113c3df857f0bbe13dc3e687f388761f243f28c648fd31c3cab647cd8a9e0fa42bf85df181e1f3427b843b186e1f0c1e887ad0fe635123e6c4f7081e10ec6af87c320de31fa399c05507a201e22bfc3e90a3614dc6d280430cba31943ef87e90fca1eb43af880d0fe63544399803104224a14600857f199233b42ac9053057e31ea399cc1901de35221f4c51b0a320fa45f985df0e6613cc3e68cb516da13345b547cd98a2058c27b84f31b5e1fe43e6841b16ce2db45b591dd24151fe6279875d0ff213023e6c23f1a3234341488297199203fc1468319046a329a399cbf30bbe31441f4816309e61ccc6a887f30f661fdc6aa8c468e672fcc2ef8c51006a0fa40b183d11832084406f84f7087a1f3439787332b3200240504bf387d214dc27b8c4b08761f0c3e587ad101e1fcc5f98d5107a230646d282110cba160a5f9c4f708761f243fb81631882090c5f9829d031e30b26aac23f031e3432625cc4b0a9e30da625c3e902c613dc27983a1087632d43e487f71882311e2608dae988313cc1218c4b0d4e130a61bc4f71aa90fa61f484f309ea0e8c1d38c370f9e36ec6208b6908a22daa61bc4f50fbe4b1c6234bf3986e2fcc018821129921d6438d85830cba311a61bc3d1186e311c2ab87f30cba1eb499043e9848613dc1f487570eba1eb43e587f3087a354406e80df183235ae01f8d4987a251ea1f4c24309ee0fa43e18d4908790fa628c906f07d235ac68c8291052e33246a0c045239934a6215945c9a3300d48478235040e329c63d8095257533de3df854f089e36dc1d38cf71b561f4c2338d9099ef13cc1d18b6d098e2daa65ac4f309ae138c5c34c33831a010489d4c01841e4a423dfc7bf1a82113c27b8d33180230cc3e1843d01ba090467b8191046e441c6454c338a3241bc3e78c7f1a32129c65a4c019a8230046194cb59b763482632c4f5258d30066a08c008f7f35043df8c331803090c69947bf9a82113c6998d290d4e13dc2798c011a32105463f87bf0f761fdc3e284c3087a058c06e80b69803022c6a08c65180203bc993818b240131966a0844f1a5234cc28c8031264e08dc6458b110f3e0c646328cb5040a0a5ca64875d0ff235ba993cd33048233da97dc08b016943de27b85df08761f243fb8d6ea1c343dc8704dbf9b7e) (ReplayFast.packedGroup 6 0x10a43248bd3243620ec3a0813a885313dc27a8bc109e6483c5e4440185d62aca18bc1bd09ee13cc5e484d306fa11c40de84f7173e107c0de84f709e6058c369819d0332068404c8429015a26b420084150a8a08dc120842d16662c4418b8c9f19161e3c39c80e10ffa1fd4260442d89ea13dc5e084f317921a849ab4401880210a627b81bd173d10061be81bd09ee13cc5e4895d015e255c4aa8b250a6a06f4699855509ea13dc5e08b7924ae0ef43d08d510f5a0eba057c4f7037a13cc5e4837d0aa215341e08401085a2e7c20f83f9015e36bc6998cab24ae03743d387f70c6e058c26040af86fa1544216854d015e177c6d58d2d24ae1e9c3fb84f30b6e12fa057c401037a13dc2798bc906fa15442168b9f07f2107c1e0895712aa13d45e08bd108761f0c3d68453015e10a49aa845b005a011c1df83b12b1a3452214c6dd0dd210a231bd20107c1114e27b854d0aa22e7c20f937507c110b61be81bd09ee13cc5e486090da6066436784bb173e135c26a8a6517aa2d5c1a792f488030df42a881bd09ee13cc5e486090da606740cc86cf173e105420c84d70976135404c8a6517aa0d5c8ea86b0878306f427b8b78837b06f422983e908020f046288401037a114c1f483c1085a4772229c3c1037a114c27a84011749114e26791e488030f0456b81bd0e1a1c4c27a840108a62e9c5a38bab098e0df430486d303321b3c27a916d13f62954256c301069e0fb61f6930f28f9114e20083c115ae06f438884f5175110061e084ad03790f060de84f308a60f045e283e913de0c0459d43c1837a13cc27a83c117ae0fa45c343c189e613d41e08b7d08a613d40de871309e60f045ec8b5907da0df4200854d1b6e15e455b440189ea13cc4ac895b037a10043708ba326e2136c6328c4b24750f060de837d09e6067436783e916760f0431b8b6a87db0df430486d703321b3c2ef83ec8c6f154431b84db15c245b420f8a49013251921e0c1bd07d213cc49686df281a100437089e109b648ec28183f303520f0429a49e1837a13cc1f48b6a88a706f422984f309ea2f5c3888bda88a7114c0de86e109e62f94ab58b8688a706f4279871107d22e2a215c4db239510060de84010e1a1c44215845309ea13cc5ed8b5917ba0df430486d703321b3c5068bc513c22fcc2b88665107a1e741a4880b15ee0d3c19d8a67240e2cd25f9c4f509e62f741be8199033e188c5d18af7073e0d241f0948f0f2d278627a84f316f9114e0de840108560df42fc86e10dbe114c1db8491034e31fa200c42b06fa17e40de86e10dbe13cc27a8bd70802114a215c37d0bf206f437086dd08560fc43f184b5034a06bc28184f527b62e923f1c46f06f910ae217842b0ecd114e6238434885b133c5b641bd86fa11bc6208bf309e606f42008c4106fa10b42fc8452885b2fcc0de84f3170e13cc5f981bd12ce2594620842d25922782216c37d09e615442a683d7170d10061db8b86837b31040de8451186d06f66208bf307e210040d8842d23da06f2200c3f118822fcc3f186e908011f8e1f88c4117e6114425a81af0fc610062008434988331045f984f509e62f5c1be8c7507e230dc232841498eb2fcc27a8ba498832fcc27a84f318822f5a5f9c50117e6131c6764bf38a0241fc0d381a9229e131c63d4bc589e613d45ac8301141925762fb85f926a915fe0af86a1065905c617981708957158492644298a9a17aa1f6c381249619920dec1bd036e13c437c83ed08030edc5b643ed892a12ac21743c18baa0f0421a437d87da1004214837d08020fb4256c6df098e47fc0d3850287d31b8436f956886fb10041f684f709ea0df41f48711178a2b5c5d4444f83aa0ff6263850287d3100421483ec86fb10041f6857f089e1b6427b819d03321b3c27a83e916a6131c664850122da2f1c503871314c20c045e1834f194e0df21f4c4ad08020fb41f484f515ae131ca2985010a0647740d281a907fa42cc21a893b0a6a0ee45b444ad88020fb43708429898e1402200cbf3080210a41f684f5095a31d41db895c98eb12b41f6840117e613d4229895d988211ca256cbf3080210a41f683e909e213d41c88c7507b211444ae845908ae4b24217843507fe12b40d481bd15e931d61c8840108520fb41f484f5076e0ee44ae8c1908ae4b2429a83fd0ece06c425b8c41899e2e925f9c40108520fb41f484f5071631d45f983b70776257422c8457074a00b496483ff01aa1d9a5f9c38b09ea11444ae845908ae0e9422f92c9188210d41ff8bf298eb13d4200842907d215fc1f6844f18ea34641e78453073e2e9268cc38b09ea0f7c1db83bb0772257460c846d008a30dc25a83ff19ed31d627b84f507a20f549018d4d1b2236ec3e887af075e422c2aa917d18e9100621483ed07d213dc27a8bc112aa255c2008d1908a20e943f983bd183211b42584d19880213dc4ab895509ea2f0421483ed07d211441d287f3077e0ef460c846d096a024c67bc1590059100667b84f509ee2f0421483ed07d2113c1f083d90ac20efc27b895512ae306427a8bc103324654228847326ae2c6c25d84d114ca2f542008c2d097251d4599815d005a474c688c11904da2bca200c4f709a22f544aa8957183213d45e0935714ca133c25d9195163611440cc90790952100420385291a22005408c8af305160cc4a418b329a23))))) (q (q (q (ReplayFast.packedGroup 6 0x35264868d4587160e3c27384149a6732ac486838b071e02b49e1473b8e06030c21c85c10af21cea698c38d0722123a5aac5b706ae2d52222c38b071e1112696c21129d934ae1c6839102460494692c8f71a4348444af4d198b6e490268ac9730e0625ba688c52f0a3a0e2c1c88ca708e5343688294969a0f00ac1c58019072211cc317811a99ef1c0c2bc884c99db0e3c1c892c499cf259c48283432315330e45284bd12cd23ae1c683910c8218fc4759211122532ae486838f071610542748027071600641c780b10831329e08b863899431924a0647f387160e343f983d69937176464d4c9f91fa1a2c616891499370e341c780db086d322e63f9009046e3d5a63fc23304823df263dc5cd085d188613c86208fd316443f447a58f4a10fa63ac27906210cee19d924098e7024c2054c658b9a54ca540c2f305c22a0258bc4cf162d315e1c683bd252a2f1a53bc2fb14ed314632a940a989b0b2c9f24c4b85620c42623c64b245d311638486808da71b2c3694c41831a45b261bc519237d30c65d1810b8216421a609c6ef0dc21a025f9c61b0c4a14d25f7d38f20812f961bb80d3012607025eec18b284d2f6e1e6852108152f6632582d897af0e341de94010a692f4629e855926f12f3e3869160979b1734a3b4bcb8c921a025e4c0d1181d2f1e3248490978b43b41ec4bc381ce16547ea4ba986aa55b240fc81f0bc12e8e32a93f8973b04e494446d38da643b25bec58b2ae52d9604a85af04592d668fe879696ab12f40cb4b539b4608dc64d925d0486311259dc5230a36166259ac4fd23712cce8db828e88b310e48a5415982b211642594b3184aa42fa245c48b07992c960458b1ba96a10ca57bc0d1229e0edca4c83d9081e51c2574c03d18ad2b8612792bf0f3d2ade0d7832c94cf1c040a584bd2385298e32782d705b209f41884a61867245340a490c0948f1a6ca0d4a1b83f607e42909224941b08a4046945894130a8c1884a07921a242c0164883910621fc01649e993d250e450149e985ea0c044eb413f827e0734572427581f209d24f0d3e7038126b61198e8692bb00dc1ce895ba25e02824acc34d066e2cc2496c5b7234920d617f89e89067286c17e8b648ff3096c13047f58a4214642ca44ad884612b23f9c5250a3a16523f1c5270a3e165236bc1db2a751b4e84390588c6f47bc8de91e88c470dd409593e10c43192c16a427b84f60b422fcc54f0ac20f3c2cc45f78e0a0494840957089e339ec7b282351d7513362668c3124ba41aa266c2431a61132e1b9837505460a1a22dc4fd09fe0f3c0ce442d994611ca1fec47724b10fb622d8d7d07da10b460983fd1b6217dc1208d07099a359426584fd09fe105427881df040a08346398ce721da0abc6a5842315d117de023804928064b5463944f1899634ac6d892fd052210b460982411a0e519c06e938c899b4c2c1fe442d885a31346d8803b099608dc650930b011203bc9de44cb88e20fb61f683fd87fa3282256d4f124ad116e626842d848636c21f6cdb5085a0fb42a486eb0dc636c43608243189a02240c593751b5a304c673803105360834a648d9f0eb61984929442d9a0e09046d843fd846e36c21f6c5f10bde330c9848d8e8783103c02180b286fb192424643558c56187429a431786ee175c37c41bd893212740928482833f0aa4849419d8ac20f12057c0af06fa067c0de87e30a060694232819c837b0df40cf846b062d067e05781bd09ee13cc0cf831709b62e7218bc4f7037a13cc0578b5506fa182436981990d9e45b42808a0914c61c44389870d179a2f2c2568bce833f02bc0cf8317034a0f041aa819c8783131c057431787fa02ba0cfc0af07fa02bc0d2819f09ea02bc20081bd09ee298422d83170992294a18bc37d062e15340de84f7015e100452383d707c2015428f851d0a021b7452984b70852107a18bc0af080206f427b84f507820ff418b81a706aa29848858a4686ab11440578355037a0df430486d309ee066436784f516a62f1c503834f098e14043fc871306020fb45e143c1815e0df41e085f70bf2131c9f88502880313348b643c1815e06f427b84f5062e0f042288952878313d427b81bd015e0c5c1c883fd034a306429a84c708a212dc1fb8b9a86ab1c342658500862f0ff40d2819f898e067625a86dd0a0102be0de837d09ee13d45e080af062e29940cf83c1077e0ef4216857109ee13cc5e484f5178218240ce81990d9e11448438b1b1416100431186210c3a4f6c5798bd517a606bc1aa921b216620ec25d91de880313dc4aa89570a6a13d45e084f3179211448438b1b0ae2306430486d30d9e10042788bd3243620cc41a878110564e44135863702be114c6888b328c6f255c4aa8c19097212d488484bb09a20cc45ea8b3306861ac2278c45109e2192433a91ff17de06bc33585a7097110b605781bd09ee13cc5e4895712aa13d45e0819f07820ef460c83bf06fa1144216846b074a12d4229c15d19ed10b627a84f7037a2f041e084f31792067c1df895712aa0f84216815d02b200f4016442d89ea13dc0de8bc1078213cc5e48451015e255c4aa819f077a306468684b4885300ec6cc419f89ee06f45bc81bd09ee02bc4ab895509ea2f042798bc9033e0e943f9419f837a13dc1eb83d900c613d45e091ef163615c41be86090332067c3678a0b0802) (ReplayFast.packedGroup 6 0x4e42064c197071e2f244ab82ef024613444b384f306e2050412e88d901921c8c0a5814d114a201c48241418f260504482829f114a045c473842f066a1dfa14fc42f067251f20a0c141114a249c217414189d60d743c1402191160e341c8921111ee0bbc09184d112ce02cc43581cb00421cf4013c33d02810086435853309e60dc43c08723088a4d6c0a6826b0b3a241200cc075053e00ac0108027003235144414445914a0dc4435814b0a661c8a14fc445053e10bc09280b311f91e0e38591ba8eff073438280b326251d3e6e292d28c730bdc181819a8a3b02c48c4447b816611ea0cbc1cd085d01d603a8197114a24ac28e4525871a0e4431f86411a49147603a81971a22229203ac19700ea1fcc29241a38166441423d40758e2601d4516912310b101d644e80dd0166008400c807508f5065e0cb89770a3a25420cbc52b111625cc4a2874f10d6065c46c878b12ae03242e381a2832f34ac0598197060255d431c474f9a5602cc1c5838d0a66068c36a891d12de32ac4ab85c711b2065c1a78301275e4f042b8806307b624c231cc3012559068e37e81c51a560dc41c6838f0722068c4b384cf23d612c40a281af0dce1a1424a948d12bd068e37e81c51a560dc41c6839109e61a2c0a581a32746201447b863f1a4114ce06180c10a6514ae3a78525816611ec010801900f1147626d94d2888b02cc19ec06308f50a7e180842e81670e341c88445091e069c059940d0dbe141c08e8ca1242200ac1c58019111625cc47b82ef08e61824003851d12ee18d408d88e70b3a2414136935b0f061dfc19e829e8a3b02cc1c8838b088a0e3424781a7281a1b7c283888b194225cc2399211000e18241c786e7096206bc297851d0d4a1bf46888cc30c72229415981c5065a339a22cc5c108b11116059844512be14948a192271a2114960598445085e14ac292851d0a5e2214015838b00320e3c1c888a108e6341c08d89610c6a0ac415982ab0602258c1a78f9f1f463e147d588eb1f4d111605984451a0e226443384970e9e24d2433c87d0e9f22743f944458166111444c91431a211116059838b071e48a420a8944816702cc49880b30e9e25bc059888b088a026425d8c2d128a071427384cf12ee259c37f85b728a91d3e059886712321d3c44cc88b092e25ca3a7c38b071a1d3a059c89909be136c222802700324b6c059489991e2219c44c891892730d3c53348679272137c498838b071a0f644338445004e425a433c93902c6138c4334939871a0e4424781a7281a1b7c2228027071641fc498937507b1249627380b886e30dac1b8819711b124762e085c30a67255c64d88d8888b14cc4a28445123a136c492491d913224f44784899805600840138019092e226244ec38b071a2272478c4db129922765168afc888b2474222889d1859219e27488a4888b0e34a06838f0722123c0d786e70972058c676844500560084013801910ce226626d888290cf23c426d81c5071a5034377838f0722123c0db8437035e1b9c25c836f034e1b7c650894d128224e44a884f302961bf4345850922922524433889901864e8a676c4dd09ce251264fc74709c130b649588a4927b4b6c686447986d611e449e4afda20a0f6249ec79b22e924ae2748944913b136c26f889c91e30e341c8921111ee136c4784927869651f2491c70106f513860e484e0923f1a2c38086b0923b0e2c1c78419127924664af84db12792456325922c9227027c8e14911829649c48ba48ed836a1be2475c0390a964a9c50948e18a964f62467d25127b10b4e32582d28f73108c9b987b9256d22de0a9832890c709e416982d10dce2ada299c38b071e106223dd49708f623b429988e111d61474a4b85250b2e238445b80270a5621f4033886304ba233c11681e91de208dc79c48eb91d622dc486c2051e6d23ae10888b691c3525c45b88e12a2511eea4b88b711d611ec470820f1cb123861c78e45071a38f4a4b851d0a4a165c65594a91c9511ee1c68e3d292e0e44908892b1caa11ec4708e11060a10bc43e893511fb07343828afc91d7525c1c68391242224ac47088eb11fa0c14217887d126a073409287052aed23f6a4b88eb116e0e341c78fc51f7e53bc8908c9b2152249a475c20d116d2386a4b88e103be22da469c29b25f9233614b90669133170c2e088d3193624e243dc6e70dba19f2430c709293d07ce2ad81f2900f009c295822d21e11e2e1c6838f28e113462688cec885f10bc6a48922885f10bc48c474f8b220f5a217c42f1132243427194d2885f327c0cb88cd06e2243448e891f11d61bf421789190e9e2184403878b2359218627984f7122a2b5c488474f8e9e070c486937112311d3e64f8391071e23f461689150296247448f86fd11d6065c4668371085e13cc36d88610e9e34c443d89129a6304746984c9f871e0e443468c9e885f065c466838d071e16ec2e3842f12212476699891890f7049443d4861832e23341c6838f0182032448e88609a6724340b184db1a0d32ae1c6838f18f52476a388910832f35246998923032e352c655891d193624441c6838f06ce16dc503cfed1fe2108c7fc41979a96352469989231956247437f889900560084013838b00320e3c1c88c2d122a12f450385b7083202640cb81c510f5352e6998d4912460d5c44c4cab84ba32aa661ccc312ed)) (q (ReplayFast.packedGroup 6 0x554434886d0e020514195868510b207648e1884b111e07a4442484ba352073443746b390d221b438081dd03b60ca40d2832b0dba1a140a9833d10b239e445b91a90d660724425888f0f3a0b9449148b78e0212ec28388a10f2a20ac45b485790d221b438081dd03b60ca40d2832b0dba1a140a9833d10b2009400b80b110ae39e43ca882b0d6612ec28388b791461acc454c4bd12c921a60ed887d11d221640ec886902aa07a4458485990da07740ed834d06ae216445b889690db07740ed892110da0cdc1a58909116e22a2436c8c710da05540ed88c5119207a447c887d12120864465c85b1bde03bc8c448c983b2076c43448c782aa22fe124931e90af1c04a8e917510ad22ae0578cfc914f52b448b48a582aa092412f48a1a95a0dfa44ec4f50c7e200a44cc1550492098240fc6ff103d224638993ee911314242774885846e3b9a441c15503b2076c8c48f171eb603bc10c8e2b040a22ba43ec1dd03b2076c19583290dce4faa434cee7046e3c5a40fc81f23ed216e0ec81db040a3b9a41dc895013e21723bfc15503b60d0410c8dee8e73076c8c446b583ba07645d184d7060a551226bc1dd03b22e8c169954483a70374134415582aa074c45d41558d6a055412e81d310d207640ed86b502aa173c12d81b103a6077448b892f09ae13544ba870b2b0255e448189710e0a339226bc6b502aa07642e781db04b602f40e984d7122e073c3cd87391112019c070809910c91d36ac0836089af055435a825d003e005c03944d58e0255f21b6c70b0bd505560aa81d31285039606180e482ab09a40e9836d09aa25b435a815503a616dc4ba4155819e1b5c374874d0efe20ec26b81548e9b0cf43a68366900b3c241038fdc8eff07640ed8f17040a38ac07794b689ab0db419e86b5019e1b5c37486e1028613543bf8804904b528c41292f6900b1b1c20f80ad06c11dfe1b684d50d6a033c36b8143067a1ba437086c706c202b40e880f5003e005c644436d8d6a201442d80ad004a14b41b6840b0efd216e35a81d31076216c43e8883110a25b2445cc9f0f3522160e486b5019e1b5c2dd86ef03a652742b8857912ca25c48d2941312e9220e0e988a290fb21f404c80250a5a1ad41b6840b0976106a43ec6b5019e1b5c0e989651146299c4ba814310d7077c471485b83a6245a402c6b5100a02b441d8099004a14b41b6840b10b6105425d84e710f9216e056883b01de033c36b86ef03ba147c0ec852703b60e7c2cb8e1529e636b40a1941306c20c2442d9580900b1ad4012852d06da102c0e9841b083212ec27384e9073e20ec59e824310d5074e35a81d3100a033c36b86e122ad21f6435891b0b6e2482435c86b114e25e4533896890d71c1c2db88a912d6052c8e1483b866620ec4338897067e23ea433c33706962252432c1db0e9d216e0ee81d903b606bc0d891ae900f07740ed81a50352201c198485992420d0447d48058d6a074c402826883470bfc2bc81a2907707740ed8329065606c4403c6e90dad20160ec81db0b9e1c4c12d81a922a91ffe6968dd48fe739941028dc688b3073c22c4641840654520e9c6b503a6033ca5a86d683a7219435a81d903b6074c32089470b9e096c0d485088c831904383890a8c83226c35a836d126e10e42e080c3013e478c12092451215074e1b684df03a62c144a3436d81b6176436b41d390ca00942968407126e13dc2e080c303a60db436b86e122650db60ee81d9174624ec014801f004a076c00b81b1036e0b6431d86e70c9645cc198894b110624fc47f8703024a072c1b6868f029a42920e9c9370b8213dc0e9886503ba07640ed88ef0fe6096c0d885072286489c37d86dd129e252c48583310c82073c1748381249223fa3f9c6e122451ad635a88d08f17076c74147878976451a35ac6b5179e235a35ac6b522de235a3bfc4e908351d3608b936c8d6b23743bf874d0d6a232c4488367067a235425e88d70f0e1c4c49688da8f0f232c35a870111aa052c25e891322ae216a3c1c33d06cd1e06056825e8eff232c0e488d722de22423a6c25f03b21ad43bf82371e2e076c8c480ef0e9a38aa3bfc1db0d6a462412f86b503b6076477380ef1bde1d3610288aa8d6b232c19b834d068a232446e86b5118d1d062c890508e7b1bfc2db86ae8e47072c033813a8d9b1bfc68c46b79e320814716433d82be0cf235ac1dd03b60d6c88e468987e2476a343c1d522c917962e9825a8b3b065433f864b060d14ce35b86cd0d6914be00c940921c514ae14183308a4b152ca6b44d18be241c430a447b8032189c37395632365111619683290b5a4cda217c0190e1e164488f4391849e09821c7cb93149612f45c3438d8ab214fc697438b8c8e15ba1b8c0190d361a7caca433d83ba076c3508330866b036c068825e853f25ec1bc41a38e0e17920cbd09d1fad06563879274803311ec0d180ef00324b6c1c5838f083225120a0c709294103261b5814b24e502ce32582d680eb03043a6958280571a2434387fe804f065482a4021839a529200cc01900ea35144a640198a56006403a80b3071a0e44292895f242223dc44582ef0042032468a896f123a00ac45280270e8220ec3348579117d009e44581c5071a0e4490888f7024602cc013402b91ee13444b384f306e21494297802b022e239c145859d120a1a3c13686db0f0e) (q (ReplayFast.packedGroup 6 0x235600c949a91a3006496448b3803222ca465c01926a5232600c8b00918f006491548c580324872453c0192159227e00c90b0911b0064874487980322bd243bc019222d21d600c888c90cb006486e40bb803202ea3c5c01920b51d0600c905c805b00640164535803214d2320c1df0a634bbc0cd44d7803219ac2d68354867b0fc419d41498e1e1d02094c38326e600dc89c4017914a005c094814902aa09240ee8527067a03cc298943709ae1b7c83f453182aa07640ed853103be53ec0f488de867b04a40a48640802f1e2c094814902aa09240138025002e098419e836106d202e4432919b10f2231447a486582aa09240ee81d90a4e076c463412982aa092412f8027025203bc156864183b2076ca8d82370c82081410694fa8c8307640ed8ded04063762094c155049219040948a2d04c1190600f81d903b6005c43a886500f2227c3208237048639dc1018e628c83076c3208876913f07640ee8ba302aa092401382af061e1fa4130487783b2076c341487583b2076c10294db0d073bd411a8e748253055412482610d06009c1998155003e149c0ed88a71d061ad448b88f503d20b944628379061e1e5c3c985910f0a1dcc1e58129049a4dbc4a946838d06232415680268d07007c0ec8017113e05260aa82490292097a298c53110ee0bdc46f453185d60b7c43a414982aa0924298826102920c42298c01902aa092401382610a62077428f81d9060e0c441b083690c9622cc16c81bb0d05232600b801f03b2227e70a889f00e5231e1689437035e1b9c19848c582aa07640ed81e905ca53ea43cc15503b2076c474887903d20baca7d48b78f8a10fa19ec8b7015a005c00f833d230a01e245bd163128522be5d1830e915300dc1cb414982920cf400f801700f222a42c8870f004e17ac37493f7055e223a454c017003e01e42c8889f81de227a450c5910c924b8a44fc1d903b6227c10782031ce608d4779489f83b2076c44c82351dca081c7a448999cca081c7504897836623b2272c1dd03b22f6219ec33d03b2076ca8684e52a3d22561a689228f73150c3dc48938d2a52423c6c7050f191b3632286cc911f4db401348858e224fba295c1570a5518861828620891715a424543c181160f0213dc12b04f5220e322955890fb133ca144873811247e2265c0ff099521be0578d1c90db02bc604486b815e35fa434c0af1af5219e0578cdc90bf02bc64b485d815e30f242dc0af1b0921660578d5890af02bc6b9484b815e361a421c0af1a790b8e0578d7681af0064124815501ad04f6171813c907700e4439478fa9ca30023c6c301262105c60e681708e730c049d746cd8a465042359c30127811a1610895168a3b0b9c90c44ed855a0c2219ed0ab09ca07440a4802702aa25d448b833d0f261dcc2768955236a0864481835910d513b600f801726de43541e9807889cb009c0c880ad247e250a19ec02706661c04450414982aa092412f802709ca0d7c435402782aa092419e84ed0432009c359825e804f05240139143117513b645281490a3a02b439c833d829207740ed8027223a229419e80ad09da0cdc47f44ed914a052419e80ad12150cf60aa84ed004e07740ed911d11fe086419e44ed8292009c27688a4867b076c73c833c8a3b07740ed8027223a23fa19dc0d10ecd052619d88970d0a009c0a486cd23361472342c1dd03b6009c88e886686770524013833b226a226219dc68503ba076c013911d004a005c19d885c8d0b1a1406e851d83b6009400b851c867702c419d4685867e07740ed8027223a1a123c0c0af19791dfe3138310829305240ed8025002e1dfc11b851d03ba076c013911d11051dfe0ee81db004e44740aa82190d0b22541a588fa829307740ed8027223a1a1447d88670292076c0ee8027223a1acc457468591460cfc34288bb0d67076c465468583b6009400b80b11cf21ce419ec1db2a310cee0ed833f2311052600b8025016207740ed8027223a219c8c4402782aa092412f877f08560cf40aa891712060864342886d0292009c359877f067a216419d477f82922164366c1db29624622342c85910da076c7ad85b712d90cee0aa870111421e4c3b98789236a415c48091ad113d05260aa81db10b205241248781231105260aa833b043221640ed91891eb60524823433b867a23fc0aa833d10b209240ed9189015a09948e28902804f0cf40aa824903b6009c19d86851cf21e0447f4685804e21640ed9189031a402219dc02710b205540ed82191eb60554124825f0293076c42c8155043221b473c80ef015a1dfc42d88b8804f0cf442c886d02aa00940ed80170292225c44a8219004e39e405880ef0efe216c44740278d1a1c0419d80272351052619e885910da05540ed883b11f608640a491ad1eae1e3c3c687890e8e1de442195830d9a217c48d88570d0920ee436815522ea1e4c3b98789235a212c11b815510da45d43c98789235a1e6c3a3833d10b221a441d816e90d30cf442c888290af21640ed8017179244ec8c4484b867a21640aa81db1eae46d44808f5b067a21b401281db002e16dc73c8907016244ec5e44685a36a243a19ec85910da07740ed833d065221f40a988690d0a23cc44981c9097a2442342c85703ba076c19586dd0652054c19e886d0d0a12ec89b86b39152228a342c1dd03b60ca40a986b30132) (ReplayFast.packedGroup 6 0xc344b384bb0dd61b8c4ca8c4903160ed2362c82d09f22b8c4b584ff09f60c3415f90530a52158c959801b081625bc23386c518ed25ae4b78467061a259c27c84fd12d6326c533496f861a259c4b78b370cb2259425d8473085a4c242f68ced1912332c66782951a26062c20f4ccb8a920a5c65b83950f4e207495a8cca99db20b45fac4f915c52bd625d851b15e92cde18689670976446459d8af58a9e10b24b3c1e72806153433a9118905b20b415882ad15e924ee2b18596905b0ab441684bb12ce1bac0da811705460cb427c8b36905b12ec4b382b10546344c6598549160a20b43d48395127633e257ac4bb15ea4c525edc06d258525de27e84fb09fe006c00e845ba63a102a1dac6c119110c361da830d08b611c469343b597b60ed4062845b0cea339a186c45b076a031433a8bdb09f213f490a845b076a031433a8bdb09f613fc186860112ee35849d2840a861b33b42a583950f4241843d6845b076a031433a8c7108d22fd410282b1061a07ca676cbdb076a0314672845b0cea351c673c4f909fa4852672c4fd09fe06724bbc3e308b62f6c234897709f213ec5c34cdf80fe00b21dac45b17b60ed410384f915453066062838d101e1ea492b8c1919f132ae6cb8cc31aa52f6e4b2839f097610546558965073e12ec27e84fb09fe107c1f083d7011601545ed4cdd98c608145ff4bf598222fd46068cc388ee422a65ecc6f181a081496c4cbb8c8254c2655c965073e12ec20f896508b60ac433a839f09761bac3718415265a30dc61186c6993f12ec21685ed1b522df46934c8989f213ec1c74c83852e0a746594c7789fa13ec6bc8d7521b6356a362c4f909fa168c2118d61193635722d1c4f909fe2de222dc6c512ca12ec2d18c831aae116c63b4c838b461b8c37584bb0d821b144b28c83193e0e7c22d8d530d4e3222650d30b2646324411e8c38993f259425d8c771a2d320e2d186c512ca12ec1c98c830d4e354c63bcc7717b1320e2a483950f4e20741c985a30d8a12ec5828473185b259425d930919722f646518c2d083d2c162a4829729f1168e64b8c9f19420e1425d8473085a110c98485ed0b46156c63e8c6718be00e438fc2970e3d168e2a48b05072a34d465b82970c2e209c3aa85a10b46346c9858c8c960b15243d087a70eaa207430b829710a216842d18b052616320a650cc97070a12ec6408dc11a72156c86883950f4210b42f68ca0993f325c1c284bb085a17b464f90d10d4e320469c855b072a1e84650c7550b42168c66f4c9f8976325c21685ed08e6110c27c84fd1b8234d46d388510d5600e414b8d0f20ce0ab49774c9792ca13e427e839f192e119c6cb8c9b1b4d325e4b2839f0dc61bac25d86c109f213f464b8da908ce366c64dc47716fd325e353893b92ca13e449d4c8989f22e4a5ecc96509762f6263bc41f085a30b6294932c97b3116c20a4b8d8be21c7a582c4fd09f632ec9758d5c90a313f427d8ccb25d6365a362c0c518ee081c582853f09761bac37186c510a2344c360933490a3031429f8c77160a081c362896509761bac37184f90de21b0499a8d0f10a233e41cf86792636340a428c6a710a2340a362c33309762f6437586e309760ccc362896509f630b41cf840f08ce09046b68b8c985b30b461ec2411b8130b614e8b091833090469a4b05960a25941cf86e309f213f437883e50cf248546244b0587ca2c12604d2431af1252e4a58a5097e7344c9278cb297b31aac98a4ba9884635825bec54722592c164b284bb083a433c6294923839a248a580ccbf08ee32e257ecc59052e309a57ac6a70d56343a574c20d00d5259e37586e3261925964b284f912ce2bb425d92fe92cb13e44b38aed022e25924b3c4f912cd299e6cd8297197d25ae4b58da886bb052c0a68a5906ba2cba4f4c9e9169e279417d8ad8932b340c14e8da892f311a44bbcd610942362a4b9c2ff144125c69858da7046e32724b7c4bb263125ae14b8cc092d3349c6608d8b11d635824b3c1df1555259627c84fb12c72edc5d684bd14b12586024804b0711257e560860f157d255e0088cf492ab17bc2f88d23261232da4a9c4e70c4e2a224a8c6ef0dc217542e8894f8c5a19f24a6c2ff0af220924a5d4791475067e157819e92933b8c11a8f82928f004c839494580762652316c62d0c3e14d24a1cc51128346f48f7493f89ce49da49ec18500f924ee1cf8b92926f03fc5ee49358a9644aa38fc5470d4e1c7c86f4931851e0a2c15092e68c9b1934096848e90a319741ca87a70f46207438d8850925b28ac25e8afa92571d5ca6449278c9219f2491c1252625248624b9196923b1c443b3891b835241fa48cc0171171245e02e934c9223163c2c48534921f12f4a37490b813e46322cec5910b39242606c802c920f139c3644905a37a1b2cac849038872263a480c54f0086103c1e783aa8c9b12348f7864d051523fe20790bd218a1a749b284d308ce4d5247ec5270a3e166247dc017116123e62c5837111d2058247bc32306c923d6043945691e71bbc370867a8b07131c28381a723fd16062c1850b0b01006600c8bf291e300645be48ef80322ea2476c01915d10d5600c83548853006421448e9803230623efc0190fbd114e00c8452829f00640a748e78032558a46fc0192811237600c957291b700648c948d9803250ba46bc0192b29)))) (q (q (ReplayFast.packedGroup 6 0x500c1da80c5037e13e427e81ad036a338c1039530841310b4238806b2806031418682092a823352104c30d0de206ec035842d2806079c16b8471076a0314104882d0cc6066c1598c18885b0ed44b284bb09f213f421685750ed611cc1cf9215101b0a6c6d4476b80d610b42ba829305220f94186930902023e4c5ee8c268aeb10b418684bb11d633cc23982970ed510b6186806b018a36e425d857511d633cc66a842d0bda2df22bac3b5061a01ac0628db9033614fc03684bb037613e427e8971085a327c29185ed276a485440692dd0aea44940ff480d80d6031429f880f101a1ea440e8395254234e24b8c3b512ca13e44b7c39f172123ae4b2839f00d60c340df81bb0dc613e427e81ad036a1bc4340871fa42a338a309c71f061a1bc40dd806b0c26500c0f382d7018a14fc03683e508e211a40038c2b19aa33846588383072a23ac2f987a118d6336a38fc30d0de206ec03586132806079c16b80c5040e01b41da8471000e1c7c331896f03360a4c65b8039217125be30984f909f618d4982461392e2184c25d84fd09f625dc14d829312de333a4bbc06b018a25c410786130de20c34371867b0a7e13e45848d390cbe285a4b8c61300d6031429f830d19aa33cc1ca87a7103a25c465882970be236e430a497189764c924b7d2eb08e51e1e15389368ed74c24658461392ca0e7c03586f1061a1b8c33d80c51b7227d21dac06b061a1b8c3788680843f1dec13a406b861a25940dd84fd0de213fc1da839f12de1e1c10f90ed27121f6416b80470c261dac234897700d600e492b87a10ef625e46068bf912e24d024bcc20d24da20b2035cd271762300c1018139006201aa4bbc7270e5e1dec3d59257176232dc691897185720a4c13a4969822e46aa3b5c21f0fb212ec4b283b5073e11cc4bb8bd88c2712ec27e84fb1329087e3c3896f12ca0ed41cf830d097606ec27e86f109f6351c68b821f008e184c9758473000e0b5c01c925700a61eac602872f24dd184e3c38965076a0e7c68b896f061a06ec37882d512e1087e3c3896f043e184c1498cb88c27087c148878712ca0ed41cf896f097613f427d92eb08e626bc14c8cfb0632324449b82351871087e3c38965076a0e7c68b897912de184c18684bb037613f437884fb12d232e40ee92eb08e6001c4d785fb05ae0c4c92b92fd0ac61e8410685350ed642fc60292d50b3e092401e8c9119be087a4b4c78712ca0ed41cf8d1712de0c340dd86f104d60b544b449798f0e25bc4b283b5073e0c340dd86f1003a03fc3ec82d51a2e25c665c829312d34bf4101820d18d2440460247d989fa13fc40c47878f0e25941da839f27bd1e1e3ec8ca30a524cb44b2878707691f664b283b5073e1f6469392570f4241bc4b884bb08e625a46b08979135e31e464e83191b4e090468147d98c260ed425d8965073e11cc4b78af5061a2cdc0ec856303761bc43ec82d50bf614d407f83ad07b207644b2839f0976014c01e802d07f610523ecc3b5097625941cf847312de2bd459b800722021f646918cbf181a0a4c10692fc8fb32ba465b8c0316ea04e4025820d00624a2c3ec4ae98072495c3d087ab0f9e1cbc5ba8bf90272012c5744b3792ca0e7c18681bb0de20b5c6378c67000e495c6428c5e95eb12ec4b2839f08e60eb418681bb0de2079c16b8007166e422c57a8cc31602348c15c820303e61d943d483950a86365a57ac4bb12ca0e7c239830d0de206ec0f382d7000e349c66082b9185a0e543d0906115e930b64b2839f185a349a59bc4bb08e61eb43d08b371a4e0e54616c5431b4d2cde3d687a10f661f5418686f10376079c16b8007075a2cdc5808cb7197e0e541cb850d20bd2cde3db872505722bd610181f2932b4bac003847292df0ed44b2839f27be0c349858c87046e33ba40cc56107990ed61868ce5103233640da81bf037606b467183b518c21bc416b86e312de19f4234800719c232c423b8cc324f649524b7c30d103206d40df81bb035a339c6714819876a20644b784f913e125be18686f103760b5c37184f909fa485433e862f09f22b8c1708b1490330ed46388ce51a8e0c3437881bb05ae080c40c8da9053615245848c971a4d20b618681bf037606b40da8ce3103311c4003871f9a4e33042a5829316110ed630991190de20c349178c89022a184c88c8a110769184e2a68af4876b0c340da81bf037606b467281e7076a184c671896509761b8c27c86f10cfa48bc317847119122b8c20f818b0532340a309c30d0dc613e427e86f1242a19f43178ae313e22dfc551847705ee11a467043b5861a13e466c8c5b268204e44f8430d876a13f427f830d21da20b44b38d570a92079c1c480c5166e196427d8d530d4e1c7c40c881d0c262c142f78cb925d6350a38fc71f076a13f427f830d21da20b44b38d571aa61a9c0f38389018a158c57a85970bba15242dc8ca10b4234ea38fc3b509fa13fc18690ed1aa620b44b3871e905b0c341da84fd09fe43b44b284bb073e354c20a930b1b011c7e68b803903ce0e2406284bb08e610b46ab8c2d0bda1c7a1dac30d03ce20b41da94030d8b19d418843b5861a259427e84ff21da0ed41cf86c507b125ae6418d13052a333a362c4bb12ca0ed41cf8473061a0404416803d2226046c0569184876b20b418686e309f213f437889670d8a19e45fa921507ca) (ReplayFast.packedGroup 6 0xfb42a4923507fa012c2368bb0836b01b410681ef00d60fb497e846d1a4d06b62f78934832b01ac1f684fb09fe1ef2036c389032a01b40d686131a4d06b660881ef07260f641d68c5b040a4bf2036cc1100da031403583ed036a1d740d6821d03de23841028c711b4e08dc9958c9c835b35e4608806d018a33946a3806b07da06fc27c81ad09fe03d42d184111ac21bae2118b788b4713ec27f90c517522d9a0dacd79182201b406280310e5a1ea40da820518e2259c6d4854900d60fb41ce821d9b4e349c2ba8243189106d603680c519ca351c025803103de01ac1f6806901be312497e85751a4d01b60f784f909fe01b44b082111b2614fc3b0875901ba1c6c2be85dd181106561c48195036906ee6018039043906d60f7806b07da06d430485490c26300c01c839725fa1e843d3877b103a118c60685ef29ea08740dd82ad05462ffc5fc8341220506ee32c84f909fa19020dac06b07da11bc60f419589fa13e40dd81ef071206d40ca85308aab0f642b0859483770e240da819500d60fb423682a309fa06ec37884ff061e2f1416c42e18a3616520cac555032a168c2f885ef00d60fb423182a3197d06562aa806b07da1bc4158819508da0b822d1c6590c2607bca1080310a921baa2aac65903de155433a85910062184c17085490b462554375c615105e1d7c0f2820522b62ec22d1c6590cea16441708549006207bc1cb90670f4e17c42f7881d0c321a942d186eb04822142375ccff261232ca2d1c06b26620fb2170c1ef1a724bf41028c8105c20e4465645558dc61bc41048678836b01ac1f686e30de206d4673846f0cf106d60df81ad036a026407a84f9134227c40338aa2836b0e242d1855500d60fb427c81b50e3e108c3758c35187610345b6471f80d60fb461f85751a3d1bae03583ed09f613fc2ba87bd1a3515d6209935c836b00cc1c48ce70cea19640f784fd09f6152c1cb87a7103a06d462c92ed0c2906d601983970f4e20742a5838919ce19d432c857500d60fb40c681b48aeb07bc5fa41b583de1bac0da82ad05460cb45198bf28aab33940df84f9035a34fc2aa8c3901ea037c4d0455599ca184c68b854b03de4bf46a9820518d2259c11b8d571922093c3cf90f50c020adc15f865909a232e2216c01b24d50ff601882050e510e2603583ed17fa07bc27e84ff08de11b41c48cd525fa08145e28c60871306fc0dd86e309f213f40d681b50de219f438f430d8a8234d2135d11505b108760f78c0320ce307a0f7c5550aea08740f7829100d60fb4236818f0ed608241358c1f180620b42a48c0a84d708740f7829100d60fb40c7876b04d60c343ec8cb9126e30e41218d52861b08740f7829100d60fb4236818f0ed6082418681bb0dc61bc4062867907ca0e240f3830b056e0b64958893720c230d441d880c843b155421681ef061a09ac148806b07da087465f8c0d031e1dac2368937239a00c46918c4300260e5c1f287a125ae418465e8249046a368464c421d8aaa15d410e87b507fa07bc03583ed031e22fa1fec06b07da03141fe846d180522fe10e8575198615543da830d04d60a4403583ed0ed611b465b92d718cd1ed666181ef052201ac1f6818f0ed61ed423b8039072e1e9c3f2849900d60fb427c84fd0cb2183c49f8be08f6b0824186826b199e307c64083fd25ae031210ec5550f5a1e8492b87b70e4a1ed41c2820903de0c34135829100d60fb40c7876b08da34e46018cb70a9217bc0258937186a0f9496b8c670ab608143a981f10b3e092410e93fb191920b69a08c050fb2031432e838c901b355c62c87d907c915d61358cc101fe07bc03583ed031e0a44a138c490486369a2aac555085a08240f7826b052201ac1f6818f007a046c8e6846d01ee333c65f8cb70bde152460d4555885a08240f7826b052201ac1f684ff031e00f48e6846d199e32fc6608cb7160211dc01c938926524d1c0628555040e197485c41ef841207bc61e8d1283df0a74681829d101a09ac6598575061a0a4403583ed09fe07bc01e9389239a33ec0c6846d185e33e401a83970f421eb46618c6300a64b5a0f7c29d00d60fb40f7846d19f107be14e8bff24ca1e84830854904d632cc186882d056e0afc6318cdd009207bc45f90cc905b0c341488306901b09ac65980ff052201ac1f683e5185e0634a134575885a366c14e8cfe885b01ac23183ec861b0c341048cf3085a0a74669442d861a33bc186842d046e321a216c30d04d632c414881bb0de20c648f88c4f05ae14a441c43b5804608ba135c26b076a15d4216476b8022479a309c06b08da0fb22bac06b07da063c237846304d60a4414b8a671b5211b469c854b007215d457e9427003a1f646ab92a716e915d603583ed08de090c6e0442d80d60fb4237830d085a0a5c679442d87ca01ac1f6846f04d62bf403583ed0082063c14886eb036a36b41b08331011224921dac20912d50c3610482db061a0bdc17882f90de21b8c33e89ea861b08241da806b07da0c3414d829919023054689880d08da34e42a58039073a1eac3978b9d183e0b846848cac876b0a4c14d8cce861b0b6c37881bb03ce0b5c104829305220a6c14c8ccf1a2647c418c8cad05c308dc6e0420980d611bc1f6406b837613e4378830d00d6184c1da842d2806079c16b82090aea0b8417d8b1c8aeb10b418681bb00d6)) (q (ReplayFast.packedGroup 6 0xeca643c06b07993216190822a99070cc41b34c8187ea1d9a63fced70cbe3b6a63ec92503f11afe373831d05b11aee35d86be98ef194c1d94c7186c60a144b24c6f86ce050c1b04c6b85ae0b64150831098d34fdc609862d060d319e384871e98c70c14162871503aa0702630c4fb03fd317e16383b298b7075c18782c50381193684f864c98b309fc1984c538d3614d259acb350ca214d2626c69f0a692fbe8228bee8d7f1afc1d94c499d3a19747504c43a4064c0a329c6530c9e14d261fc2371bf50e6e021839a987b09240aa85d70ba630ee1aa93f6987316ac1d9413583822cd409a4c358cda19cc1d94c31804604d2617c2971d1d30b6371905298570c7c0e04c278c061a8a05dc0270176304260fcc1f184e40343309000984f197c3319004984b4fd474d4c1f9f623eb432e8fa8983b3e947d190e51f4105063738140888b022422282289837021c0584c19999a43b260ac08b080e02e429090c30401231632a81330f662312100c1e7184207043c58200982318a4606c7090d85302e0ab81c0981307fc0a7878b038130162a18c038f4a1ff25f2c6e70dba19ea51dca5117ca28ea528c34d069629425ffc18702f60702004c43f0f861eb483780090ea9289e9bb834b069a289a3dfc7bf087d2ff609a81c0916f1e8c21188b697f303fc1454bf591ba112a5f9ca63061d2fc62fa853497cb0d5c5a14bdb8a7a4de25ecc53d25c24dca5e9c0490ab24a6a5e2ceab1d52108c7564bc1829e07025dfc0ff00592ec607880e903812e7602793f2961314fc2a28ede95d302b454446c18e1202ec3604a898c5e2fc2519c8e9166d26562058453096925de3a0848e92ab029401649378fbe12323fcc6f30dca19f2036c46d00d90a2e371828a895f2ba4036926709d2104c4bb83d500360dcc1bb822906ce24da036cb0901e62ba4257851b0dca1bb41b980ef07aa499c238841b0d8201b43fc9237126f28cc8c447f9a4c20d8a257cb0901de2ba42a783d516ea007c00d9267036612bc3fc842d0c3a24dc20d85ab11ad24de2cb85211666106a47cc01d003e006c2c288f88ff306cc2cc86010b36157c20d8b330de112be2a783d5095e2c2457481b301de2dd4029804f24ce00fc20d89550ff112be0d98b0901de2ba400d9267083624dc37884af166d24de5848ae904ba499c077841b16ca17a48e5854f07aa2dd400e801f0dce157c54489370e3e19bc32288dd07ee26540ba8b9c97532ea476182351edd2ea611b82431cf92e764ee838f2a2a3d1c11e8e9e932b2654145811723120e3c63f4995856a26525bac5e7287d2cde2d5840a966712bc2054b1d92a6112a584c3d500f520062f8880096030dcc1b883b29003150435388010eaa205c41385b9256a17749e34afd84822bd611f8ed895d300fc1ea807895bb0fe42594a679cde080c74d4a0d82b6282e0ab802c93c311b420d49959f262b8a4bcc54f07aa2efc01f807692ef139c93349718a0614040d3923c92d71be4a284967918e03d24b2d369065525860e8866a80ef300403b495581e64c0c03c851b02be2c424a2d109083121260a586ff06ae12f48fb884921e524de2a783d50b31028601e80fb055a21e4016816300fe028249ac0d704b524a61278b64924b016c02b81c0922f0144037804f09fd23ae07981c0917f0c940e0489f82e6070243cc03d07d506561bb8375032a3082432c091038121560e482f30275214e9dc8b6e90a307040a783ea9083195409988c3186200b4463815b038101ae0358916907701ac4a244d780d6135a297c06b0a5d20be0358be4905b01ac626480d80d627823ecc06b14191ef60358b32862f01ac18b462380d6188a3dac06b26711ece03594608bfb01ac2fe45f580d617d2394c06b28d5080603582008e4301ac887471f80d6565a37cc06b26911bd6035935e8de301ac87146e380d646da335c06b24191856035889e821301ac084461380d621e22d1c06b0de9146e03590b689ff01ac42944fd80d6210227dc06b21f913e603590d8889701ac432442d80d619aa1f6c06b215d0fae035907a81f701ac07d43e580d621521d9c06b0df1070603581c0871301ac2fe938a861b237433e421d80761c82104c06b02e641ea0f7c6cb15b906fe211804b020b307421f40c580d6245c1e4406d80d62d940678b11250e16bc04a81db01ea0704129803f216e00b403c810507a248c4600840a80d706fc1218da7018a06fc12180370a960e743d087ad195201ac1f6846309fe01b40df83e5271232ac6d98c7c837f06fc036803b00d60fb4077842d0e4106fe62980c50072152c03583ed08c6310c1c981ef09f213ec86f87a7048208dc40e8c2f184a11bc0c7930b18b2106449494f48013144c28883eb00120eca0ddc5fb2571031630980c51a4d06d6291851b0b2d065658a81e9159903161048d3912aa01b40f786e309f213f437884ff018a2bcc5e08a0b092e2f4c33e8679060a4e2488081b51a2d031668f82091a72255403681ef032a345c02a87d9018a14ec32e861510521c6c5ed85df1a6906d6633844b0f6620741868614832b108c68d930b032a30d4646823d1a6901b60da806d0c26300a036c1b5182201b403583ed0726082460f866108c606d460f8c0d0bde06ea0dac06d041208340f7806b07da06d409c92fd037e11b469c41bf80da08340f792fd00d6) (q (ReplayFast.packedGroup 6 0x2ccc51cc323082a1aec1b345b98d4a16e2297c2371bed12be11b8df0868308dc6f941b981de023a0cac601011e097499b408f8372164445a81950b1616142f485e704ba28e42578a390a5e06e42c888b5068206ac0ca858b0b0a179c0474a39837216442c5852f14861ce451c452f8372164445a8341035606545bb852f0c9619bc4ee8cde948706e42c888b5068245ac0d59499032a161496883c50df219242974a39868206549b781b90b2222d40d5858b0b0a17a42f3825d145a33ec257808f8cde13e42978a3303a2023c07a44af895e337a173c2e7115914be2c585850bd2179c629852f196628c619f9188868306e41a0859112870154aad43418372164445a858b032a16142f485e726de01b41a0866f145a314c67d93a514661c7c18382ad231202ec4fb434180da06e42c881950b1609742c285e90bce337c4a18340916b005c45a49e181f600b24a1d535095f277438f85ab1a110d0620c94eb1539065612e85e70bd206e45b28bc903b6162c2c28591068219bc5168c53045616b41d981ab095e10640ca8aaa868309742f385e903722d945e4858b0b0a16441a08a2d128643d44ee8d0f1545250e0ed871f0b5a34223bbc2431d791ce64f090a08913076c2c2859119ba0f143248b0086832d942c285910bce4dec036841906822d9c54e94eb0e7233fa1a0cb650832164403182170ae22d9c54e8acb167246d43bb87730ed21e4ca758215112a12240f48b73190a319c589433f867e28e451883411485230e90a8cab0b311ad639787ab24ad0b2632a894307da230a0dcc1b9059232b47418a2d22d606aca4c85e90bce097467085870b1a346435a85f91a2747bc68a46b59d060c4435a83d9237a298c29a8d1b0dce1954161833124ee107c27384e91a25346e1f68c6b09fa0ecc8c485ab0832256268cc25d03720b245168e83195a18dc68895309a2f0f6468ac39f24ed344666f8ced841a1d3a670ce83242a33b4a368655062246f415182d8997301b42fc8978859306e4656825d230203ac07985e90bce28b47418ce10b0e1634037807107a60f548f792772a8a106420f84e709d234441888d1318a609e437382c90ca60cac1fd8cb89a270d9c51b91889a230dd468483fb0b5600b43c5827b0a5647cc99f81c09a130dd429a86530dc650da670ce8311fa4e9490a946d210e23b602a88ec995b208c1878cde8e7332b47e14227884630120dcc25d16ca2f240dc82270e7216342c385e90bce28b46708d091a22460c93b8aab2a1e338c12182051ce134462c6858703b617a42f392d5058e006c62982289a130dd432a894319f316b41d94ce1945a09745b28bc90372089c39c918319c12bd657a900299eb40d41218ecc99c318dc93b8ce093a354ac4f34739a2d652645b281db0c0208ac11693ff003603d496a92d103aa51b4300857113a20c4413c82d90c761b9c329832d0a9e0ccc20c8b7116721ce44f649d1964e0b5ca8586530a9e1062113c25d16ca2f240368419230203ac07981b90bd2179ca858cf50b0e16340378071044e47a45938a2d24ed089e0ed8c8d0622274413c8c530dce194c1968227141506e62f49149037233e412e8b650bba208c8c1830f1a11343e409951b040a090c7324d09a1ea34242fc8b27293249dc686c467091d34264098cff01ba2aac869951b0a86341eac287fc9027371c1218e16837333e42c6825d21ea2d945e485e90bce177407980eb00da4e24038841910460c3c5168aab03721bce2448faf047e3a8a244c24104863a4a0dccb6508322c9c0ef8aed24ee06e424986f3185506e66428b6508322c9c93b81db03721d041d984890fbe167c11382b31025340e1218fba90270a4493f926310263f7c40dcfbb035a3f4a409d0d10b72204c40d87ad0f520e5477e908b1f6533fe74d8cfd84863f3a67cc25d16ca18049ff8cf9293203d40ea8823061e33ec2a78599195648545934cfb88322db267cc25d19eb18049d34cf3812200b2677c079274a146c18f8228847333bc12282391e9533be7d7823d1e7933b67418637242932364e88375190a0c7c6464ce7ab220f141e3922099cb2e8cac891ee99134854a369591174527461ba822b0fb216b464448bf86ea22fa4e0c9c1138a0bd44e84ce38486374a45fc133117e424a670d50b164d337ea8a8243046e39da593d0911fad2c8ea7982412a19195e2af865694730cdc1a68a3892b32564591834116a10cfe1a58357067e2c9a66ec22b04521484a2649f793ee2d0c1a08b2099b71c2c36149f7869a0cdc59649ef8a7e43e21a8c34506a20d4c52144ad8106169425649b993ee278c4dc893913dd3366048939699ab0c6414485292425334e2f69420999f16c429a4c9d86d232741b34ccb83a20d9a660c091045d115622a848e997f07440bc80a90df2302265ec69f0d36244265cd179005a1afc2954cb7a2324882659c5851602112c1b346698e0619a2626c3310d36313247ac04111e9032e06588a6909316dc4244cb18dde1b8433e4cad88463f22085c10b212532ae2b0958e98a70dcc1d983ed18a532a637981b90925328e2d887de994304440164c9f8d360cc264dc6e7193530ae61587d8993b0a841984c858b5a321264dc5b10ca5326635093b6992f1ecc05c4c59814a02b4016836702ae3162648c5c906aa510a618c01b186132360e08c898592) (ReplayFast.packedGroup 6 0x21c09a4d399dde081469ac39f1555301e1208237010606542fc83d5011e010c12e858d0b0e177406e8c07141637cc6ec8def1a0e20546fa4a0b8bd2179c12e81db24ba022499b925b0a52314c6928bb1019a282a603c5e90bce14bc7108c0703b6022499b925b0a520c7c6298bb11a4b1d046924d33952a288c5598abf14e61c140e49441269534c600b88ba9a5f020c516808f0bd2179c2c685871a5e32363788c53191934be3738c9b0b621f7ca9884ed21a5086e045858d0b0e28cc10d4d258f16195a646c8d90917062c1b3402581e2006c01280a30f660d9c24588d90de1065611b8c8d032a023c2ee80dd1a4a3ba407793d11be208140248d2d80d21cac3e384409a4b06542ee80dd1a47561492b4717811e1c5c0414d1f81de3762683d0e508461efa646c2410a8a0654047925d04ba496c5b281b917924cdc2d680830bba037464683d9145a1bc40f6831f064a341c68d94d5040a3e3414b8aab1fd211bc20a4d0781ba341c7864c8d84820654047925d04ba496c5b281b917924cdc2d680830bba0f6437881ed191a0c7c92b8e1a991b0374ac241ed81e207b2565cddf1bc2378c47ec0390b7322dc86f4195811e03740ca80ef0b7214ba38bc0ef07b116e611b854515963d7a0cac08f010603bc120854504ba2d945e493370b5a167c92d925d0bba03741ec8a2d0e2e00c40ca94d5040a0124148806928ce2aac3958fe1015a205c2dc8368832b497412e925b266e16b45b28bc904821c5c7878195063e1bc4023848b17611c5e710831f043703c437881ed976201ac245419584820974a1180dd1e3e3c3ca3380e90bd203c4a748c8d061d020e04785dd11fa065412e81ed00864d742fc85750a9e32e4207923f0b3244642af8d1f1a4a349c05280dd1a56086c69180cd005a03dc0418d691e5a2ec4102815714e2086454540838062532c1c380830e2e1c9c3e18069087e08142118f288437236c41f8f091f86086c7e44d2b80623bd47b78f73040a06fa693cc051bd6390410d8e489a4b54445514d1f83da153c88c808f0aea48fc2fc936f26ba103c65c81951a3d348e46a830e9a3f08dc5998ce11dde1bae77586eb1dd933861028aa2966737dc6f986eb1be9169618182fd1681086e2d2821a9487554421f453786d20d9c125c2a11931086e0418423252e43920f6ca43032a097447e8601011e177406e824b1a3e07b40f38563223243d48de9179184214dc2a6936f0022011c00d805b00ae179c5d8821b058e1bc45998a39299e12b625682331ede3dcc642c42312631e9492b44ad9eb63fb42568ff08437037410d8fbb204608343fec29b0ec1086e12e91bd01ba086c866820d1e9608cc7d7421ba6de079c61085dd01ba32fc92b90cd0f4608343e28fc3087e108c6708fc883db347c1258195011e037407480f1043615842cc853703da1ff42668f651e4a08cca6b8c851fcd1ff62b085990a6e065406e8b132b3634820f6c21b0ac2166429b80dd0496347c031951b154a2a3c0f68f251f760bd4a6b41ed84ba018ca8d8a710ac2166429b80dd03da47a43fe83ca83db20fc5418f0903da43323fec0472199086e04780dd032a092c68f8031148609743008b3b26de532c3fe8d2320263d947928385040a29c40348a9f0436086439384230e2e2a2c830901501ee07cc045840b056e24c464c4d238a962c4c69082052199348677a82331e2d1db677a8247040a1db453894c1153d1ff6a65803100c6546c5528069151e1c9c39790610f561ff48098f251f760ba40f947fd8a961ff268fc24b1486065412e88fd0c02023c2ee80dd180a08cc68f81e70ac6460488c91bd22f2308471c8e2b0a9a4dbc720801b00b6015c07881c1197e495c3d187c5087e108c6708e489a3f023c0ca824b180a08cc0dc8e391c562c4c0478195180a08cc7158d1f0ac216642a68e611c2e546c55286611cb5347e2a580391c822c4c6f5855b009a385ca8d883f154a2a3c15b82f5254934669d2878b18d530160778dfc8497065412e88fd0c02023c06e8237048203bc9e88d190496079c2b1911921ea46f48bc8c210a9a04bc9b78011008e006c02b85e7176230147a68f671a123cfc16386f1166628e2684c20d05365342602c08f032a1774521823701de4f4406e8d089473079c6108cbf14724e02125c237048217740478195148603bc9e88d1901ba092c07480f1180a13347748f4d29aa3216148804103160faa602c56101ba301486f8d1b08421eac77392d10e5e011c034820d190a3b92125c23704821774047860111fa065412e8a4301de4f4468c80dd26de03a40788d1f1dd253541028aa5151e29c454f870505ea092c1bd4d1f846e03746028d1b18423bac68e84231dda42f4045840b061e02ac46a90eb28d200b268dc0491a35347611b8eeb29f6012c10694669a370814a334d19948606542ee80dd1be23426ac290de99c34e142058b332132505a642c3c506220c3c1508ce49487023c0ca80ef04ba290c7bb901b1ca208cc7fc8c85008e01248bc8f30990b152c72880dd219a08347e78b13855a0c42521c08f032a03bc12e88fd0c02037429782370a8a3d7c52191bd1597566c7774a43846e09047a98f5f192a151404780ef0a5e03c42f485e701d2097406e936f1ed6012c866820d040a3d0c777907d0ac643d48bc82c70f662ec465f94510766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d487a9179124a192c38f80110036016c51c41059ca2012c6c1870f266e16b438f842d09f243d481e951b1f9e15243fe4083804a097404780dd046e020c375890116ca20040778389120208dc5b280ef27a246f42ee80dd032a10843d28ee9095e081402481048f4b1e9486f480184ba1bac5b2808f010624048de823701ba3d7c77780ef1a3614ba375c083004a09742c285910e1e023c5e483c5287a179c24481950dda16c436688d6832b1c3c2f3848901e216442c283c50c924b449c491bd048208dc03586f111f205ec0bc923f1bde33847734083804a09742c58585011e4dbc0418195011607640f390f51466308432586f08caf1c3c87a85e70e3d065604780250b22020c10f82370372037412e8b65032a0e266108bf71a3613320cac0dd011e00942c8936f0372020c10f825d16ca022c2c585850712179c45a8a33085a13e4516819519c234721c4c25d16ca164404582370b16161468f85e7116a28cc27c8a2d298a080c551421f881e4d72041c23703720904012858b0b0a1644387808f0bba0374074825d0bce03c410f808303b243d48bc864b0e3e004400d805b124a2c0447c925b015a05e41d588b91ea5087e610925d191e324c6838c94832b151411b8ee929863d9c14d94d68107020c04785e704ba08dc0dc936f048200942c585850b221c3c2ee80dd145a22d40ca821f006233841c4935d0aea02b458e86eb266e496c2d691510e3e13e44ee838f1e090e267748f0d1e363c7443981bf09f2434a10fc0dd043e4d742ba80ad163a2ccc99b925b0b5a454438f84f913ba0e3c709421f9c62377c6838e2e832b090411b80dd032a33847938f1f1dde3c3c9ae887315d213e47998d091e01065671985750a5e38847218e3b1bca39340ed925b09ae0c641c385a10ab6394c4008e028107179c12e81b9004a164404785dd01ba28b4120823724ae1eac3d1875f0f8a020c21f8aa303be0654106820507124cdc10f85ad09f23bea1c4ceeb08463bb210fc205041a196492d8873063210b427c8f0b28323bda0cac39324ae1e8c3e2843f0f421eb401c8acb040607b499b81950b5a13e460e41ed9bea108c6f941958cb2496c4398319085a13e470c937d1bfd021e14892fc810700e41208545046e020c6708f271dde3c3c866887309f253a2041c2410a5e388492d8873063210b427c8e031ca653a493c4025832a225c0418195145a0f4c2fc80870bba037410f81ed0049087e21083b70436349c21f87c50f46495c792901f040a54c210dce51126238e2012ca2d1a6203740418087032a17e41e9825d004a2d941f18a2d075a023c2ee821b043e349c69c8c87046605e46918f25040a34ca10fca0b1ca10096041819507a617e404380dd004a07b661084cd2b3a305a012ca2d1a62037404381950bf2326c5e48025082a07b4643808f0156029469780dd0106021c0ca83d3043e011c646421f811e03c407489e083db023c05580a5015a03740418087032a17e407885e90bce03a412e858d0b0e076c99b925b0a52314c0f68157063e057c192802d008e0efc1c48657056e087c7928fe7040a139c513421f8a96495cace90cd0f423be479a81df043d009606e808f0106021c0ca85f919362f2447f8c87123201040124d2f9a5e407a643cd3904663484ace8fe6804b03c42c39381190e17a42f3858d0b0e4e040f68bb118a600943a04d399eca567477a4d27a0365444a538f3091ff023c2f485e704ba020c47f81949937020c0ca83d3010e394406e85dd0bf2282e6918e3891ff16342c381db24b6314c47a81ec8e2f53347bc448b9eee08cc7fc4195811e03c412e80830e2e06540f39179184224941cf88f4832b1c5c047936f11fe023c04185870b1a03bc38b80431416021c2ee80dd193606546958cc3040a122a661cf291e5a1eee211843f0f764a02245c0dd0bba023c041808701de161c2c687170086282c64d8195299600c46964195810e023c04180ef0b0e163438b80431416326ca6580310bd2179c06e90252a223cc47bb8d83206a01a4119848b0e4e3fe40ca87ad0bfa330c8184c9b9a4e3942256c4ad1fcd32167288e411c7232147244c8d8a964334a8d82051626348260acc070062532c60a80690e5e1eac92b9013202a341c7924c1583c608147928f291e5a300e2118c02980f37ac7208d071c9104d680d90252a223cc4728854b009a4332043c087026a225e12e91bc826b021c0f38c2103b2020c047936f026a097487a91790022006c00e805b00ae301c2f385e901e22ec444b81d9081e305244bc58d0b0e023c64d889718a623a40b98160980f021c12e808323020f62520c30305fa290245cc1d901ba326c44b8a391bde3d347a782271ea104d60438083011e022438b804301d2097407892d524b6016c335813487cf10fc3dd83e6902b028c1b3448b802e0e7c45c41958b1a161c29a85b111b21a7c2454087848208dc0418195145a17e49b783d5011e010c2c685870bba03746038a0b1a7220546988086902b23fc7738f4f1a0e3d42043c08f032a20540478083032a0f542fc8a2d046e301c2c3858d0086282c69c85dd01ba021c6108c931a0e323a043c08f0bd2179c041858d0b0e32340478083032a0f542fc80e901e2161c2c68043141617a42f386e7193616c429a8087031634ee0218135873e02e2043c01b0046) (ReplayFast.packedGroup 6 0x3f7447fc53f27aa04d23b6c1f9004a097436f86e50e161c3c2ee80dd0eda2ea43a78cdf041a090c584880091f314e487c48b7854e320a400c237006243e4742476da93203745b2876d10021ddc536480184861bac45b800384823ac47558dc90422000c0df47778632332c3ec476d902633fc1218e991d2e3a84584800302691bb61568407a31208fc4d641f983f21ddc203825d0dca1c3c38984a9080e00fc38787130dda1db465646ed8e161b7444b918913ee482451d44a981e60c4418784a923de0ab468a8af48caf3b4c11f8ff8895300fc677946d15e907e63bb8407007e03ac079825d0dca1c3c38986ed03f23b0c5d48fc3047e208c7f684a9185604cc68a902683f31ddc012840704ba4dbc36f870f0e26177440088f901ba01bc0fc91ef0cad07e641181f9091123e6013803f15ea4e94a2448018eee101c01f802504ba4dbc36f870f0e26177447c8e8119be208ca12880123de2402400c70f0dbe200247cc0eb01e61b9406e8c2b035e23e447f81330caf195c480cd15205a3f5c8208423041e272c55a83011525195e81c865719fd23fe4118c7d091123e6372803f19dd22de1208ea88eef1774012825d26de1c3c38984070eee090c45b88f9061e344c45c48f9861e51b445ccafd1d5d22de2ee802504ba1c3c389936f080e2c4c3bb48978e1e1b7c45a8cad1003284468c47fd941a0d9a3bbc6df0dda1b345d4877704863a5a3bbc03f01e6208c12182411d5212a48f78d151d7d1dd61cf950a8ddb00fc5b28cdf10461bb43b6cd131d051bb636f8a11109d1b361c280dd0d9a33fc1218e991d422c242d084230aae0022375c2411d591b36411803f0d9a213c8be85170e711b3641191ef04861b3468a8ec71dae108c1078ab28d9b3b4432bccf5095b083ca9844a98dca33ba244cfcf1f92341c78444078bba009412e936f0dca1c3c3898104847739dc11d8e92871339cc6838ec8820b0374041810507b60e245d4902916ca101a1c4d50727ba0e241ed8231080e2d9409a92d2880f1064642821115390e268128e51026a40e2082c0832a0e037407980eb03720414761901304db56149b9410583724f74a8380dd0462155c1368b6509e20e249bc820f040e3a8c0828e7487132d94278823517b2083c1038cdf020a3bd2136c41907ae2db2118d4d91dbe40845b29373116e40ba0dcce811da6409480d90390aae2f64107820719fe3cc402981f925820b14432408381ba090c04183db03723b046e6821b84222a8a0dccdcb048608dca838cfb16ca1d3c09a8e84832b090c3bb8dd11da204d610890f88107090c11b80f301d6020c5b28ba909e23a1401c855717b6083c1038cdf1cc604168be805303f20b1429081c10126101c047c40b0952107a041c0f301d6020c121823701ba1064082808f09e223f473f410584860904754950b16263a5a047c24301ba023c5b6806f00e2542c55581e1040e04148be81f920ea07041628e950b723a62082ce690b7239b2047ceb911fa3b22041c24304823a043bb8eb71d5a3b442ab803917b6083c1038cff1cde45f402981f90a420b1466c81c080b7024c229840a804b179c04781b900b62404012825d0106164404c85dd01ba03bc0828421043604d41ba83731842133411882050a4a331c541826d151504d606e85dd011e00942c2858b0106097402d91bd0372240438780ef0b2222d4082842104362d9409a86e70b5623a485a80ad1966321a09ac591032904162c888b516ca022c48091bd0b1616143878099078a28cc3248105026a1bc45808233184213346858525031649f210cc2331c5506e602d802504ba162c2c28591011e2f2496883c5287a06e410c935d015a1b3446b88770b6203c437688f9018908662f3802504ba016c5e481b9237a020c04780dd01e208641c485910b0a0f1432492d1018a1bc447c8179190d0866047802501e2097402d8bc9037216449689389237a020c2c28c17180a04d4062823311f205e471541b98b224b4400d870f28b6122202dc083004a09742c585850b221c3c04780dd26de06e42f3805b0116087c45a8a330e3e43d409a821907133084ace84cc8433023c01280830372179c2c8805b0b0a022c9b7858b116a28cc12e870f0e3e43d40cac4f9145a546c55141359c72305c21684f91cc2546c4698e16820b32947b28dfd1dea1db427c852505323d2a02dc08f01e2179c0748083020a04d40dc802504ba164438785dd01ba22d402d804326ba02b40528389180e34ac661820514e208645458b0106e206521c4c5850e1e0e2202dc0250b2222d404780f10bce03a40418105026a06e412e85850e1e177406e865704661bac87a91790c961c7c008801b00b612b451c82008dd7177404181050372037460a46579ede3d946fe8f730a96300a1c4d0f522f2080447c871e826b04149b78083004a09742c8870f011e02642ee80dd042e49740448b6528b64cdc07785ad0e3e10b427c90f52a362a7c5388a8f236a1dd460a8a9d0ede15d4056824721322942082d36f0106009412e858b0b0a1644387808f01ba40946c180ef0bce394402588b5020a022c10f8a332036195c38f84f90a9654445418fcf151e0b743b04105810600942c880dd011e097481280ef0bce041424588b501e203a46c1858b0b0a1c3c09a935d015a32cc37381958b6223c209acd8301ba)) (q (ReplayFast.packedGroup 6 0x172c37486ef05960c3c1608b1306590b2e1218e970482208c75493fb286d09f601c81f98ab2055a041ca2d010507b666f884f1045020e012825d000617aca7086ef0bba020c32c868104fa07e40f6427d84ba172c0ed945b044f32449d2421387123b42041c083004a097400185eb29c2172c2e486e90dde4dbc2ee8213044e39e4589803f19be208c1749437109e0e8c29a827d18e1089e07580f30dee1ba43778b6528b6512c36680910622070418782c1055a0cb2109c5dd004a09749b780030bd61bdc08241f9855a39e2041d135004a097400185eb0dde4dbc2ee9413010507b611b854504863a1473185570af6081c404906103e6065615b830682af081c5ed40838dee050ca7086ef0622020c01f86cd16ca337c41191e9109e34547414003a6de009412e85dd0dbe1b74372870b0e1e1c4c00180ef02ae06540f68e41205203c407480dd006214fc10889311e5207643208bb115460f6c02181f91ede282c1198fec83f3496c615866b144e3fb20f6c1951f860ba472090291f86084c07880e901ba00c429f89311e5207b402181f91ede08cc7f68a0b176231f4165878b066220520fcd33724b614843b641ed9c8240a410983db1545065606e8195044e0bd40fc852d01ba40e47bf8233201607b43b0c7bb205d07e629681f91fb90bd606e82f501ba14b47bf8233266a402a17ac3db2a0e012c09a8fdd041a1d8455282f5151d089e0ca80dd1ca237f472f8227046638ac45f950103da23f63dd8e48917f14fc1079299101220443d6875f03164d941b48e490522108c83481e4844f397c2ab81951c72089c6fe8233266a38aa113ce5f1c2e00e41078bda832b03c407480dd03b6022492d8227117e23f402185b9185619ac05c852d032a402a47ed25b07b62a8ca868641185619ac51d81df26cd22fe99b852124b6022406e876d2a1a2a8c1ed8043117e208c7ee852d8a7e04d2113d25b266e14845b2808903b603c407480dd190a010c11385b9185619ac71581950171089e70b88bf1045055e012800301de1c4c387870b0dca1b7436f936f04ba17741138157068214b402180dd046e151412080311eda3d3c49882111dd607645058bb111fa19047a04a0b81ba05e49c0836918b20a44023876091fb07640788bb107ce31f2296c34107b608dc55182111ed9089e2ee802504ba4dbc36f86e50e161c3c389800301de055c06e8227266a23f20f6c043081e4e0485e8bb10a5a1efa004c3851bea07b42d0800891fb23e447dc2370a8a090409a8f5891f308dc1208dee918308dc2a28f711f023dec2d084230d4e290a456c2371ee91efe0d78c9d014602a42dc4641858a0c3a113c15701ba089a174c8fb002e2304a1282e911590f9e46a950a844f08dc2a28227026a3d240fcc20d03f1089e11b95011bf6083c0fcc3df1545055e07880e903f2055c92d808903b603c40748241044e0f9c1088aa307b6010c2dc866b073e325a1f3d3351fd5089e99b85210112076c71f8e1d18564e6c2dc8de10156081c5554195873e28ea0abd3370a42167c92d8b650112076c07880e901ba15141208195044e010c2dc8bb1185619ac0ab80b9005a104c06681e7026a19047f7900708460f9c52184bd14c904d60188134844f09045b283db19c22a8c10886410f7e4e6c6158fe5044e3fba3dfcf2b044e3c8a320cff71e5e4e6c615419584824cdc290925b16ca02240ed80f101d203740ca80430c8216e45d88c2b02ae388470f802d0846011c3df87ee8b731e2c187419584822d941ed81951546078410388f9273630ac7108e1f0b72386a47ccacb158d07e699b852124b6022406e876d1c2a2a8c1ed8043117e208c0fc8eff1f82382c41fc545105b00c4498476d83f620b4a1b41f9a66e148492d808901ba151412081f9008622fc0fd8e150eda4a6440487ad104620fc01888f8907f2d9441f8e0d21ca376a41fc8231c1d1db65b28641009620fc3b648bf83b650dc41688da907f00c402581fb1c2a534482781bf1f8d1db60ed8fcd1fee083461594d10f16413a320cb6503b638a47238e4f1856341c3c593bf1bd107e61ed81f90c8200c410888f88c8309043b688bf286e09e418c8aa30c8238923b6c1fb278907e61208b65032a33840fc9437063220b478a41f9907e07ec78341959c6e391c47e8e4e80071c3c385802504ba177406e81f90eda000c0ca94d9175227be47f874e832b526437280dd13de40a47618e41042214fc9ea823f1fda1ddc1878f99056e0c446118291205606543b049ef81ba27bc76f88ff1bad27be06e823f06220a444f78685055a402a4f7c2ad1c5526b68178d071e7524066038e5080071db40fc802504ba1c2c38785dd01ba000c5d488018e9e08dc2a282431d0a08444004003a932000c480493184162f4a480c6e501ba09041218ea91b9a3b043bb803104223a3418782b70622308c1488ec529a2065600592a280072d9406e8545048624040f081951626000a480c2430482037418882911202012ca68490186220ab46e4476d83f2009412e86df0dca1c2c38785dd01ba1db4480893129b22ea43a7820d1359272e1549332935b4f544f7493181ba2404a4c8b6512620b543bb8657135a3b0c11f8fec935b26b4106820f1cbd26b69ea89ad1dbe375c58490f8935b08fc7f881bf1c5524064808fc292630f7c41f49019c2e) (q (ReplayFast.packedGroup 6 0x9412e8003237a177406e8cad10463c247518fdd0a7e00d40ab8931005d055e0128fdd04ba000c8de8f090ab2177400483d102ae3eea09ac6df2595041601281350dde1b8437486f70b92172c2e68105293207b473c82270426304c33c82af060e13946484213a9321bbc1094227a932000c0128729116a23bc10941ed820a526409a85cd0b921b843778003004a09740ed945b00364d3ca3b81ed07c219e40fcc55118ad07b6082802504ba04d42e493ff01ea07542e6800328b6006c9a7944b16ca526437791bd01060c3c8c181f8820b04d42e685cb0b921bdc37086ef004a097400191bd01e603ac632805500e20f44a3b8a2d020a39e40f68c130cf20abc18382c90a3e21020f6ccad0266084a082c6f703b62d94a2d8419012207040998c6916160c3c0828aaa826b00942f586df0e1e04d4a4c81ed1cf2084e12e8003237a31ac65641ed826a526401285eb0e261c3c38586e50dbe097400191bd16ca2f240f683e104260c3c16c8777164646f45b28083045208ac00d8521079a421c22f91d71555084e012825d000617ac36f870f0e2604d45b28bc903da46f470a8201a33e2aaa0fcce15155507b6a4c91bd19ba2a8c0419414826b00942f58003026a39e40f683d1007e225a0f6c1351cf200942f587130e1e1c2c36e86df04ba000c8de8cad1d0631ac0d7813324ee107c27481bf86ce0da413c8330837347a441141358006015401280f30bd61c4c38786e50dba1b7c12e91bd16ca00245e483d10832542c5558105061e2c4c05081af02660b041e6832d18d90416121889881431f64041c2d718ea0b62017c823061e204a004c00304ba2d945e4937b0a424e9a001c02504ba177400185eb005e03bc00480832052390481280dd006214fc10889311e5254140238d2c8107009401780ef0012000c2f5825d284617249b785dd01ba020c0508105026a14b43b09038826b23f4728410581ba30142968f7e8107009401780ef0012000c2f5825d01e203a42e585c926de177406e83db116a041429694232a0e020c37b80dd20724084119900b026a159ca82812f0036249465f8c6f02be1eec9a8902e826b012ca8690cc820b508ca83808301ba397c71c8557190a08cc04590bd26a238ac05680ab02ae31bc6f5815f0401020e06e8c05026a3dfa004c025000617ac12e802f284603c407480ef0b961bdc37485dd00120d04aa380830ace54140978011008e006c49281d90a72037411b8241006208447a7806928ce282c65f872b1eba1a949b28817268a3da2041c025000617ac12e802f28460024aa380ef0682177406e8539046e00c44988eea8013009401780ef000617ac12e942301e203a42e585c90dee4dbc2ee80dd0106159ca82812f0036249408285390aae14b40ec86f701ba23e42978cbf18de057c9a88008820b1774012825d26de000c2f585c9005e03bc04186f701e25414492801b0022159c09781d9284603a42e586ef01ba30fc45682370a8a00c447d8105197e4e040508c6f08263dc418d815f247e23047bd85a1084606fca1b8a4303be0abc496410583b21bdc06e8237006223ec7b187a5197e108c6378f7102be4d42041d42301ba020c29c8557020a028429680dd0a5e002611b8008820b020c2ab80dd0a5a508c257810502af00e40ab4105846e347a041d42301ba22b4a638083014208dc6838f708143103c85e4083a846531c61f80dd046e346c7b1402f804a020c05080030bd609742ee80dd020a40a47618e41175200bc29f945b1262006ca828f28820b009404180a1000617ac12e85dd01ba0414a82801b28b61d3c47f94d8820b04144f7810516ca23fc4804105a07253645b289ac8143020c01280030bd609742ee80dd01422ea4a2d801b2a0a041429c82431cd620b46e6410584863b02050c02504ba000c2f5808322d6526437b86e90142159ca82801100361be4a2d8e7918de0cc413c91cc81431774012825d010603740508b65100102861218b09042602840828d07026a373a082c1351ba1028609a8dc28107009400185eb0b921bdc12e85dd01ba03cc07594e1010604148148ec31e522ea42ac82070a7e08fc01a81db28b615f47f6801b101e20449fd87310ebe3e64847829301423f0a082c02504ba000c2f5808329c21bbc0dc81050d0207e474382331d660ab40f641f98dde1a0411f918903da0abc33c41ed8dde1a0407580f30dd20c1c0f6836318e2259416093ac83db1bbca094105804a020c0dc94d904ba000c2f594e10bba04145848e75040e4a64404906103e60adc6564105804a097400185eb29c204140dc823f23121bbc589803f19be1dd40f641b9804a097400185eb0b96076ca2d8227004a097400185eb010604145b2944b03b606e4012825d000617ac37b8083020a28b425441b9807e53842e586ef0bba0374244950b104650dc4278285074221da082c083004a097400185eb29c2177408290291d863ca4809803703f1041604180250bba541c0dc94d909e2155c08286590af6203c3d493dd072d06e60129507010603ac07980030bd61bdc12e85dd01ba2d940dc82310aae041432c857b101e1ea43e5843f08464f3a082c5dd004a097400185eb0dee4dbc51681048107009412e80030bd6172c0418ba903b6516c113802501d6000c2f586f701e6020c5d4825d28b602440e0944b0b92) (ReplayFast.packedGroup 6 0x242a459c301124103260e480c88e5b15a483645f7860217da301c6030e5922a64bc806c82bb057456e44ab87a612aa256c1e7095901d60e38074912f072c5ac4479897a11e2064c4f30191220e1a589128bef125c2fb487784164ec241dc0271191061e36591bc82f7061c0bd883a901f203ca408bb4909f0c0c4cd476d800622943b6408f811e1062420c419081620fe267841e8f97426c3e5477da4be1df413a481585aa50943c54813902a204a416ccb70b31205e1808a1c902b274417e830316c1204e54a8abf06022732407cbb5174a2d2c49089fe901b509446d401997ea00643fc4801820e07023fec72b0b611ee67db8fbf1d3a3f5c7e587b91f891f662c2870f11e2253a3e5c9e505ca277a3dfc027118d1eee142832a8f4b0724332c701196905be8e0816e8c1f1bf430786648eef1d04248433986722cb23bac1d109a6064a3b6c877199d1d8659a83b28e9b237c27c47339e1e0814710473180824a4a396c31d05111cae04984048df3163429a46ed814602a401646e586d225841b146cda55e1f7a361c1d101d601bc0388bc08d07544c108890c8717014c1c5468183a202b407a467b88d2421a335c66b041e0834714466b9f5a084470343898712083c1018f1486f71c141bd46418dce328a2e5c3f7082917262e485cb18d118b60d7880c8c4b0a9c62745a58e9a0da22c0c2071e1115ee3878567982617aa29cd0d31c1104160829387005a0fec29a452d9faa084470844fb829e1ff2278c20d0406379a257c70f0bd617242e5862d11e512a68f084a8895b308427d44a9a30e21da244c883259a189421744558e1e179c3378b00887f25045d143e7812600b21edc70f0b220e8e2f585cb19210d2638086af23420d221d0c5a513c60bfc4fa428585020a14183439783aa03d21c4cefb040e3eb21a0ce270422401a19bc1af012e1e2a17cc03712b622a217ac34b06ae2d8a174c35114520d3451742cb812608c212ec337069628d211acccd079906ae1ba878b005a070408382d8819702b40e881ab293245ac07a86f9019508c628d8bfc844f1c14a5f421991aa526202ec63900ba0bc417c89ea80bb01740cd41ed807e1cca082c12d08a9031677e82071f71017618182ff13a900be79f82351d2900965588a91155e272455486fd124100261b981c080070024012825d005e1c3c2f594230b9617240778003237a177402e821900121774012800304ba46f4077802f0e1e17ac2e5942300ba1ba42e480c5004e0374a868105144e482464889f6820b07b429f81048433009c32c821311f207e410585811012418495882b718d1031601380190d850176004802504ba00bc38785eb2846172c2e4905100ba04d40018227004a00bc38785eb0b96414402e800901e203bc09a8003018a05e41748025005e1c3c2f58009000603bc078805d20a2172c06281790431089e118822702f20bd2113c22705960d8a17ac0250006097409a800900ba00bc38790510bd617242e5942304620ba61b482cb8cf20abc60942318dd208c40c882c98c4e5582118c0430dd231bc113938108262a24ab042278dd203c45d8806b06620f340ee813318d103161f080c484330094017870f0bd6050c004825d284604d400191bd18de2a24387867b0aa60c1ca1888b283f3090411b8f58820b07b4690882d1c5502860c588b706d1017637286f70bd500be01280a106220a4418782b7005e0024077825d000646f408281f900ba07b469092b120c21d5c6c941f9855a055a082c0a1061e0adc017825d000646f42ee810503f214e402e82130416156482692b0842708dc1208ee680bb00940508311061e00bc004813504ba000c8de805c83f3041401280a106220a44017825d000646f406e94d5298d041601280a106220c3c017800901de04d412e8003237a23e402ed4e718d601745e685eb0dba1c2c3898d310f7d02860178025001203bc09a825d000646f42ee80dd1c2a07e4050882323d20b5c02e8bcd0bd61c4ca9881048143540405094fa83f30094004825d000646f409a81f905d2208c1f382d683f3009400480ef04ba000c8de802f0bba0374a8095210a7220b4a7d41ed9efe08cc8054157843237f2050c0a11fb904168208f391cb6028629f882c805f009400480f101d203bc09a825d000646f42ee80dd24ba4cdc92d84fd005e01740508c2b0cd60c3c4118e15144e3eb477d8faf107e381a017c00924ba03a407886148013000c01280090e1e41442f5802f004a002438785eb20a21964082825d000646f42ee80dd2932055ca8694d90e9e1604407872d03da012434141ed806201a20abc5c903b6516c00d9477269e0f840fc87e8805f172c2e4870f04ba46f4079805518ca51dc0388bcb0fd200bc28f802718a20abc183402f8dee18b44208c688013041401783110dda0094017831105220c3c082813504ba000c8de8009293231ac0ab4009804a09745b281ed020a000c8de800907a228b420c92772a862aaa0f6c025005e0c44148830f020a04d412e8003237a04cca73840702af009412e8003237a04d4041837501ba028411580f303a213f419f900b1e2e38ac29f94d6805f0414012813504ba000c8de802f23d20b5c02e8bcd0bd61c4c0ab94d919be12b47414157804a04d412e8003237a00bc16b9499020a2d9400483d10832542c0ab402f820a)))) (q (q (ReplayFast.packedGroup 6 0x3ac0778003077a0c4418392db1a620984203864b00e201bc07980eb01de46cc1ea88e709f21064129896510a1101e372836314160cda1dec2ad01250e8e768824320710a5614a8b4686532d2c4ff86b317690a564f28497169d04fe09280c8812704fc1838071004e03cc075806f01260c443258a1d074607043c5807f023a4b6c07780dd05b6018c1948163107646142368aed052a27121d1c1af05b2093c83a917c865303ac079813f10f108c632b82430dd5053e572813a827f03cc075809300e201bc01380fb005a02440e0802500060b6c0a7830f026613ec11080ef012a460c079800300c608c4282813e846303ac21880ef03fb07f44ac94bc83fb0b2c4ac8bc50486281a0a7c02701f600b404881c1060a18b41be8261044a4e1c233891107ad024e013807100de03cc07580ef0006009413092030126053c07d802d012e07f418389c3230a1dd42f2840283fb045c04941059cf2101a049c6bb000603cc16d8063020a0c3c04986c908c614142739087027d024e08280eb01e603ec038806f004e00b400180ef01e603ac1878261012607f404b4093812620bc160832914610416013810508f63042082c02501de03ac079806f00e204140018261060a0e8c01380fb005a480c11886492aaa483c0d7954c8747148487f85e4846303bc07580f300de01c4182802701f600b411881fd82b628c2082c027073e0f5c20c858f0b1204140fe42f986420d8a14bd01d052e3e52165cba11736125c4fc41fd804e0c1407d82cb005906ae4f58268804b06ac01282f90ce60f4c0fe917b04d107f645286730746099a0d5c02505f219cc33683d300aa03bc07580f300e20ef418381ab0266421c27281c102121b0c01684170122056c47781fd13561a4c47b8a3083570ef4183807101d603bc17c802507a601543fe888f09f6277c36b8c350d861e2c4d682c5035527165a589ff039a446c09d496592320cda447c46f10751ff607583bd01e621e227dc00304c10ef617c862f00490be61e98025259a09a401283d30cf24fdc1de830718ce259496681ed00aa03bc07580f300e2098444787fd09f61b0c162878b04b601fc0d5809508320be455547fd877a1aee07980eb10f113ee0ee82c10d85121e160831b03810be606e887902c62bb414a82f91d150ef601283d3259a09a4012830520b20f4c9fb81ed259a03ac079807104c2096c1e993f70dae0c1433c855300aa03ec01682250122237411881c1077a121c29a82a30c0d105e01189db03810be617c92e4852b0a7414a8e9105f23e5a0d5c00304c20d8c3728221026628a412d418989b6107a012c6bb03120c3c0f6805504c209a412480ef01d603cc038914902aa1b7c0128419082e093c04a81aa882f07b413480ef00aa0c3c13080eb01e64524370841704b5009602a830f0312098413480eb01e601c435d91632396452436f86dd0dc21c3427d83d30492055407782db00c61ff40d5825b143a08845d1833f138a0094a9695392a6d1ff602a830f0312098413480eb01e601c435d91490dba1b8438683d30492055418882c50722318c22993e30ffa43b458d882f13c11ff61db87fd17ad13ee124815509f60d9c64e81c1141708843c549df8bb251da35dc189061e07b402a826104d2092407780eb01e601c40aa8a0b0d761064517825b012a2c443c589de945f09240aa86ef145206ac099882e8d77282c0c4826104d201c407980eb01de0c3c0f68055082f0b1420b44fb8d7613ea20bc24902aa03ec016882f082e118c3694a0b83120c4418782db00c6282c1518ba3027f49dc09f4a2da57a1b2a505cb1303120984124815504d201c407980eb061e0f4c02a82c5049e070436180fb005a056c5054a29963251da50ec2c1020633cc0e04a0b84d203bc5558bb5176615e451b952e93eb09e455b808293df000c4f5d17b04bd062602a8003222105f60c4817d038105ee4a3920113c605ec20a49e38076251c05a41858c9606aa0bcc18502f20702369c6d32379277e605802c900300b4081c103100127165dc8b4d140223cc5d349c383b20b1442842dd93860b744e242f785ee2a02083c9df020d276e16c815b26010a262d38402820f275c17e8ad8801351cc2fd81070206002414444098b4e1022178ca01174e125c5dc42df85ee0bc416f89da936313244d849418cfe32c44a049df85ee0bc44f245a78b4e30e22eac5a70baa30ea477d555077a23ba4e8caa7155a10e44c649c183da22a209fcb4b13fe04fc3838bb280bb01744e089d1060250e24e8ca771531273e6338306935b1ae433c49ab8e3e31824d3c35706962b7a4cdd3a1060d25e62d685a9186925969fb87110cfe19e438f8306926324c45b249618da246a24adc37518ed24061ad8714906b148428c8529128920ce41989cf12022a5a419c8351065253e29085190b2d25061e98c009263480c83c492d93522e7c21c8bb28cf31b9c36e867892431bbc374860711a122ce37e88b285c3148c170491791ba181a486c34f16411f2e3e58a8487172294039838b0a69240e55e89031565242e468843492030c0456143a18742548a47fca5b0af2297247ec279065a23ee373808291e71c1445948f1955e272424b8aa891b7194c40648c9930226ac24b89a6918f444c460c947007a01cc4068a09274122fe3878b00916f006c48b48b58696) (ReplayFast.packedGroup 6 0xb721bbc9cd05e62a5c54d85b720850d4e55e8ac106a616dc80182931f3a26bc3c3867885cb06f40da85910032384401882e50b8619647ec854903ca1d6c40e83770d4a18621bbca7d14fe16dc7eb42e585ca19c438483771f0e0d8c1b4831903164232172c2e50b872d4c3278fd7085a090c11b8e9d1e8a16fe04485bd84a6516a172cb5310f632c435941bd803206f41728a7a8a674bf471942e5939a0bcc54a41bd836a164400c81bd05ca29f43138a7f0b6e4bf42388fba86933d0c11b8fce85cb06f430481b50b2215c400c89cd157a2a54172862715810b960e683450b6e0d243689508837b00644e6801914f600640de87090cfa254c55541bd836a164400c86590ae222f454a8abd15820d140e694a50b6e1e5c3ca95090fb620ac36a86d10b8216fc2de85c30e7a19945598a730c22183425d92030ea60eb41e787e708e6110c0de42df85be14cc4ea82e513a514ce17e82eb15a1145657f85b716050aee30d85150895006600c81df13b20bf456d40198032077c0da89d915b6189c58188950f2e1e543c2882b05762bfc45095650b222be431d864b1c2a04948c78ad28a2b223404142bb8e0e182458185b7069a14cc35784bb0da21a2c346882515f62b542b8923108ca0f8200cc1e3036a19fc2c485910b1e077c3ba8aff13b21c2433e863b10f632c463386a50cb2238c4728adb15a600640e694a50246167c3cb8785057a0aec10281eb1c3218642f885148eeb077c4ec81b50cfe16441348083036a19fc2c88cb103be15c456d8aff1606073444a85b7069a1e5ca8487db0daa1b442e091a915e612ecaaf8c0115f20eb41e78125214e120a395c47107c11b9606780828daf019c4d046c388c615aa35dc56b22e11ace7c3871f17f11a4e2db95090da2199233cc3191d0519ce234856ba10e4164246848f0ad64efa336c2490105195e32b8243046e090410287f31dca21cc77d465789f6540412188731b8d193e7eb8243046e090474e8f4510e63ea227dce070482385a203cfab04823f6a1bbcfa9053a3f62130c1030519097e2a790a083fb4ecc55641b59546077c5714189a94a0e049dd8be882c332f41954025804a024e1bb808389f6097a012c0252a6a4e940da830f0106195409991ef11da1242041c1b506220ab40da802500f603bc0418cc9242a15ba041c1b506220c3c012894300f6000c13080f301de55249d2953500c6062401f802d14221e2c28d8093022e472c8a484c70dbe020c0b0409380c601ec9d280ef000609842cd8189007e284490a8117012506262038117031207f230fcb110d95136611f8ede836b009403d800301e603acaa493a52a6a136432583050c3e189c38491b3036a224c327813323de23b45e3464f89561174454847309d621e230fc4d9060a009403d80f301d655249d295350c3e1b940d786128c3f00944a1802500f6000c13084d9060a192c96d80f301d603bcaa493a52a6a101c454803f187a00b4508851b2742096c19292ce8a0b4ff443c44d9860e0ab40128943060e009403d92db000603bc26c88a9007e28441188b3d1546045c525834b2a6e54e45c744d9804a01ec001826125b603bc9d28407a40604145b688351081024e51d8092871752e480541fd96e62dc44f68b3916d222cc5b98b39069e29120bdc34f0f49024e7888aa2804b009404984070006097c1c5830f06220a9428280250126101c001825f07160c3c6118311054a47bc2e79203128e22941eb85870b1a17a42fa8535108a05ec26c87fb27de18d4263840503f915be57a82431171136618882a50006097c61182db061e0f5c2c3858d114a14d442291ef0ade18d403184d88adf308c1eb85870b1a15ba0bdc00304be173c063803b01ae05ea2b7c9450209141665c803f026a4e8403944078126101c62543dba0060f6c800440784c2024c012867507ae1544339866d04920554203897904a60e442b78bf0880f024c33a826901d6101c61e825a880f09a4038806f01e603ac20389c3060d101e317809287b7177c7f9438b8cea19b41eb803f0aa201cc1c5861f0bf6266a1c5c07300a6031c06b8675114a223461a825b0b5a0e2a049c093062216742034093804a024c1ed91ef061d114e01d932f1269024e04983db061e101c28283d50b0e16342f485e708a60874027817ba65e229412f817b0c5a5492229c09304be101c28285e70bd216342c383d507b60c3c04988a5004a480c229907f2246069c0d4911314c618b412d8b11128a33241b381fc88a7101c28285e70bd216342c383d507b60c3c04988a505b6018c889862d055a230422986e70c9e251466d84d88c5b09e462986e70ca6088ca2785e48a5717ac82894628a0b101c09a83db061e024c46344d992b2203a229c0c7128e229401e911305461e2c06b91ae87b7024c45283db080d105e06b85e4880f024c13443bd936610e45ea4093804a000c07580f300de01c40498407077a0c4418392db1a6214ac22982612406105c0e082c50582096c2f285050dd254fc1b1836109b25582282cc9907ce100c3748c0088a7000c07580f300de01c40498407077a0c4418392db1a6214ac32580ef08a614148d983d5236114ae04a83910309114e24384528a0b03bc8c2836488a7114c1f3c3310a560f9a272c64902861c2423d83b288a732f433c441788a61caa203c09300e2)) (q (ReplayFast.packedGroup 6 0x9a404192770286033c8d8921304b5078e8de805f21da432436582690f9a337c04580f101f6046401641e18b360e941cf854f0b2a157c88a941f079e1f8c1348083019e49dc12d910b280a0224a4c40bb803202ec6b341899fba084470b413793ce50ec4b0949c817702ec4f880190c5e078409b80bb1432196450a85b7005e0064a8d8189273e0adc10681d283c304dc05d8a19142a16dc32c80190c5e27c424e87e50f4e0bbc0c4c39f13fd05a604180cf0d0104de00c886101761b9c314956109ce27fa05dc02f003202ec09b816905fa2d7c317816905fa0bac5b181390cb216dc0c481d39cc238e40f081e306a505a65c786590c5e06240b58e1700ca078c0b441898a9e165c2b1951b02d716dc5c941378c5e21ec43087090c8e165c8a08b6c8177006401780bb026e074c0b582fd16bd05ae5f5811714d60d5c0e2862f022204640c484bb099e2f8c0a5816b0e861e548ba8b5e831325b48d3839f08e60f6420f808b005a0efc1dd818908b6115c48841d38c5e196486b82f508ea12643f287a716be0bf41bd4137817600640e98bb2817700bc09b8c4701760bf41758b0e81770064317887b0b1e162409b81d301761a9431782912ac23f7c231846d103502ee38486a50c5e558405d8893097629a4199835b175a2cbc5a5835d0d1e2984383823d238504de00c862f0cb200bc09b90d705ea11d424c87e50f4e0dec17e82eb16c62c3c08b9195210e28fc17b8b5c86f70bbc1e7846706f90bd6317865905ea0dde17e8b4a86a70a44833839d09a217bc3d38e051cae207415384630c32397471542f5a1ae385c03281e302d20f3c2338fc31fa611dc5d241699fbe0a447dd82ef20ce1e9c2f885ef103a3e247e98619054e118c7d786ab080d04de00c862f196215c432c802f073e045c09b8475275612643f287e10f4e20a4ab5816905fa2d8c5ab8a3f16ba16dc2e08357097a207a0b4c39f00320a440b482ef9c2e3f7c9328fba82d316dc2da8619072a3ef209bc019005e04dc2db816905fa2d8a0b4c019005e04dc2db85b50032045c53781c517c204944ba839f0b1e18bc32c8291022204641ec83ad02d2062448888dd16c60bd4a5287970f361f6c3a382ef0976133c2708be685df11cc20f84430c0a022c24188150c862c7a0c4c52907ee16bc22e8cdf227611ca0b4c39f07b207148c184150132118c25d84cf0da62f9c29c814b072a05a43d38745103a1cfc30c8f0b027504de08b813705fa04e451f82eb073e18bc32c82911c7239842a3839509a21e9c702881d054e18641ab8e2a830f061c8764137822e0e7c2c4858f0c5e196414881371146385c7ef8fbb284217b42f885ef0a6a3e247e992eb08c6172a09bc39f0c5e19641488e171fbe3eeca1092650a8e17c43d38f89103a0a9c30c83571f5d00be0178201154500be0178813005e2734a988aa300322aac1778635157a0e7c08b84e72756288c55d81c5029604dc364833306b62a3454a868f031229843cd823d238d04de3fa88bb026d0bbe3fa8abd11762afc56085b7026e19841778139150e19ec730413785224bf47dd854f06a500be00c8d6715462aac01789cd0272006409b898f157a18bc08b839f06ee21ec6588a2312060f9455d837b081716dc37f890e87cb133c34441378ae200bc55e839f003204dc1bdcac103a7254c43041378032045c51189cd026e16dc1ab81d315661704a4e8a9483a7074c00c4377852214ca017c02f15450bde221884883a70f6445d82f6805f074c555801905220e7c01792fd1c1100be00c83d9131e22ec14892fd099a0bdc1bb8efd0f9a416402f90ed005e03c405588c486ef53547dd42f792a20cec1dd83f50577046465041df8c6e43d2073cc491d49016e7e682111c1d006600c89cd03be276200cc01900ba06d402d80e71c223f5410882008217119c2b540e780b6042c00c81b501ce32ea085c2bb00b7006402e810b00b6000c7eb824104863ea49c68e9c8217006402e805b0006042c0ef899300ce385c27d8243271a371a085c05b0032000c65d81b5114a29ec55f8aab073e042c38584e711b246c49c686c68217257c001858d0ae222941cf83d905ee0dd432a810b212650045eb828d0d3e1bc217bcac10dfa000c4c78a87243620f43ce84d51529039e0738e148203083472c405b86ee27641bb8aff00320ddc0cd81010af218e40da805b1faa385429880e78ad6119c1f0405b8202006431c805b01ce4454a77405b803204041bb81b50a620dec1f281b500321f8c3fa837715da0e7c57b84e705ee032c20a80a501561dac02d8b1708150f960cd899300ce072c39d82632abe2bca1bdc7e30c722c0c28a951b1c2e15ac033844308a2264c57d88491456032c576437783be04021a9c467079e24da1a2c0e907c90bde1cf91b0827b0e4466f41018032017453d810100322afc4e68abd152a1c0c1a2837b039a1e5c09e8a8712462ae48f48391032d0b961cf8aac8203040415dc2010369040600c8a7b00ba0064a9881b50576040485d855f0ac2123423283d8820306d400c82bb1556139c1cf86c908e604045ee91b0857744c455e895f158216dc7ef41bd8446020a00cc019036a1cac33f4019803229ec17281bd16a606d42c485910b1e006416e864b284a0bdc15d835285ef006417282dd037a06d42c8887b1962319c1bb42dd85ee) (q (ReplayFast.packedGroup 6 0x44241ae41b980ea15340178003114a17a404985e70bea0cbc0cf92150b0e14d40dc82351a2e43b48de8ccd01b61b2c2d382cf09fd08d682c958b07b2006c1cd4213849e020a0dcc32f10260cbc0cf9531005e546c03a854d000617a404985e70bea48542c3801903724854044910907360f6493b841509d2283c1e681d38d96020a0dcc2132a01067e0cf802f0bce17a404980750a9a0cbc00188a5154618041de91192a36195c3b0419f846a00bc2f480750126179c2fa854d065e000c45280190b0e14d420b81b903a604140cf8822837308d403a854d005e000c45285e90126179c2fa85870a6a105c19781b8846b00bc2f385e9012601d42a6832f0006229411a86010b32230c3ef87610ac206dc21a920f091a2db42328461082a022c59b423580ea19cc04180750a9a00bc00188a50bd2024c2f385f50b0e14d400c832f23d208d412d808512d1084e1598212856b019c4d442358126000c04482510b5a0e6c37883d90e5a13fa03ac075065e00bc001801901260ad411a9215104651b48f4805f080d08d6017832f00ea0ad411a8003003210b41ec83bf0126000c4118407914a045c08c81d7118908d62c385e700060064216823507b10ad603a82b5077b0cbc1d042b5805e179c2f4809300ea0cbc00188a5003216342c383bd0a6a1b8c15a811707db163400188a50b0e14d41f688d90d360d9a1f6c5e70bd2000c452895b10450ef603a832f077a16ac8c1950a877b00bc0498075065e1bc41de865510450ef6a988ced0b5e0d768c1927680eb0ef4017800300ea2a8c0a6c14d0dae27c20a6d501253e13ea03ac14d077a00bc43385e70bd2024c00188a5003216342c385350dc617f415a8117267a02dc883808501160e7c20a83d90976139c26786d308ae47a412d86410ec24f6c22d8c53023a01d20a6c32f0c0200bc00c80030bd2179c1de8093080e0fb41d985ad085a0f642908235077e1a7427e85a710ce22940888117023200b405b808506ba10542f291e90976118c248811d08b601d65438a8d131e29cc55d8a2315820dbc0a6807488b7195ca8d4235822e283c11a91aa88af045c99e8a0f046910b61cf8117016d101e29485190a42000c00c86e7080e1db404489690031101e001808b12d10ef601786f319be179c2f48093065e006420b83bd1546101c1d983211072343a203d2151546101c66f43bd8de6179c2f48093000622942c685870a6a1b8c2fe8117077a181c62988d906cd0ef666f88a50fbe194c1de9530882f00bc66f8093065e18042d785ad23061bc493b8aab080f19541dec3a51a1d0cbe00c862f07790a3e0018407056a044408b8119051e441c60d832e880f000c08b8119267a02dc03e83fb0ed90ef6017867f0b221c3c658887b0e3e277400c862f07790f960fd83e50446554a1fbc73908310ef6017867f0b221c3c33e8aa30c8a32c443d871f0032000c45287d90b0a1fe41de83f7056a044408b8119051e0f9427d951b0de601f410943f7996221ec00c8003114a19fc3ec87f90e1e1c7c2c28111022e04641b383e50106088c20b43e5800631840fd8a0f0446337a1dec70f0cfa19fc2c8895316d9055e47c8156874b093c50d437d83b20a9c02080fb2126306401641ffa5aa093c91240bb831604441538563072202ec020808304d207fc052802d00be07d41ec89dc83ff062c47a94510142319c0ff40bb8a9e4d9423380bb0b2d0dee0418269019e096a1afd20304c50bde29e85431fb90bd62aa859a85d7020c13480e904b508ee2d485ad085908e611c823b1d4506263358241031108ce6b380188427081410941e384823e920f0c1d101e9077e081828e826f022405c40bb8b62245c4884065849e337a017c0bb1026019405d802f1c2a062409b8a15142e15e411b83911e9104de00c81df0c6a04da0efc02f00ca062470a80bb21ae077c1f0816b171d077e233839f0ad6485209bc02f00ca385405d81370d921b0c49f413780ca00bc70a81e70176006419982a706be0e4466f81df07c248545c88b3d212604da0efc46726ca15ac36983df242904de28e8b1480cb02ec032854d026e166c2ca856103c60f6209bc0650c6a0062032c0bb005e019450a8a1703c228642db81370cc208347304137805e019450a81e1143216dca8d85710032285450c85b7022e26f41ab8faf054e286450a8367026e0e4464c930683a7093c0ef406583c2078c05d802f00320194181813905d62fa45f685b703a5019600c82f7022204640f081e301761f8c2cd802f09f60bd403280670466435c9d5823307b20edc1df802d06ba53a429c90df0f461f1422085b7077a0294082930308310d760ef856b049e118c66f835381161052119d51b1f5e077c12782331e950bde05d881303c2078c05d859b0fc600bc00c82f705eb0bd41ec42f787b20efc08c811702220a9c016909320b2546c86b836704d2020c11080a519bd0bd65ef82ef0b6e546c8de805f21da1f343658cdf0116010465042ef97da125c5f041e38176166c017854f222a546c1cf90d683c302ec3f182e10fea166c00c81e10d92118c08c811103c624fc366848c83c7006415a86c9127e0efc843869110ea020a0f0c0bb03c2204c00c835b0b361f8c3fa802f07b215840f182ef2a3609a40418143019e096c90982430fe50bbe82c82a72125078e049801903c6) (ReplayFast.packedGroup 6 0xd2c5374483811a219223cc7b323550cbe07f87b486370c6c16842df85be0cba23ac70f13dd1196193818888b7000c45284ae88af288404f898c88671c3c00188a5117e1ed21f6d25d19f2484a19bc1b7066d0f96a618fba878f3344a1343c585a60b7216fc2df05fa213a16fc97f05fe260a0ceca0513f626ec23c89fc80b30f2c0ce805907e61d9a16ec2df05ba29d21b8d495033908d623687fa8143000c389912327de02da00cc01901421c4411a914904d108d605080190e22159c050801925b6487c0d481a724520f1411a8711199209a42c2808304920554049836906ce1f641b88621044617944ee83e4878b006405083c501064b6c90f9229034e02dc08286f3049e02cc3e543c58142221400c423581420064388823525b606aa175ca01130210e44fc42358142164400c81bfa5b609a20c4c5ad0d4502e6a5d8ea08143028400c808301720f740c440b98032020c05080b9031308cc13440b9817202840c483a119bd06260df950b0032020c12781bf01721c4c891800301422a7487387f28173006466485870b1a0064389907f034a448c2f3808304920554050818906ce314c37380b90b1a006438985e7010609240aa8587224606241b38c53037e0284127822307da1f7c5938d0f11e106fe4488018817306fc11a40a18312006404180b907ba09a48e5819122921b7489480e903aa024c175945111ea185405042eb8032062404180b907ba10ac13440b9803202e42cd8003078902e600c83c7000645248e586e1032202e41ec804108c644ec369842b05d6105e04487308173104c05c43c7803209a41e2c3c50e264fbc9ca427b810608ce067839683fb56441194189878e00640ea850309be00641e3912904f6000c20b950b0312289c0fe8fae882f006421583c684f700648b183c70032020c06781d5000603d48a486e1082e10cc05cc04304f602e404482ea8867006404983c7082e000c2cd91490dc21fd41ec80190106033c0ea80f528a2140c00184c7216a10cc40c84630c2a15ac1bd4417885600621e3c019078e42ac134440781060f76389917a878f00641e284db016e542c37943c58ff609a21dec5cd000633348d5437d83b6135a030c3bf00c10b3e658854d287d06e615393168217118c20f4101844a096a05dd203010501d60558954805f16441344019820200646b3810100ea00bc00c810b0426065c16780bb1d05042e01781b9033e042a18bc39f154506e627894ee821700bc00c810b042604040dc867f05660b3a0dcc10b042600bc741802f0032042c1098197020201d416780bb8c5e076443d8cb10175042e00c802f00ea042c14883bc8217006401781b9021613c4148831725fa38d218bc291062e407c790823729aa3d8406e929e86bb062c05b410b8372042c18bc4f1010d06e614881b884f7153c88a4233a3d20f141e3856905ad0406119802f00320a440808e8304260c5c041824906ba03741be4101846600bc5a9801902020c5c07480f107ba010c13d81d90106208c1d0825703ee07d41ef88c521da0cec6668c0926c909ee00c802f0466040418b83dd008603a45a98083104609248f4827b02aa542c052840f11aa203401686cb0dbe1b9c030839f0e510f761f083a086bb410472d8f391b261d8c5c1410182020a447088fd51fae065c6c982130eb23c0c38d8559253a3f2a119c07506ba153c2ca855f222a17e43f182e10fea00bc1198e8319ea449c4858b2709e253dc481423380ea0d742a7941f222a1f8c3fa802f0032010c119837b0112236c411435d80ea00bc00c829106ba3a0c10983bd84d203741ee837d848615146e994d71ce10d7603a859b0fea00bc5a98019052208cc18b80dd01d203c41ec835d059e0df41de83dd9cb63ce4292901e877b08dc77894d51bf10df682c805f221a0df21aec0f101d2084c90988230c2a218c66c806a862f01d4134410b8216407a147c5d9077908ce3fa857116a63f5c32781971786090490986f512023ea203ac01900ea359c11980750006229401780190b2216142c587d90a520c5c1478e8322121ce218bc2131d050a3e03a8019000622943ec858b0b0a1644119802f052214a40dc8e8309e2251454e4233851e08cc03a428f80ea1c3c00188a5003216142c587d90bce14a4317887b0e3e0a3a080c52d041e040203ac075042600bc4098196859f1c5c12082371ea901d62ee802f00ea0b3c041824906ba000c45285e90c022cec2a785350abe0c5c1d0864e877b036c12d435d874238447818fd50a7e21da197c97d13220c044c542cf80ea00bc00c8291074206e6a7792fd1f6d01d601780190522204c03a414d873e02da085c2411fc501d670894ef0062000c7eb8237048653247a28e9d0eba02243d490df07363eda017c075065e042ca988e15005e084c688402f805e01d4085832f242a54c470a83e100060e6c00d83df179a3062085c14d021601d470a814d033f34d4551414d80ea05340dc82cf0c6e093c688819e859f053403a81b920b20f7455183a51a2108d64118cde829b01d4017814d0216000c00c8e15085a2a8a0a6c235012600bc00188a5003201040a6863703ea23140bf81d6829b08d403a832f005e000c82c83dd1546208c0a6423580ea06e670a819f87c22a8a03ac0750a9a0cbc01780930bd2179c2fa819f037248542c395311a22))))) (q (q (q (ReplayFast.packedGroup 6 0x246c21a4215876e1b8437793cc83cf018c00c412d848254e2089c63b07c100a608983b2801300241e9938909560f0caad400981e600a4321921f16da009432180090c9600a4079921f06ee15c4031812d0cfa2aac4ff86fb0d5e2d2c1c087970e7e1da410a81e705ae053e08e813a825b00a40798643025a487c3178aec825b01bc014891900e2002407980eb0c86188c01685890c960dd40778291025a19c41aa823b0b4e18e404b82d52302095c0ad933e825b01bc1bb80ef025a4b5466f412d81e6190c90f80090052192c33e86af0df60ddc03182d7023a27fc0a78b4a801300a448c80f30c86487c1bb89c101d603bc1128291004a04b45b6807100de00243fc80fb288e2142004d21f16da1624148800906aa167c1be8c21099a335c65783830a960e542ad827121950df611d8cde825b00a448c80f30c8632a4aaa812d035e0df430e83fb274a184a1fdc6430ce2192465480291232244411d83fa86fb190caaa811d044a0a443268377004a00a4079921f00c63e2c4e24225804a0ddc0778cdf01de27041bb8025005203cc321921f01d62db4038806f16da162404989190cb2020c129837d0a661acc5be80fb0bda00b411289108d67340c74a46438126000c3f187f506ee00a407980eb01de018c01280830de6337c66c81c1023a17643578bb3169652943cb873f027627fa2ecc0f301d6458c894836701f6088430943778052542c0798029243e0ddc55545d18c5e542a1fdc0ef00e224442d3864286ef0ddc4ff43c5a3f21762083c107152227241798a78859f0f1402e402981260b3c041824902aa03cc07580fb007a00a44e080ef08320fec2e893a5011e184a2e8c03d010609240aa89c101de1064037802d012a0412167c0830492055401e802501e603ac07d82cf0052270407782b3054e107c0c784db09ce133c1b3841926060fec639833110f614164098cde87f7000c4a783fb00de00b2167c9c101e603ac07780930a0900a60758003086a4d842ae85d1059e01c403780250d661534a0f86e1229200a4698802c805300a41aa46b381d610d403880f300de1bdc00189410fc62782167c02501d610d400182cf0b351abe5a581cd13fd1aae3c180268b07418449545339d4a090c7ef42c780f6006213ac4c708a2160c28386e727e107ae2f9827503d61d4a116c2ad0a6507ee16381fa82ef009c45341138b5a08b2086c1d10326043408981768d473cc4a6b8e508d3f0d2c5a5469d967a0d2c525469b9e1a535c70d4691949e2d045c5893917311a3e59f8a4d171224e45cb468da07a090c76a4689858202440e044658dc611941d9468584863cc20bbc18f0f7e05da340ccc104b519ee5d192210799149e7fb8f0f0416388228fc5270a3e165a33cccdf041e10fa30fc61f09a119ce7a382371fb519b68128e510d0a40e227ec25718bd024604883250fae09821a8c4fd1fed0ba61a882e88caf189c483464f88f63032316c09303811846336815482f3024c0bc45698126325a29cd231162208bc34e84b081eb1b9407a43a5820a0e94591443faa7a5362202c36906c2139c34b9560877f12f455d43bd98a60cba085c10b0b3a0c42144c8d92865067611b8e88830f428c161857e823315a41e6410b822e0ab41448591061e0dd401283d90546044408c81871122075c0ce8133210e11e4085419d8b1a22940ce8a0f077a20620cec83f2306107c23188cb0a7243b498189350105061e15182890b220c3c01283d90b1a229405b8187087e0efc5eb82bb044a04120c3c0b705460a242c685870b22061c0ce87fb098e4af4082419d816e10120c3c0b7004a0f6418788a5030e193c2028cc90ff6142438984c7038606a43168c0f04ba15bc47882cb11920a540618611033a297424b8a54880b49dc2b74289804a0f82069c3750512101420182c701a5194e03388968c5b020c62982c70c5919368f7864c85d3269c1744373869a46a2145c3730515046e0ba811a8c9f1bbc5d182d9025e2f32323c011003a0eea322c97b136d190e28e95548c83073c91180e08c7720641ec44b78dd212da02dc05b041a083c72743b98772242a31cc337016508264b58956836706cc10441018e0255ea069c0d3020118de0ee8bbe8c6b076460446298d361eea104c1a50411186e68a92148c330b6c5f74611813e37247538e6700ce48ca29cc53907770eec2a1451d835e06dc28e460d9ba20844768460580264aa22ecc5bd0765172e974942685ab0cdc16a43b5876a0eca2e1ca2d051d16d61eb83e100aa44422d8d0331fa21984331903a8b57040c1434567a06e28f2296c52d11a21d9a247c48d08be25c2246c48d091e1b7c9e54565830205d428d455f802a4f5a2aac19b15d6125c4eb45438a5a10d21b9c373050d14e6016852d190110c62b2924c885314b4214843088e709e447d832a88bb11cca42845c865b32f41964533854615fa1a1c6cb12590ce64a58339121a0c4c1a1894a8a632cfc5cb834f149914b606a890889af394c1028f328307135c7c74177830605dc0e045259e3e0814719451d812e1d0228ac78b05b113fe3ee848089fb0844710433986722d0a135c65304d513ee844935489e30a8c97844d7853a3e6a268d20320b20a3a257c2ff137d0ed62d68327076a1ef212ec25d296628f224ec6610cc63b821abc49d16c60d5c51f449d869a) (ReplayFast.packedGroup 6 0x9a4009802306c206044b3418799c6396a014c09301fe0a8c1458a090cee0b9401483b509f20cbc0c382c10d7d0b961298082830f024c33b82a309f20cbc34b8093054603fc14582e5065e061c23243e78126179c21943cd839227921e5c5d312222db21bbc09306ed0ad615a8aaa83f7103c97d402981264b54127801b03f600a21e4c54f09090eee1dd823f0486403a1ddcee304823ad21cac5cd038231ea1c3c4bd11150c6e4fe8a01137626042058a0484db06bc18d40978ab2025a040c38701021c72098c131130a19120c2cf1325bd031600180190b2201ea05cc0ef00120314aab8899017214f406e818504d902e600480ef01710e360298d4f001e44421c2c70f22f50e06921839f12590dc60078072868f2c445b2857f18850cb63d4926484ef419413b85f3207d0ca6181921685fb028c0b9878b17610b9e154930085cb132c61640718b5201c20efc0930795007e00f81de85bb024c45b41b3836206ca169c00f233d0aae0498614829f1c340a7428b8dde0a2a137c057166108ae004807a81630104058820b82fe024c44f420781260fea0fec62111f907de01d842883bf00441dd41d3804e0cb20e3c09308f107062b0837082c3009c0b0414f8d2a522a098c1c5038e07244bf408f804a07040e9814f001e00240778093011e4e945b6841f0262192433f93a907921484420408f81de074c0a781c1001e2db41ca86490012003c9d281df092a18cc1e48521011d077e20f84610cfd074e0e0800f03a607f48f741d3801e002407780031722208c5c78aa30af202e20a7c00f038200fc0e981c1029e07b4249414f801e07043248b9113e2053c1818aa283a704c403c414f8006003c0e0865126f627c459e81cd0c922e449dd806307021e5c39f814f1a1907060078b3d001e07044f882fd15450706007800313e22cf40e68b7f024a018c5ac8021171d056e0e68347223621520a0c4bb0836258a08ec2910621046e27c801882135224678804f00a22ffa081c12f05a103f640b8a24816719641c6405d807a02cc03d8073012622dc02e40b381de040a02ec03d020601cc02a8947222601ec237904908e20464041805d0446042202ed049023209a4841904b045e0174168857f2606107407e405da0960aac00380b300ba1bca08cc2690106173c12d4109845e16b4134915f004e1464294842f194d040e237904b08e200f400781d1142243bc20f89af05a203f63e586f2812f082c83192b080e3094c2ed406f81fa046a032c2a70ab5013604985fc806f0064007c025012e01940a080ef01e603ac0378071001200dc0f681031f123f0c1c28f09009a3f3c6758ea31fba337c37988050a7e00d40848fc9010243943db87250ebe003c0f9826f03c904260ed80950b5e2d94498802d23f2480c20681091329040e01b8065028203bc004800304863a8474d88990bbe0b9201bc065028203bc00480371d423a6c7518e651d2a01fe2ef827c806f03bc0a08cdf0282019403780710012076c08c810305ee00dc1ce87ab0ebe090c00482f7012603cc07580dd1fba3c2410388e1052203ec1f5802d02c601fc4ae4119828203bc03280090d6600dc1218fdd1e1216045e84097828203bc07980eb00de01c404b82d319bd040e7da8fbb0bbe3ee204bc15b02820194037807103be074c0ee80eb01e6024c081802d03da03bc20c800900c604641e6811d035e14842918097038208ac13086f306660aa42ec867f24ee0ca20efc07103ba01bc07580f30282024c0ad80ef00ca47a41db81190a3a077c18c86f283bf024c07780f301d616ac15386f283830884041411983ba070450681df23d2046416b41df83be49a429185ff09220f320adc15b00ca050407780f301d601bc038800901ba0b740fb8e9a85bb03ac07982d301ba090c7e18fcf1e123f2487284230f621f1c21e42d383ba4a1c04a880083ef07747508e9718523a8c73285df0206341c01680951d3106162ef858082b705040778cde80cb03bc0a08065010505060a0881302b603cc9b8415b8282542a0a1c0830a66088413c86ef0dd250aa0a0c2db00de0024169809302b6120c16e814302820b9a0adc2d30106024c16d80f301d601bc038800902b607dc1298d670cfe187416e82cf030a14cc13041f782b60b6c004800318260dea0adc2db001212b4001839105b600240ad8d6701de13920adc07105a601bc07980eb05b6188c016808303ee000c1c880ef29fe00240ad85a3012e0f9c626862b17c9050616d8709090626ac0a082dc89cb0d8c08244838c963112173c09301e603ac03780710006050c272837b09062782169c2db03b2077400b887111620b4c17344ad9ace0b72241cc31090507ee37386df095a07ea145c6df05860a2a17fcbb516960bfc555455b81fe07744b38181239914ce0118013044224d2266c2db003112ae2a48031053608340f244858ac20f3c2cb43fb868a172a1e5c76b009e00440d9817f0a350e5607588ea86fb103c842437780764e7492380ed0e410dd618893ed061d0d5601388e71821064e34b93d282ef153c49d4151832605440bb41538362054c3404059800622942f4854f079e15842fe85350b4e12141e580592505089600188a50cde1d3445f8362842b0854112410b8006042a16ac1cd092e18fc180866684e312ecaa7423b85b60b1a112c3b707d2)) (q (ReplayFast.packedGroup 6 0x111412880fa87330e2c12084d886f701541cc43718a920a6c330925109550c761b8807883cf0a3ca2e41978b86093c268407f80fe3edc59381e71c2200fc1bd81972706079c708839f001501fe18e8fd51f96079c70883931fae01fc7818053046e3d143e6892915c21ee21bdc1e71c2203bc593431d964e079c7088fd7001208dc7a28241253e3ea2178c8c90aaa0bc414a92f905760ffc16542bd845600620bac175030218b2146c14b110506ee26381ba843f108c2cc413f96ce27b40df8b6b167226745b48b73018604fa0fdc6dd0a0d06be2589355078105de1d9831d085d05064e78310826f4c0c0a040cd822e033469d839f008605dc0788569026e000c1ea83cf0a9e006483e808306f60554a0f9387280e30c20bbc42d0199053617882cb0872232206bc0cd029a05dc45280cd07aa010c04180d702f209a42c8858700324e6c2dc8089023105de06680230735057602181fa819b0a34066854f210a010c0bb8aa3110a166404180030ac6045c0ae41778b362214551415da5d201f449a40cd9382153c842821f0aea010c233811702220af40ae8003014a05dc28f83c9003200b415680cd14962cf436481af069612cc1c78aee82bb153c84282bd022e119c2ba804304ea0ab436491ab00fa05741c78c8a857b2244442859a851b153c5ba4047808e5342130c419037d04ae5de81cf1771005618c92130112335429481df051a4f241308015025610cc49e41e983d220c436a82bc886f17c401c88cc87df15b402f844a847708ec2f49123102508ee0018591047505460e8810f004e1bb40a843b1898e1fea0dfc1bf07de10dc00189891376072c1d88a55092e288403391770e7e1e5c6808a3c886f0ec452a81bf086e125c4dd4437837e196451088ff14b60fbc1d88a550c7e19a441e879d147a0fbc01089ba87df28f44b981be8763291452c8cc90762297a0dfca5d14b206fc522889b09120fbc52f41bf94ba06fc52c43738b6e0dca1f7c3b114aa000c3fd8713131226ec25d84c7147a295c1b58701069a135434587930f2a20ac48f860907de17ac96685bb113a29721f7c003131215c42c88a21109a29721d8c21514a60ec452d80030ff6262409889bb147a12ec26384d501861c041a68a570f2a1a2c8d2882b0d6218243f48a5d0602288403382430c810ec610a8a53147a26ec2db81cd069a11644c491cb0976131c8d28a56875f375c1208dc8873b0a844574399809e10da005d247001647d402780b0865f35ac2a142e3a81e12440db8c0e859b18cca4442a981124802141c2a50efd0036141800d00310a0e31382a90621003600389af05060c6431885fb0106055400682cd007a24d213ac9c1003108a6933801883bf0944114419389d609a43858193135d06ce0aa8262834303bc00c415584920554446419984a6512a000c0010e9505960008750815f000436d405d8002200a006c6bd0d720eca005c05123e9001636e870b26d5000617184c309fa11a427a800b00ba04e400292570f421e9c3e787e50932003432c800309fa1534000816509e613d442b884310ce112428d8561056211bc07b87810b26472ca1384fb0a1d003602e92570f421f3c83784fd000a1534005813902ca010400084f709e613d445288571086219c22484470a361584158800d01ee144c2f6878103662f741f78535135e55fc42c4005800a21aa02ec00510d621b400280af0002210c1e9805c815f21b4004886a80bb21b400091f500aa210a005c4f50936495a002c00502ca13f400582b3056203bc02e9076801700140b281df04390016436853d00660e743d1871b0f4e1fdc3d087cf02ca026427e80af0db213cc0cc81a10d9e13d410891990522215c2248447001603dc28890cd17ba509c237857d02c6425426082411a090006000851d09f9000626184f709e613d40008449088e001413a400189ee13d43e887d50f5e1e9c1d783b10a16000213ac00b0a1a4a3c1d841bb84ea1b7c197416589fa11bc42d84c310d2217427e83990f4e1fdc0b288ab0376147623488568377130c42e83990f421f3c27e84f309ea112492f80f70f0206ec11e885e865f1b7419744c389fa11c4437416589e6059435684c28a3717cc07c8c5484170144027820a89fb146c27e846d10dd13f628d884b10b613f401c8d368a37212c42d88690a3621bc6b787f729f9146e434885b1096119c3e9885689fb118c42b44f985b61396a8587cb0c965592133d1230e26099a265cc5d04ae0fea0e7d4332131038e0e780e2895b0fec30044898b221222030c1f500c1125661283a30d1a197c67e420faaae080c1078f2e85fb080c1078f3a8127024c17e410981260422249c0930ac901660498058844b024c11243c581260f121a2c09306890436049810c890f024c34444858126121a048c0930121120e04984fc877b024c1de43b581260ed223cc09317fd098604982608813024c204417d812605f2232c09318b511860498c3488a3024c492420981260822225c0930c6910ce0498bb080d7024c035442f81261ed2214c0930be9108e04986f4883b024c378440f81261b8a205c0930a350fee04984f887d7024c22540fb812603ea1d9c09307650cbe8ff845128890c8606a88a68237024c08d42e593ca019c54841db855a0c4404982ad004a076c337867709f208941e2832110e6) (q (ReplayFast.packedGroup 6 0x16f40b0421d84a60ed2084c5af0bc902d697e901a80a3006c009831c806f010c05a400d806e0af40fd80030bd2179c4528429058e04241af8019001a4fbc02885af05650046008821c8567031c04184530a0901460018947082a106410e8051009e11e4900400d86da07ec00c82bd001a2c2c37982b305ad00361b682c703f600641e982bd0a9a47bc1bb84f900fe49dc3798509001a084c0d382d086ef0db416381fb09f2337a1b6c1fb0032000c4f1435f83f609d2163c00303f60b1a15ec1fb018a00de0fd82bd006e09a215ec1fb05790bc61219034857302dc10541fb85621b120d8c1b1035207ec25a41f3a9c638cc78f8f9500620ae4149858303e50b5697e81e784821cca057c5610006020c0f3811880971cfc3ed883700570bc49cc804b0e020dacab8848105aa18fc29d92990aae182c404871b0f5a1d5401587ef0b8a02ba190c18d094612848d240d981b20c82197cc2f1da90c8e80c8f1f170638ca103c0a3040d0c6e2ac90b881f706c40d280fa82531c4c2c8845b0bd60c142e4409b813604a2184c9b7095e26d2180c0a3220d0bce13482f323962af217ec31100fd0bce55e84db15590bc60e684ff1a010bae00188a50cde22fa16ec0a723550b5e01e831d09261daa0cec24303390b3e5b2945b06f50a3616e831c845708ac33f80be85171a7c52c4271972a0c0459f42578602048c443422584ae09c410985a506c209a419185e9044a120c1844271857e180c26590f484d703bc104c0a30031068e65e811a831b45d43f591688317133c8bf417f8b2211d20b9c00f04f505463fa826a821f0a8c07f828b0345028e08b80a701460c4423a82688147062c0c68117004e05cc020923702a2028c104878b060d029e08b8307021e029c134410f8316009c0208092814f045c18886751882167408780a716d9043e08b8311008205fc0b9818b004e043c183866f114e1e2c22883e705b108d61ec80cd07bd08ae822861900fd08562e7893483bf0904a5c41278a2e049a0eec5910455023604681de801b00344e54091838a0f32038c5e700e1007e0d88090803b007400f41ab951210120d1c1dd0779034ea9f80d282b70bf4402415985e6056a0a3c2db059d049e29183b881cb03bc1bb4091834a0242071c3f102b221f429683a9082902fe05f8abf11222aba064c4db083502fe1348abf08562aba040c08113fd0276205831c8103458c0df81a3051a06ac4c080811402281418d80b70b6e027c2638edc810309c4a85828d140a458c0df89e522ea1e6441080e325b626040d58a010dfe02044fc82eb046902061468a0522c606fc4f291750f361e443a3834f13da038c96d95891302108410a954f13f612ec0a380e5098e27f449c814b094a032404e80bf010103268ba879b0f2224e40a584a501920274093808081cb12ec8b181bf051a28144f2834f01c64b6cac491a501c9038e5019163037e27b41468a050356280443f89e522ea1e5c3cd87db0f22068c07189f9042a27ec16b85010a061b7437081a50352191c3b3843507c60eb48b489fd096a110c23e82f10af22722178c28d140a27948ba879b0f220f8c8b489fd140627ec31f8797106e06ac43f860f05e10b5e8b181bf051a28144f291750f361d1c1a784bb098e13844fe41a3a2c606fc1468a0513ca0d3c8ba91cb070e039626389fc81c710841e689e5051a28140d58a011102260417580c30b821bfc1b5917501ca4be42f181a301c61e6c3c985770ae616cc04e87c1084a4a2439387190eaa00ac31e805c82570b6c09542cda2c606fa146ccc913fd0a161428c9e835727fc0018713035627fc146859113d90a36001898113ca280c38283b113fa1c4c3fd912309760a340df42358b82030c94688b5140a450c0df4229846a08a4166832f091e542c478807e846b00644e082290e2608d42f5917b29c2083a114c229155608d4001820f00b601ce029803f00e508d611a8b6d059a000c13a82d707bd0b3600182cc85af2aac6b5803f065e0d7c09a82d685db12a41b642d7914a251c18e940500a2014c93b82d705da01fa1afc92d1ad60d7a197c471045219fa166cd6b00310aa601f831c847f2bbc555420b875e090c11f8e2a8077122c12091c8805b00ec154929f041600b20c2c53d030907ce78f81f3202107de2d485ad07f504aea8589150f9504262c386f881db00e401a8eb680ef192c40640118036004407680ef273a102a036c025021201dc03684710cfd042603b806d08e211b460f8109073e04ac3fd8bb4825701dc036847108da04240078c1f073e04ac1e88467007e009c039894703ee25dc0a68ff483ef01dc036847108da307c084839f02560f4400786c908ce00fc013801b00a625dc1c4814d158a3fec3538ff88257400c7ff900507b61a9c095410988e201dc0368c1f2aba014c1c48aa480ef01dc1e880ba80ef00fc0138077065e0e6c37786e10dd207dc1d3846700f2006c5ce840901de04240d741f786fa2e7484286ef007e119c49082cd01fe10c40fb439b807e07b40138c010abe150a197c0770aa20df45ce8cc4859b1ddc05282cc84a306a4ac9407788da01dc1d3803f004e2db428091cb0abe1b841974077807e0eac128840d004e27040f6807900ee014437088d10baa4f6c28092152979094601f8b9d00f100b60139107011205cc0bf8637005a) (ReplayFast.packedGroup 6 0x2c440fc4201842607e20f9c1f30402045c001894726fe0b5c37941f3840204e408b81f313d1080609c9205051a46120f9c5910af505de10a80828253106c22f841880f304e400188a500f22244a858129020d01e6448807f0ff642ac0df871300f2000c03189ef27121644231848d05960a5446480c306960a7c8a2884680f31c4c82883d30a1206a484140118022000c0bb801106da01e2008c1f3002200620f9c019007600b411841ad80064cf41a9835c8023004403c419b8076093c78741858562081a076c003114a0bb203cc083030a03b41cf8393005e000c03c845722c62aaa07ec00d033503b607e800d030a03b40cdc10b003103b607e8185031e01e403182c701da33f207ec0fd004a066a07ec07919fa06140c78079074603f405f866305e1066e1ee81851d02093c5638200831f16441c24185827200640c285cf1d02076c118418587ba03f4551417d803204e6001807a81fb01e47408213041e537416340ed800608ec16f809f0612290407e407980f23b54022800d1da23a041098e6f0bba09f40d640798c1201e414e8ead031e3a0203cc0791ba206b4076832d0eb903b60d6854b072603b409c81e480f33b4c3758079004a3a6a03cc1ad053601e42628ed080f33b34330829b035a01140ee819b054e10dc747405382fa0d9a022c083035a011475e8249030a01e40298ed511a64bf474d84f1065d014e03c8045044209240228ebd030a06b41c9805280f309240228ebd030a06b41c981f3040a3744029c03d00a601e400683d6840b018c106860d03f63a6a0f9c1ad008a0e4c76a82051ba200641ec860d278e07ca102c0451d7a09241c681859cde0614102826f14cd06160c281ac808b011400c805580aa047601e831c808b009412c81ad0a9601146e88e810f9a39bc08e83fc84b301140d6839304b207ec012860d07c2271a12cced504b209be0128dd084b306b432c8045246610dc73790c71d1d08860d683931d7a03b40228dd10d6a4a220c2d2d929be1d92022c1ad008a152c1c980ed030a3a6c18182fb04e506160228659162608c209cce81040a084c73740459d9a011476a81391d3606b40fd8ed1004a3744019860d1d02084c18d8e6e827304e46e880451daa06b41c980ed001a0e3476881851cdd01160d680451d3604e46e8829b071a299c97e4045808a00946e881f3835a10dc1028e8f09e239ba022c1ad0c124bf4148832f1d02011411841ad81fe08c20c7ced5031e17b42f88e8f063218920c7ced5031e03fc0f98ecc831f03fc1c980ed1daa0ab40228ed3031e3a3c1978b8d1d9d063e0c78ecd035a118c76541ad9daa03fc2f781f31b5a0114352832f035907ce2a38e9b03e6198414d88ce83e7084c53341418106094c15781f30d7205020f9c2af0106094c17c846118450396072801883b303643b3418d930e265c4d2818d133d027601f809c837b0094a9441ab8356195a0dcc221078906ce2db8ac083470bbc50c419f86b605020c1c0cd040d05de01d8301046103fe0c8802f08e205dc07f82750b6105de07f8659162503fe23680bf2a9e067a046c963073e0e3a037c2c71ba1011607f81b9063206040468487050d00be0c88045005d0196183949905b101160f98299138201bc58980450cde0db415684670a9e0c1c16c81b7293201940ed811880cb07ec37485e70c0e06ca022c66f0cee0db415689c1008a03fc03281bd02ee098c12c81a302ea0b04183406f83e62c4c14c81f320fa158c0ec82ad03f6153c137821309e205d4022806f08da31343608364805f0a5c0c8829903e607ec4e095110e660c8c26b86a906a200bc6a0818315ce0e7c578402f83f60d448b18b93014e11b441d802f06210d4623686c8864707cc14c81fb019a08c214cc1f3004a07cc563829906a2084c168c36d1d010a665638333052f084c01d420384262b1a0f9c27500b60e3410741f1a2ce40e20dec5e70bd205da0c8d01b06f60ddc7af8191052206f47f080151f2a0a4c1b68fb4837b0a4414c82071f69064610181f1203238cc6c9875720c207cc14b82d103220c8c27383771ebe06f41b3432386ee105c7af42d186ee3d7c10181f1203238cc6c9875720c207cc2d7829701121054398429786fa406a0f9c1f106ee3d7c99b879f03e5080e1bb8f5f005b03bc01641f384920c8a0f8c3771ebe07c480d824304823adc7f081a1253d07c60f9901b06ee3d7c0fb82030cb2003480e854903fe3c7c0128e330a4a00c402494c90eae1d6c830881d010609246de81f0840700341bb8f5f00520a5a0f9c1f305a2080c0128fb484070ddc7af820304263c7a168c0bf001a407416881f320360dc41bec2411fc10dc61bb8f5f0012251c2de81da83e7406c006901d06ee3d7c1b885210aba15842b1852503e60e1c7da4371a0360ddc7af83710bce0e1c00c437186ee3d7c2ca851903fe14941bb8f5f0b2a146480d837d04a60dc41bb8f5f070f09040ed8fe086e3165428c837d049238cc1bb8f5f03fe3c7c024800d203a3ed425590170eae41840f8851106e10df680d83771ebe4cdc1bdc2431d6d07ce78f8e3309561d5c830901b06ee3d7c80881f325b209249fd933704610dde11b901a86db0ab4103435f8522081a168cfb50cc2405a163c025057b090c72842b38e1e0bac82842518a02094428141a3854e35020b0c0270346)))) (q (q (ReplayFast.packedGroup 6 0xd66648b9680572dbc015803d172e14c401a403d979e2e3a01ac035171e06ec5c08885007900ae01a8b8f03762e048a19229172e00ac199803d972a1bf44f981cb12662cfc1d0951d11e61e5c3ce8067009500ae8a18b97172a1bf44f98ad716f6030c8e78099167e0e840158640806b268c59f8035172e44a45c7403787e212dc19e4035934627cc00a803508022e3a00fca4d097a052c3808035069e007c48989a2806b2e3c526803512721a9434781cd0e0214c41bf87930f121e5c3ed873f0376131c5c0954f172a1e3423f84970886095c918877d062a2caa01ac1cd0e021a94298837f0f361e445268099171e00d45c4916907c603245b74035971e02640e687010d4a14c41bf8b6f006a2dec01b89a301be00f44428b94807b1a9429888f303762e0201bc4c9093e1e4c3b9879b0f821e5c3ed80dd00120e5c11989b1088202f40d88acf172a1f0c22185c7236a09343d6906f08fe31e48458426806b00d4352868f15ae2e3a01ac421039a1c04352853106fe1e6c3c88a4d171e10ec56b87c3171241bc8b492b7064100ae03381cd02021e5c41b87db0e7e1e74352893322de1a3c0dd8b81110a2e54138802a805f003c00dc047020a0154038803d003600bc004949922d604340138173061e020c337867706aa07dc08d821d12221a6465e8035026e00dc277823e80ab00f4004801b074a05cc1698aaa808f00f4082801b001245ac01380d1024e0c3c041861f0d96291c111910912224f8a01ec009003600f41d2800901ea0754551403d80120b6c017949922d60434001800d077603d402a81c316da2cf4525834b06f22a8c3cd91d10e8e241c5c986a70b6e2bbc27084cf171100ee1cf8840806f2c448c1403586aa074c19f401b805e0024a4c916b021a0adc0fe801b001203d40ea80150006037451b8399041653cc179812d1e2e4f54023401b801203d40ea9499005e0c145f9916b03fa000c2cd87f5020a0664588822f0676006c01a83d9054619ea01ac7f5004e153c29a8cab0c3615ba018c7cd020900be1098104802b00ec0078037006a020c01e8015052200bc2a2803103ca1d5c830824106da09240cd8b83000d012625f913c807b00f40418009005e00dc5638211049e22b201ec083001200dc00a8ac7049e00f2022c00907bd00ee01d8034805f00bc01a82910077081c007402f806a003c05180370012037433690390a7e00bc01d936508ce1b4a01dc037001207c405a40358012000c022800f057a3a041098685009200dc1d1853f0422090c01a80dd005e011cacc8291056e1cbc1858811016500de01d8231006e0e4c07f4055801209ea01dc037001e07ec0c14037801e00dc11882ad0012003c07a81d101060c441b0866f0cee06e47404037801e064401b820706da0a4401d821300120b54a884037801e0d7c97e40338082024c3c58568801f0064004c02500aa0024019867f01d6003ca9a8037006618ac30e890b011d00de96d8033806603bc02b841f09b600da02bc00f153a003c004800316de02045b8832910a644a401bc00f074203bc019800f00062a8c09e80b8806700cc00783a0806703bc01b8083225203cc01f831d081603ac00793430012000c019805702b6214c8ac84e30dc2106c084815280af28ec0368367063e524c12d403783da00dc901808e806f00fc18e8051011e0b3c66f4033801e2a8c2158a9c802b005401b800f004a03bc079803f00120144aa49343063a0274118803313ba01dc081826d017e0b9c24a40379ca200541c980ff0482388200ac015006e006400a8191010e0c1a01bc00f01de00944ee8033800633f402240158322021c01b80330106033c01e8057002a078498b405780060e440a38e0f040e01ba01bc2d7006700cc0778230806738840198191001a394c14e92fc806700dc02b803304823942019c05703220adc06e803300b63cbc02480690e4e41848fd850b17f5016e01982b701ba011c1208f3080af064415b80dd1c42001c01980370a4e3c3c023d33b256100de00183910075007e01b801f05a200ea01ec52f1ca1007e00182f3007a03bc101803d0112000c077803705e6007c337867707220f140f39510807b00dc00182f3046200940418213158e094c0ed403780060bcc0d08e810426083c00494e8805f0374351401f803e000c1798833006e020c127803d005e0e4c05c94e8807b020c127802f0726000c01282f5158d007e0018833003e01141188b1319f9007e00182f3106603bc0418519003e00dc0ff951103ce03bc58994e8806f00ec5898348803f00bc1c9805b158e154c1278c230075001e1cc800b007a402c0038fe5040a007a003d00b000e08140fc83990b7e02242f580370e260c5a01ec269000f015c0588eb1007a01b471480dd201603c407481f9000e011c15540b181320e6202bc03d00da03e200fc01f25f900f67f280dd04023c5401e959d1c5100f6077838a801700f4077828d0015007e0fc800783be02241488041040e3eb4149829b1f22403431b801f000e04bc21991070162064c893805700ee30da102d4f30403080480540f98cd6402ca79847108ce11b4800900d1ffa15ac1a086c90d4e03e41038eb1040a1f3411e8f58840b3fac23b8bab073e2e1207cd00d20161a9c7fe85ef0a8a0a4415186171f22209c07c877b0f9e09dc50983131fde) (q (ReplayFast.packedGroup 6 0x5e0078015040e008400b8015006200dc02a801b0106003c004858f197a046c2df862902a9015601880458042007c022801b05a60a2a01bc0370062020c010801b00aa011400a800f0cee19bc034800f060a0a4400b801501d2196400480dd030a08d482c94f30d6e17948e880cd0a822444669869a80ab007c51b40378062007c0048029146e00c40048157001e00c400a80090052007c00d828b014a02ac182808301e200dc0b0919e806f003c00482a5050209fc192832710ea01ac11a4031855a003a010c01f1556008400a802f801e06141b689068043007c5608021003e1a94017805b0976000c179800f05b6289c3558037154616dc1cf8a95156617044128571006100de07183a7031500be00182f3001e0b6c00f8015013200bc10b943b0d4a289c3528a9503661dc4405402f8d4a005404c801f001e0b6ca1d8a9514460d3c405879b0e8e33a40b68a8d028a052c55d86a1193a4b9a010c01f15550056010800f001200540178a27003e50ec00182f30ae245ac16d81b3152a288c56088250da217043328ab3077e00dc555402f8036005c02a802f010600542a7805d00420da4082800f0cde19dc004824f03ee094c0368064805f003c00a801700aa153c02e866f0cee0084017806f010606e41b3406f802a002400b80550a9e0174007802f003600848b5806e80bb003c004949900060c441878151054200ba02ac01b00120f6400b8015004245ac007805d00aa01bc0824055802a163c007866f0012020c2b080210f9a094c0fb811b197a23a4613836700a901be1b38cbd193901760078071062101560178064802b00c42388014808b0024015403180120f8400d4015802a01c40074015801e0c4402e8015003600c4022401580420ba432c805d0012003c00a8029000e01542ef819500dd0156004800300a901be8078f170a76025a02ec02106d100ae0148211000d00860158627004200ac00d80270c9d00ae010802f005500860078021055a0d82024c43f0cba011a010c00922d6007c00786970042020c07a8375100e30340cf86ef04a6175c2e982850a6a46cc2a791b10795008634b800922d6003c14190fb02820cc200fd1290041006e001801b003d00868e5800f00424b6c589402189b6000c01092db005600bc04c84c7037e2d345dd8939175d008602e84bb001e0b6c96d8021009200ac956834f005e1e6c04c948680bb012401086ff25b600ac017809909b6131c0488b55169100860108049885606fa010c02108562d42010d2db004200ae188800e80430d2c007802f0132072425d82db02de51fa00dc01b0042136c8e5801a80430084227801a80432ce4383836b0056006c0ea800f05b601245b9806f01022dac5b381cd00421a2c2e087930f2a542402e882b069a0dcc39e84bb0cb6552c5b8406f8056000c42940498056000c0378853009101be0158b728093006c96d86870036003c0de878f164a02640688b390056075416d804900de02a41f785c3010501bea558a4914764692024c163069e24e40bd869115421b444a6402ba252006e5b6801b005601ec0078b6d09ce01ba015c00902d1006e0248b790b82003c16d8b3d13e20734a52879910421e543b7879b0f221c1c0b585e10ae2003c59e8b93069a27c40e6892f16da00240158a4b06422e1c00d8099048e085c29b821b0051006e5b684cf125e00ac41f841b07f2006c1b4810508ce14e200dc00f0012006c29b8aa304265432024c00f05b60024024916b16ee50ec59e8a4b294a1e6c3c8869d00ee2e4c0b58321170e00dc5b64077809201dc5b6800916ee01ee00781ab062100de267803680ef003c0248071855a006a037c2ad2859012604c800f05b600245b689f1167a35c405281cd00421c1c525869d0f361e4c3a3878900922e1c0a581668093108400a80dd087a1f243fb800f00122db46b88a4b167a27c40e680d1093e0fc48ae81ef159a01bc25d9153165246b4024406f82e252bc571824b25cd01b6207891080d3484c2d483ec80b74fa455d4057a146057c69284328097131c6134039801201ea014c05700b6386c01c8e2b099a381c0fd8e2d0052389c9b186a70f4e08dc40e806d1bdd00a6105805700b6386c71584cd1c0e00e403484111c3e168447c804b21be37743d087a90ef6152c1c1820700520a44700846325fa07ac711406980ae016c70d80391c56133470381fb1c5a23e403485b721be1e9c40e806d960a00a4700406980b6386c7108e2b099a381c02b806d007201a486f87a30f8a01bc06e844080df0ae413184df068501b602b805b099a381c0fd800302160ae426f8b6c80d307ec7168e2b00d216bc0ab4069a16a129c24f8e230bde437c3d084d30f9e113492f80f71c020a8ca13405b9c56016c1218dc880b7015c71588f90112016c26682dd1c0d016e02b8e2b001a016c02b800d019a02b41a2405b80ae0334716846d099a389c3648e070d4e029c5db91cb078d015e02b8dc9048638aa02bc15700320c047108003000e38ac2ef804b00ab53cc179404b842623e2023c19d129100f650f80bf151e089c5454035806a000c9c94035806a073c01e8003114a00d484c88df0d92011c06b8310808f00d40d686c8807b00f401a80e50d9100f600188a50512426401ac00d01d900ae00480ca803f2e3c01a8b3f22c600ac5c4801f13e5) (ReplayFast.packedGroup 6 0x2a7470a87ff2a1a0914a79802306b201ba00bc00b000e000c00b8d11080e2aaa00bc00b0006041404183851846000c041838507ba00745da400b8006002c0fd8017020a179c00d802b16da009c2019435095900ae0158003002e002c082859109d900ae00d8003002e002c08280830bd207ec069802716da16342c38037016a1074741865524ed009e9ac814f0a6d006e0018017001604142f38083051e1344162808301b605d40554017801641e458892bd015a08b4188400b8032001e0018139000a41e400381dd1382003474180470016337c03c86611769002e0858138800f04e40029079004a000c03c86791555000e0058007000600640fd810b000e000c2c8801903f6033418840038006028400c800720fa028c00b806c8007000c00d8007003200d42f3836305d60c4200dc019055a000e00c8007003619bc00183070082028c8e680b0800700640208003022205da00dc01906220c3c00d81430082000c030807a80370064188801b006a0a8c1878ba3242a028c19c95271545006e00c8007006a1c4c3fd907f224606940d381a900361804187831103fa009c5d182d90dce118c61984b9181e224405240278586012c20e401b8032001c389912300b6224401a833900d600a2003c475003200b41098027057e006ca1983e1006a0264018832b000e0f743fd809109760ce4015803c800f50cc00c802d0426009c15f801b07c200c4195803513ee00a410d80068063084c1629433026a00d404c8333010602dc0bc853713de0f7464e838f0df6051459e91c3149500b600c801b07c20c440168083073a0f7490a8683154500b600c8311004e006ca19813507c200d44fa89ef13ee1c4ca798aa2804f0c3c00c402199ca339a00dc2090086009c00c808700aa02144f780890e1e1c4c02b40138e9e008400c4009801200647dd82431d2a00b41f24009803200240228059003e004c00d8413007e270403c943303e600d40138673011a119c04b401b8452007a009c659002607b403f803f007201cc154805100ca013c018801b2406042401d80688063270401840138cb201fc4e0801300ea00c603c8135006101d61548b9d01160aa45ce81ed00fe11ac20d89710139004e4e082430025016602c8018806307b401f80510062186a034d07928c624d400d40599382007c03c8229026a4b8c4b7404581fe078a004c0191f9e27040f6803900e6056c115846b073e2aac114825100d100060408001168e00245488b4b008a01645a78cf721562d3202cd229169501165a580b9037e00240228b4501862a440338847001200045a3812515221cdc39f8722808b2ce40029503169600240008b4715222ce40028b4d19ee2d3c91481bf2a9e0494033891d07c602e402284c716a22d248b487ed0e7e01d2022c4dd008900060008b4b210e110c02c81bf001206ec6648b490ace2d440a584a30fe21d24ac14059a2c62d2a000cb4b0376031c00087350e86458c5a88b49017e0022000cb4b059a020454887cb00122c340918b4b037601640e58b4900022b2404f80c880030dbc0609163037e052c0b280010ef21e140f440c98012038406181971689031e6648b4a817f06fc2b3814b2b0502e608385d10255011602282c88163181403e40ad8b9a0aca053c005072901ee310847280eb071409d405985ca0022024c5e700b1008e3878310803b0124741401381ce127463f4005814e17a4002839f00ed001600280a70e2605242e6801d00e227a41f4927705f90016053871300f6005c002870b0dba05242e680130046035403a8c0f076e4aac1ff825d12c6222493b8ffe80f702b40a4807b01aa303c04a811713d205241888005047101ee2e6801d00f502b62e6801d199a01ec89f40058b9a0074056831d000a0062056c0a70b9a0074009870b00e204541b44005814e05242e6801d055a0c2c156870b06d206041b185cd00f602c40568095090a0012053c5cd0292007405c80a681570ab40ed808301560a3a053c5cd0bd616342c38149003a047400c810f017e17e463d8347014e041205fc5cd0bd6007408e80fc817b003408540b99626047400c40b7836e095463540b5831e2db2010c0a30041000e00183008167000c0c640b18c220362056c61103b102ae001822480e7000c03940a98c220c32053c00302b90296001813e813b000c0a64097800606ba049c003056902460018266811f000c098408b80060e02044c0030231021e001945e80fb184428a407b8c22229a03bc0030b6901d6308854280e3184415d406f8006439a036c003038d01ae001958680d3000c4e840658006031a030c6110b710176308833680b7184422a40578006119202ac00318350116308847a806f184447440338c22235a018c611280900be30883ea804f000c03e4021800602da00fc00304d1006e0018264802f000c0eb401580062672007c003135100264cc80038006074400480f504d6000e00b8003001e00c42cd830f002a006c0138033062207ec0048219086603ec03a808303ea03a403080a501561fd417080cd0ae2007ca1d8021054600bc8d787150b7e484c02b845d09760d5c00782db0012000ca938b5b03461a4c5ef4033802a003c00b8311061e006c078803103f6514404180cd0006166c0138009008200cc2b4808b02661b2c0894031808a006e00b8b13001d))) (q (ReplayFast.packedGroup 4 0x16c33785850b9a004c5888d290111004e17181c0801f173400783350869003e2e6870f00024144001841907e600cc026800b00b62c4435d80ae80171c3c0009051001a162c49380a907e6029a004c71327de0006000800f002d0006000808307ba005400480250026084c001820b001600640bf8b6c80330e7493b40178126020200ac001001211d4188400f8e26003a005c00b0e1e003e00089ee80170024003c003162615ba000c00b0012000400787fa8003002c2f4800905b6001c00b912320fe023c188830f000206a4040806b0546303c672801516e22da46808125112d005e09c800b0bd2179c00485850b1619bc175802f2452140483f825d00d6069c0d480530051003e23680bc801700242b8800b04be16441e78bb501022d2c18785f723de2e92005c00903f6042c5b6400982fa001400380030452000400c806300f207cc130943b0016020400b800905ee006c4508bb50e0a34045cf800f0186225c3208121023e026a00dc01900f2003c00b80810016006403c81f32876000c003822904c22aac0318001174a04940ac865315da340422d8bb4801705f4002801900f2002c0008591176a1c140f980630452003c001800704c22e7c0618b06802f13940be400b83ba0bfa003c003000e002c00b809520f22c44494852b000a) (q (ReplayFast.packedGroup 3 0x51b40018e82802b00041d483a70016005403e8061105a04d200ac00107520e9c007800b0012001ca36802502862a8c3418b3b0bd220b410f81b7002a025404440158002000c20d805d09ce133c0c440078012002c0108015174648540034015801e0004482805f07ea01c2009c0250026000c0c34013801e002c0048001000651b490a90870252004c64483f5078601c2009c00f004a000415282a104f2241c01481170671002e23a85e70016000c0628013020a16142c583fb006e0004001930307ed004e06282ad001f00240da400b8e1e414400780bb00261aec00540138002000c0248128801702ec005870f20a2) (ReplayFast.packedGroup 2 0xf8007001201dc003859100020014001800d073e2244085883f2306204c9818cde8013001c1cf8000800f05f4005830f001e0a8c0098011001200040018007083e10648d8883f09d20f8c55180b300ce037c4dc4007802a084c00580070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35726 : (runProg 6 (evenMask 217) (s35726,get4 s35726 0) p35726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h48 h74 h76 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R Z7724 u108 108),(R u1 Z3 1)⟩,⟨Z969,(R (R Z5026 u38 38) u76 76),Z969,Z969⟩,⟨Z1917,Z5991,Z1917,Z1917⟩,⟨(R u113 Z2955 113),Z6807,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4087 u38 38) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,(R (R Z5236 u84 84) u96 96),Z1268,Z1268⟩,⟨Z2214,Z6292,Z2214,Z2214⟩,⟨(R Z3122 u108 108),(R Z6939 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4482,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1413,(R Z5582 u48 48),Z1413,Z1413⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6514 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3268 63),(R Z7336 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4742 u38 38) u76 76),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1631 u24 24),(R Z5776 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2672 u36 36),(R Z6644 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3572,Z7487,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7766 u118 118),(R u65 Z27 65)⟩,⟨Z1063,(R (R Z5064 u38 38) u84 84),Z1063,Z1063⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R u106 Z2997 106),(R Z6832 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z269 u38 38),Z4168,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1315,(R (R Z5272 u36 36) u84 84),Z1315,Z1315⟩,⟨Z2300,Z6336,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6979,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4550 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1482,(R (R Z5653 u36 36) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z6547,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z7357 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4864 u36 36) u48 48),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1750,(R Z5794 u38 38),Z1750,Z1750⟩,⟨(R u49 Z2706 49),(R Z6680 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,Z7634,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3868,(R (R Z7846 u108 108) u118 118),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5146 u96 96),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6079,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3025 63),(R Z6854 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4246 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R (R Z5309 u48 48) u84 84),Z1370,Z1370⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R Z6432 u108 108),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨(R Z3224 u118 118),Z7006,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z590,(R Z4604 u38 38),Z590,Z590⟩,⟨(R u22 Z1509 22),(R (R Z5715 u36 36) u96 96),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2546 49),Z6579,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7425,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4923 u76 76) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R Z5824 u48 48),Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R Z6712 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,Z7657,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z139,(R Z4008 u96 96),Z139,Z139⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5166,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2168 106),Z6248,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3087,(R Z6883 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),(R Z4384 u36 36),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1397,(R Z5546 u36 36),Z1397,Z1397⟩,⟨Z2388,Z6472,Z2388,Z2388⟩,⟨(R u127 Z3250 127),Z7035,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4688,Z669,Z669⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5748 u48 48) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2623 113),(R Z6612 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R Z7448 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z4989 u76 76),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5859 u48 48),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2881 u24 24),Z6770,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3726,(R Z7690 u104 104),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R Z7728 u118 118),(R u1 Z8 1)⟩,⟨Z979,(R Z5031 u76 76),Z979,Z979⟩,⟨Z1922,(R Z6003 u104 104),Z1922,Z1922⟩,⟨Z2965,Z6819,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4106 u48 48) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,(R Z5245 u84 84),Z1283,Z1283⟩,⟨Z2231,Z6310,Z2231,Z2231⟩,⟨(R u63 Z3126 63),Z6945,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4510,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5589 u38 38),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6524,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3291 127),(R Z7341 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z713,(R Z4759 u38 38),Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5780 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,(R Z6655 u108 108),Z2681,Z2681⟩,⟨Z3589,(R Z7576 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3843,(R Z7794 u118 118),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z5104 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,Z6054,Z2015,Z2015⟩,⟨Z3004,Z6836,Z3004,Z3004⟩⟩,⟨⟨Z284,Z4186,Z284,Z284⟩,⟨Z1321,(R (R Z5279 u38 38) u84 84),Z1321,Z1321⟩,⟨Z2330,(R Z6344 u118 118),Z2330,Z2330⟩,⟨Z3195,Z6983,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),(R Z4566 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R (R Z5668 u36 36) u48 48),Z1494,Z1494⟩,⟨(R u113 Z2534 113),Z6555,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z7368 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4872 u38 38) u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1756 106),(R Z5805 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2739 113),(R Z6688 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,(R Z7638 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R Z5152 u36 36),Z1129,Z1129⟩,⟨(R Z2105 u42 42),(R Z6084 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),(R Z6861 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4322,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1377,(R (R Z5455 u38 38) u96 96),Z1377,Z1377⟩,⟨Z2376,(R Z6443 u118 118),Z2376,Z2376⟩,⟨(R Z3228 u118 118),Z7013,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4612 u38 38),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1513,(R (R Z5720 u38 38) u96 96),Z1513,Z1513⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6587,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3458,Z7431,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1814,(R Z5828 u48 48),Z1814,Z1814⟩,⟨(R u127 Z2834 127),Z6720,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3692,(R Z7665 u118 118),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4034 u48 48),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5179 u48 48),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6260,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3096,Z6922,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z382 88),(R Z4426 u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1401,(R Z5551 u38 38),Z1401,Z1401⟩,⟨(R u106 Z2392 106),Z6484,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3254 127),Z7297,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4698,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5755 u36 36) u38 38),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),(R Z6622 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,Z7453,Z3510,Z3510⟩⟩,⟨⟨Z922,(R (R Z5009 u76 76) u96 96),Z922,Z922⟩,⟨(R Z1893 u38 38),(R Z5869 u48 48),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2903 88),Z6776,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3732,Z7696,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7734 u104 104),(R u65 Z19 65)⟩,⟨(R u18 Z986 18),(R (R Z5047 u48 48) u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1959,(R Z6012 u108 108),Z1959,Z1959⟩,⟨Z2983,(R Z6824 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1288,Z1288⟩,⟨(R Z2238 u108 108),Z6316,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z6970,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R Z4524 u96 96),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5606 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2515 49),Z6531,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z7348 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z717,(R Z4782 u84 84),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5784 u36 36) u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2690,Z6663,Z2690,Z2690⟩,⟨Z3613,Z7585,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3854,(R (R Z7821 u104 104) u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1075,(R Z5127 u96 96),Z1075,Z1075⟩,⟨(R Z2025 u104 104),Z6062,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3008 106),Z6840,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4210 u84 84) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u74 Z1330 74),(R (R Z5284 u38 38) u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨Z3200,Z6989,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4576 u36 36) u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5679 u38 38),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R Z6562 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z7381 u104 104) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z748 79),(R Z4899 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u36 36),(R Z5809 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2750 u118 118),(R Z6696 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3645,Z7642,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R Z5156 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),(R Z6095 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3061 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4334 u38 38),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,(R Z5510 u96 96),Z1388,Z1388⟩,⟨(R u106 Z2380 106),Z6450,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3238 63),(R Z7019 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4620 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1517 22),(R (R Z5724 u38 38) u96 96),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2575 113),(R Z6595 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,Z7436,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4935 u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1848,(R Z5832 u48 48),Z1848,Z1848⟩,⟨(R u127 Z2846 127),(R Z6724 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R Z7672 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4054 u76 76) u84 84),Z180,Z180⟩,⟨Z1239,(R (R Z5212 u36 36) u84 84),Z1239,Z1239⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6276 u108 108),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z3108,(R Z6927 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u88 Z393 88),(R Z4436 u38 38),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1405,(R Z5558 u38 38),Z1405,Z1405⟩,⟨Z2401,Z6490,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z7302 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4714 u48 48),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5759 u36 36) u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6628,Z2647,Z2647⟩,⟨Z3531,Z7465,Z3531,Z3531⟩⟩,⟨⟨(R Z940 u17 17),(R (R (R Z5017 u36 36) u48 48) u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1899,Z5942,Z1899,Z1899⟩,⟨(R u49 Z2921 49),Z6783,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3741,(R Z7710 u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3814,(R Z7751 u104 104),(R u65 Z23 65)⟩,⟨(R u22 Z1025 22),(R (R Z5053 u48 48) u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6023 u118 118),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z2991 u42 42),Z6828,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z247,(R Z4148 u96 96),Z247,Z247⟩,⟨(R u18 Z1299 18),(R (R Z5266 u84 84) u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z6328,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3162 127),Z6974,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 (R u74 Z505 74) 106),(R (R Z4540 u48 48) u96 96),(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1478,(R Z5623 u38 38),Z1478,Z1478⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7352,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4850 u38 38) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5788 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2697 u84 84),Z6671,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3617,(R Z7603 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3861,(R (R Z7830 u104 104) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 Z1084 22),Z5137,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2040,Z6068,Z2040,Z2040⟩,⟨Z3013,(R Z6846 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4218 u38 38) u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1343,(R (R Z5299 u48 48) u84 84),Z1343,Z1343⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨Z3210,Z6998,Z3210,Z3210⟩⟩,⟨⟨Z585,(R Z4592 u38 38),Z585,Z585⟩,⟨Z1503,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6568,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R (R Z7390 u108 108) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4911 u36 36) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R Z5814 u38 38),Z1797,Z1797⟩,⟨(R Z2774 u38 38),(R Z6704 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3661,Z7649,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),(R (R Z5161 u38 38) u48 48),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2116 106),Z6100,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,(R Z6875 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),(R Z4356 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R (R Z5533 u38 38) u96 96),Z1393,Z1393⟩,⟨Z2384,Z6460,Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R (R Z7029 u108 108) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4674,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1532,(R Z5738 u96 96),Z1532,Z1532⟩,⟨(R u49 Z2598 49),(R Z6603 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7441,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4975 u48 48) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5854,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2852 127),Z6764,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3706,(R Z7681 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4078 u76 76) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1262,(R (R Z5226 u38 38) u84 84),Z1262,Z1262⟩,⟨Z2193,(R Z6286 u118 118),Z2193,Z2193⟩,⟨(R Z3118 u108 108),Z6935,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,(R Z5573 u48 48),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6496,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7330 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z705,Z4726,Z705,Z705⟩,⟨(R Z1627 u24 24),(R (R Z5764 u36 36) u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2665,(R (R Z6636 u104 104) u108 108),Z2665,Z2665⟩,⟨Z3540,(R (R Z7481 u108 108) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5021 u38 38) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1906,Z5980,Z1906,Z1906⟩,⟨(R u113 Z2946 113),(R Z6788 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3747,(R (R Z7716 u104 104) u118 118),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R (R Z7725 u108 108) u118 118),(R u1 Z4 1)⟩,⟨(R u18 Z972 18),(R (R Z5027 u38 38) u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1918,Z5992,Z1918,Z1918⟩,⟨(R u113 Z2956 113),(R Z6811 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4088 u38 38) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R (R Z5237 u36 36) u84 84),Z1273,Z1273⟩,⟨Z2215,Z6300,Z2215,Z2215⟩,⟨(R Z3123 u108 108),(R Z6941 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4498 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5583 u48 48),Z1414,Z1414⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6516 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R Z7338 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4749 u76 76),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5777 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2673 u36 36),(R (R Z6646 u104 104) u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3574,(R Z7488 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7768 u118 118),(R u65 Z28 65)⟩,⟨Z1064,(R (R Z5069 u48 48) u84 84),Z1064,Z1064⟩,⟨Z1978,Z6040,Z1978,Z1978⟩,⟨(R u106 Z3001 106),Z6833,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z275,(R Z4174 u48 48),Z275,Z275⟩,⟨(R u74 Z1317 74),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,⟨Z3175,(R Z6980 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),(R Z4552 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1483,(R (R Z5654 u38 38) u96 96),Z1483,Z1483⟩,⟨(R u113 Z2531 113),Z6548,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,Z7359,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R Z4865 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1752 106),(R Z5802 u38 38),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2707 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3633,Z7635,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R (R Z7848 u108 108) u118 118),(R u65 Z68 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5147 u96 96),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6856 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4248 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R Z5310 u84 84),Z1371,Z1371⟩,⟨(R (R Z2372 u38 38) u48 48),Z6436,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R Z3225 u118 118),(R Z7007 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z591 u10 10),(R (R Z4606 u38 38) u48 48),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1510,(R (R Z5716 u36 36) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6580,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7427 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z758,(R (R Z4924 u76 76) u84 84),Z758,Z758⟩,⟨Z1809,Z5825,Z1809,Z1809⟩,⟨(R u63 Z2815 63),Z6715,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3689,(R Z7658 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4012 u36 36),Z141,Z141⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5167,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6252,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z3091,Z6917,Z3091,Z3091⟩⟩,⟨⟨(R Z377 u24 24),(R Z4406 u48 48),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1398,(R (R Z5547 u36 36) u48 48),Z1398,Z1398⟩,⟨Z2389,(R Z6474 u108 108),Z2389,Z2389⟩,⟨(R u127 Z3251 127),(R Z7036 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5749 u48 48) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),Z6615,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,Z7450,Z3500,Z3500⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R (R (R Z5002 u36 36) u76 76) u96 96),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1871,(R Z5863 u48 48),Z1871,Z1871⟩,⟨(R Z2883 u24 24),Z6771,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3727,(R Z7692 u108 108),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R Z7730 u118 118),(R u1 Z9 1)⟩,⟨Z980,(R (R Z5032 u48 48) u76 76),Z980,Z980⟩,⟨Z1923,(R Z6004 u104 104),Z1923,Z1923⟩,⟨Z2966,Z6820,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4108 u48 48) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,(R (R Z5248 u36 36) u84 84),Z1285,Z1285⟩,⟨Z2235,Z6311,Z2235,Z2235⟩,⟨(R u63 Z3127 63),Z6960,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4518 u38 38) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5598 u36 36) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2509 49),(R Z6526 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z7342,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4773 u84 84) u96 96),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5781 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,(R Z6656 u108 108),Z2684,Z2684⟩,⟨Z3591,Z7577,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7796 u118 118),(R u65 Z32 65)⟩,⟨(R Z1071 u86 86),(R Z5111 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,Z6056,Z2016,Z2016⟩,⟨(R u106 Z3005 106),(R Z6837 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z286,(R Z4194 u84 84),Z286,Z286⟩,⟨(R u74 Z1324 74),(R (R (R Z5281 u38 38) u48 48) u84 84),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2338,Z6347,Z2338,Z2338⟩,⟨Z3196,Z6984,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),(R Z4568 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R Z5669 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2535 113),Z6556,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,Z7374,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z745 79),(R Z4874 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,(R Z5806 u38 38),Z1761,Z1761⟩,⟨(R u113 Z2743 113),Z6691,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z7639,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R (R Z5153 u36 36) u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2107 u42 42),Z6087,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),(R (R Z6864 u104 104) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4326 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R (R Z5464 u36 36) u38 38),Z1381,Z1381⟩,⟨Z2377,(R Z6444 u118 118),Z2377,Z2377⟩,⟨(R Z3229 u118 118),(R Z7016 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4614 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1514 22),(R (R (R Z5721 u38 38) u48 48) u96 96),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6588,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3460,(R Z7432 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4929 u76 76) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1815,Z5829,Z1815,Z1815⟩,⟨(R u127 Z2837 127),Z6721,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3694,(R (R Z7668 u104 104) u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4036 u48 48),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1235,(R Z5187 u48 48),Z1235,Z1235⟩,⟨(R u106 Z2179 106),Z6264,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3099,Z6923,Z3099,Z3099⟩⟩,⟨⟨(R u88 Z385 88),(R Z4428 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1402,(R Z5553 u38 38),Z1402,Z1402⟩,⟨(R u106 Z2393 106),(R Z6486 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3255 127),Z7298,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4706,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5756 u36 36) u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6623 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7454 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z926,(R (R Z5010 u76 76) u96 96),Z926,Z926⟩,⟨(R Z1894 u38 38),(R Z5870 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6777 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3735,Z7702,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R Z7739 u118 118),(R u65 Z20 65)⟩,⟨Z990,(R Z5050 u76 76),Z990,Z990⟩,⟨Z1968,Z6016,Z1968,Z1968⟩,⟨(R Z2986 u42 42),Z6825,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z4138,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1290 18),(R (R Z5260 u84 84) u96 96),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2240 u108 108),Z6318,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),Z6971,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4532 u96 96),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1447,(R (R Z5608 u36 36) u38 38),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6532,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3298 127),Z7349,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z721,(R Z4822 u48 48),Z721,Z721⟩,⟨Z1712,(R (R Z5785 u36 36) u48 48),Z1712,Z1712⟩,⟨Z2694,Z6664,Z2694,Z2694⟩,⟨Z3614,Z7587,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R (R Z7824 u104 104) u108 108),(R u1 Z39 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5128 u36 36),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z2027 u104 104),Z6063,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3009,(R Z6841 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z295,(R (R Z4212 u84 84) u96 96),Z295,Z295⟩,⟨(R u74 Z1333 74),(R (R Z5288 u48 48) u84 84),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2343,Z6408,Z2343,Z2343⟩,⟨Z3201,(R Z6990 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R Z4579 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5683 u48 48),Z1500,Z1500⟩,⟨(R u113 Z2539 113),(R Z6563 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3380,(R Z7382 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z749 79),(R Z4900 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R (R Z5811 u38 38) u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,Z6699,Z2755,Z2755⟩,⟨Z3647,Z7643,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R Z5157 u38 38),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2112 106),(R Z6096 u118 118),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3062 127),(R Z6868 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4336 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,(R Z5517 u48 48),Z1389,Z1389⟩,⟨(R u106 Z2381 106),Z6452,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3239 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4626,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1518 22),(R Z5726 u96 96),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6596 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3465,(R Z7437 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z788 79),(R Z4966 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1854,(R Z5833 u48 48),Z1854,Z1854⟩,⟨(R u127 Z2847 127),(R Z6726 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,(R Z7676 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4056 u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1242,(R (R Z5218 u48 48) u84 84),Z1242,Z1242⟩,⟨(R (R u106 Z2183 106) u108 108),Z6280,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3110,Z6929,Z3110,Z3110⟩⟩,⟨⟨(R u88 Z396 88),Z4450,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1406,(R Z5562 u48 48),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6492,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7304,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4716 u48 48),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5760 u36 36) u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R Z6631 u104 104),Z2652,Z2652⟩,⟨Z3536,(R Z7466 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z5018 u36 36) u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1900,Z5955,Z1900,Z1900⟩,⟨(R u49 Z2932 49),Z6784,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3742,(R (R Z7713 u104 104) u108 108),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R (R Z7752 u104 104) u118 118),(R u65 Z24 65)⟩,⟨(R u22 Z1026 22),(R Z5054 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6024 u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2992,Z6829,Z2992,Z2992⟩⟩,⟨⟨Z249,(R Z4154 u38 38),Z249,Z249⟩,⟨(R u18 Z1303 18),(R (R Z5267 u84 84) u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R Z6330 u108 108),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3163 127),(R Z6975 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),(R Z4542 u96 96),(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1479,(R Z5628 u48 48),Z1479,Z1479⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,Z7353,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),(R Z4857 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5790 u38 38),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2698 u84 84),Z6672,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3618,(R Z7617 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R Z7831 u104 104),(R u65 Z62 65)⟩,⟨(R u22 Z1085 22),(R (R Z5138 u36 36) u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6072,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3018,(R Z6849 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4238 u48 48) u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1364,(R (R Z5303 u48 48) u84 84),Z1364,Z1364⟩,⟨Z2348,Z6420,Z2348,Z2348⟩,⟨Z3213,(R Z6999 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R Z586 u10 10),(R Z4598 u38 38),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1504,(R (R Z5712 u36 36) u96 96),Z1504,Z1504⟩,⟨(R u49 Z2543 49),Z6572,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R Z7395 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4912 u38 38) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,(R Z5815 u38 38),Z1798,Z1798⟩,⟨Z2806,Z6707,Z2806,Z2806⟩,⟨Z3663,(R Z7650 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R Z5162 u38 38),Z1181,Z1181⟩,⟨Z2122,Z6234,Z2122,Z2122⟩,⟨Z3073,(R (R Z6876 u108 108) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z346 79),Z4358,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R (R Z5538 u48 48) u96 96),Z1394,Z1394⟩,⟨(R u106 Z2385 106),Z6464,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3247 63),(R Z7030 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4676,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1533,(R (R Z5739 u48 48) u96 96),Z1533,Z1533⟩,⟨(R u49 Z2610 49),(R Z6604 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R Z7442 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4980 u76 76) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1867 u104 104),Z5855,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2855,Z6767,Z2855,Z2855⟩,⟨Z3719,(R Z7683 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4080 u76 76) u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1264,(R (R Z5231 u48 48) u84 84),Z1264,Z1264⟩,⟨Z2204,(R Z6287 u118 118),Z2204,Z2204⟩,⟨Z3119,Z6936,Z3119,Z3119⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4470 u96 96),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1410,(R Z5577 u48 48),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6500,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z7332,Z3264,Z3264⟩⟩,⟨⟨Z706,(R Z4733 u76 76),Z706,Z706⟩,⟨(R Z1628 u24 24),(R Z5765 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2668 u36 36),(R Z6639 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3553,Z7483,Z3553,Z3553⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5023 u38 38) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1907,Z5982,Z1907,Z1907⟩,⟨(R u113 Z2947 113),Z6790,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3756,(R Z7717 u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R Z7726 u108 108),(R u1 Z5 1)⟩,⟨(R u18 Z973 18),(R (R Z5028 u38 38) u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1919,Z5996,Z1919,Z1919⟩,⟨(R u113 Z2958 113),(R Z6816 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4098 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,(R (R Z5238 u38 38) u84 84),Z1274,Z1274⟩,⟨Z2229,Z6302,Z2229,Z2229⟩,⟨Z3124,Z6943,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4500 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,Z5584,Z1424,Z1424⟩,⟨(R Z2503 u108 108),Z6519,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3271 63),Z7339,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z711,(R Z4757 u96 96),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5778 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R (R Z6647 u104 104) u118 118),Z2678,Z2678⟩,⟨Z3575,Z7567,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,(R (R Z7780 u104 104) u118 118),(R u65 Z29 65)⟩,⟨Z1065,(R Z5071 u84 84),Z1065,Z1065⟩,⟨Z2002,Z6044,Z2002,Z2002⟩,⟨Z3002,(R Z6834 u108 108),Z3002,Z3002⟩⟩,⟨⟨Z277,(R Z4176 u48 48),Z277,Z277⟩,⟨Z1318,(R (R Z5275 u36 36) u84 84),Z1318,Z1318⟩,⟨Z2319,(R Z6342 u118 118),Z2319,Z2319⟩,⟨Z3177,Z6981,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4556 u36 36) u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5659 u48 48) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z6551 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z7360 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),(R Z4867 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1753 106),(R (R Z5803 u38 38) u48 48),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2719 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R Z7636 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3874,(R Z7852 u118 118),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u22 Z1096 22),(R (R Z5148 u36 36) u38 38),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2096,(R Z6082 u108 108),Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R Z6858 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4250 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1375,(R Z5312 u84 84),Z1375,Z1375⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z6440,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨Z3226,Z7008,Z3226,Z3226⟩⟩,⟨⟨Z618,(R (R Z4608 u38 38) u48 48),Z618,Z618⟩,⟨(R u22 Z1511 22),(R (R Z5717 u38 38) u96 96),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6583 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3454,(R Z7429 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1812,Z5826,Z1812,Z1812⟩,⟨(R u63 Z2820 63),Z6716,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3690,(R Z7662 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z155,(R Z4014 u38 38),Z155,Z155⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5168 u48 48),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2170 106),Z6255,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3093,Z6920,Z3093,Z3093⟩⟩,⟨⟨(R Z378 u24 24),(R Z4407 u48 48),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1399,(R Z5549 u36 36),Z1399,Z1399⟩,⟨Z2390,(R Z6476 u108 108),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z7295,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,(R Z4694 u48 48),Z691,Z691⟩,⟨(R Z1549 u96 96),(R Z5750 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2632 113),Z6616,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R Z7451 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z5003 u38 38) u76 76) u96 96),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1885,(R Z5864 u48 48),Z1885,Z1885⟩,⟨(R Z2884 u24 24),(R Z6772 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3729,Z7694,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,Z7731,(R u1 Z12 1)⟩,⟨(R u18 Z984 18),(R Z5042 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1955,Z6008,Z1955,Z1955⟩,⟨Z2972,Z6821,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z232 65),(R Z4116 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R (R Z5254 u48 48) u84 84),Z1286,Z1286⟩,⟨(R Z2236 u108 108),Z6312,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),Z6962,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4520 u38 38) u96 96),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5599 u38 38) u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2511 49),(R Z6527 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z7343,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4775 u38 38) u84 84),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5782 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2685,Z6659,Z2685,Z2685⟩,⟨Z3594,Z7578,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R (R Z7810 u108 108) u118 118),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),Z5113,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,Z6059,Z2019,Z2019⟩,⟨Z3006,Z6838,Z3006,Z3006⟩⟩,⟨⟨Z288,(R Z4202 u84 84),Z288,Z288⟩,⟨(R u74 Z1326 74),(R (R Z5282 u38 38) u84 84),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2339,Z6348,Z2339,Z2339⟩,⟨Z3197,(R Z6985 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),(R Z4570 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R Z5671 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2536 113),Z6559,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z7375 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R Z4879 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5807 u38 38) u48 48),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6692,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,Z7640,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z5154 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2108 u42 42),Z6088,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6865 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4328 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R (R Z5469 u36 36) u48 48),Z1382,Z1382⟩,⟨Z2378,Z6447,Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R (R Z7017 u104 104) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4616 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1515 22),(R (R Z5722 u38 38) u96 96),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2569 113),Z6591,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,Z7434,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4933 u48 48) u76 76) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,Z5830,Z1817,Z1817⟩,⟨(R u127 Z2840 127),Z6722,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3696,(R Z7670 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4046,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1236,(R Z5188 u48 48),Z1236,Z1236⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6268 u104 104),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3101,Z6924,Z3101,Z3101⟩⟩,⟨⟨Z390,(R Z4432 u36 36),Z390,Z390⟩,⟨Z1403,(R (R Z5555 u38 38) u48 48),Z1403,Z1403⟩,⟨Z2394,(R Z6487 u118 118),Z2394,Z2394⟩,⟨(R u127 Z3256 127),Z7299,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4710 u48 48),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5757 u36 36) u38 38) u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6624 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3527,Z7458,Z3527,Z3527⟩⟩,⟨⟨Z934,(R (R (R Z5012 u36 36) u38 38) u76 76),Z934,Z934⟩,⟨(R Z1896 u38 38),(R Z5871 u48 48),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z6781,Z2912,Z2912⟩,⟨Z3737,(R Z7703 u118 118),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R Z7746 u118 118),(R u65 Z21 65)⟩,⟨(R Z995 u24 24),(R (R Z5051 u48 48) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6020,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2989 u42 42),Z6826,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1293 18),(R (R (R Z5264 u48 48) u84 84) u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2241,(R Z6322 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z6972,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R Z4536 u96 96),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1470,(R (R Z5613 u36 36) u48 48),Z1470,Z1470⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6535,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R Z3316 u96 96),Z7350,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z726 15),Z4824,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5786 u36 36),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2695 u84 84),(R Z6667 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3615,(R Z7590 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3859,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5129 u38 38),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z2028 u104 104),Z6064,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3010 106),(R Z6843 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4214 u36 36) u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1336 u82 82),(R Z5290 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2344,Z6411,Z2344,Z2344⟩,⟨Z3202,Z6991,Z3202,Z3202⟩⟩,⟨⟨(R Z562 u76 76),(R Z4584 u36 36),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1501,Z5693,Z1501,Z1501⟩,⟨(R u113 Z2540 113),(R Z6564 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z7386 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4904 u76 76) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R (R Z5812 u38 38) u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u22 Z2766 22),Z6700,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3649,(R Z7645 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R Z5159 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2113 106),Z6098,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),(R Z6869 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4350,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,(R Z5528 u48 48),Z1390,Z1390⟩,⟨Z2382,Z6456,Z2382,Z2382⟩,⟨(R u63 Z3241 63),(R Z7021 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4634 u48 48),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z5727 u96 96),Z1519,Z1519⟩,⟨Z2594,Z6599,Z2594,Z2594⟩,⟨Z3467,(R Z7439 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4968 u76 76) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1860,(R Z5834 u48 48),Z1860,Z1860⟩,⟨(R u127 Z2849 127),Z6728,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,(R Z7679 u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4066 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1259 u17 17),(R Z5222 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2189,Z6283,Z2189,Z2189⟩,⟨Z3112,(R Z6930 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R Z401 u104 104),(R Z4454 u48 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1407,Z5564,Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6494,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7305 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4718 u48 48),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5762 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2654,(R Z6632 u104 104),Z2654,Z2654⟩,⟨Z3538,(R Z7471 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z960,(R (R Z5019 u36 36) u76 76),Z960,Z960⟩,⟨Z1901,Z5968,Z1901,Z1901⟩,⟨(R u113 Z2940 113),Z6785,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3745,(R Z7714 u104 104),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7753 u104 104),(R u65 Z25 65)⟩,⟨(R u22 Z1027 22),(R (R Z5062 u84 84) u96 96),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1975 u118 118),Z6027,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u106 Z2994 106),Z6830,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z258,(R Z4156 u38 38),Z258,Z258⟩,⟨(R u18 Z1306 18),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z6332 u108 108),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨(R u127 Z3164 127),(R Z6977 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R Z4544 u96 96),Z512,Z512⟩,⟨Z1480,(R Z5648 u48 48),Z1480,Z1480⟩,⟨(R u113 Z2528 113),(R Z6543 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,Z7354,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4859 u36 36) u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5791 u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2699 u84 84),(R Z6675 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3619,(R (R Z7625 u108 108) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3864,(R (R Z7832 u104 104) u118 118),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u22 Z1086 22),(R (R Z5139 u38 38) u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6075 u104 104),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u63 Z3019 63),(R Z6851 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z300,(R (R Z4239 u48 48) u84 84),Z300,Z300⟩,⟨Z1366,(R (R Z5307 u48 48) u84 84),Z1366,Z1366⟩,⟨Z2358,(R Z6423 u104 104),Z2358,Z2358⟩,⟨Z3216,(R Z7002 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R Z588 u10 10),(R Z4600 u38 38),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u22 Z1505 22),(R (R (R Z5713 u36 36) u48 48) u96 96),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2544 49),(R Z6575 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,Z7423,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4917 u48 48) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,(R Z5816 u38 38),Z1799,Z1799⟩,⟨(R u63 Z2808 63),Z6708,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3665,Z7651,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),(R Z5163 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,Z6236,Z2135,Z2135⟩,⟨Z3085,(R Z6879 u118 118),Z3085,Z3085⟩⟩,⟨⟨Z353,Z4366,Z353,Z353⟩,⟨Z1395,(R Z5540 u96 96),Z1395,Z1395⟩,⟨(R u106 Z2386 106),(R Z6467 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3248 127),(R Z7032 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4678 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R (R Z5743 u48 48) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z6608,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,Z7444,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4981 u36 36) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1868 u108 108),Z5856,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2859,Z6768,Z2859,Z2859⟩,⟨Z3722,(R Z7685 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4084 u36 36) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1265,(R Z5232 u84 84),Z1265,Z1265⟩,⟨Z2210,(R Z6288 u118 118),Z2210,Z2210⟩,⟨(R Z3120 u108 108),Z6937,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4472 u96 96),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1411,Z5579,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6507 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z7333,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z707,(R (R Z4734 u76 76) u84 84),Z707,Z707⟩,⟨Z1629,(R Z5774 u36 36),Z1629,Z1629⟩,⟨(R Z2670 u36 36),(R Z6640 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,(R Z7484 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5024 u38 38) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z5984,Z1911,Z1911⟩,⟨(R u113 Z2952 113),(R Z6791 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3763,Z7720,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,Z7727,(R u1 Z7 1)⟩,⟨(R u18 Z974 18),(R Z5030 u76 76),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1920,(R Z6002 u104 104),Z1920,Z1920⟩,⟨Z2961,Z6818,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z225 65),(R Z4100 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,(R (R Z5243 u48 48) u84 84),Z1282,Z1282⟩,⟨Z2230,Z6304,Z2230,Z2230⟩,⟨(R u63 Z3125 63),(R Z6944 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4502,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5586,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2504 u104 104),Z6520,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),Z7340,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z712,(R Z4758 u36 36),Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5779 u36 36) u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2679,(R Z6651 u104 104),Z2679,Z2679⟩,⟨Z3579,(R Z7573 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R (R Z7789 u108 108) u118 118),(R u65 Z30 65)⟩,⟨Z1069,(R Z5072 u84 84),Z1069,Z1069⟩,⟨Z2003,Z6052,Z2003,Z2003⟩,⟨(R u106 Z3003 106),Z6835,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z282,Z4178,Z282,Z282⟩,⟨(R u74 Z1320 74),(R (R Z5277 u38 38) u84 84),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2326,(R Z6343 u118 118),Z2326,Z2326⟩,⟨Z3194,Z6982,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z530 15),(R Z4560 u36 36),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1491,(R Z5662 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R Z6552 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z7363 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R Z4870 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1755 106),(R Z5804 u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2738 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7637,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5149 u36 36),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2104 u42 42),(R Z6083 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),Z6860,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4314,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨(R u106 Z2375 106),(R Z6442 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3227 u118 118),(R Z7011 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4610 u38 38),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1512,(R (R Z5719 u38 38) u96 96),Z1512,Z1512⟩,⟨(R u49 Z2549 49),(R Z6584 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7430,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1813,Z5827,Z1813,Z1813⟩,⟨(R u63 Z2826 63),Z6719,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3691,Z7664,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z158,(R Z4016 u38 38),Z158,Z158⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5178,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6256,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3094,Z6921,Z3094,Z3094⟩⟩,⟨⟨Z380,(R Z4408 u48 48),Z380,Z380⟩,⟨Z1400,(R Z5550 u36 36),Z1400,Z1400⟩,⟨(R u106 Z2391 106),Z6480,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3253 127),Z7296,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4696 u48 48),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5753 u36 36) u38 38),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z6620,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,Z7452,Z3506,Z3506⟩⟩,⟨⟨Z917,(R (R (R Z5008 u48 48) u76 76) u96 96),Z917,Z917⟩,⟨(R Z1892 u38 38),(R Z5865 u48 48),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2892 88),(R Z6774 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3730,(R Z7695 u118 118),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3799,(R Z7732 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z985 18),(R (R Z5043 u48 48) u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1957,(R Z6011 u108 108),Z1957,Z1957⟩,⟨Z2978,(R Z6822 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z233 65),(R Z4122 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1287,Z1287⟩,⟨(R Z2237 u108 108),Z6314,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6964 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z4522 u96 96),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5604 u48 48) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2514 49),(R Z6528 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7346 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4780 u48 48) u84 84),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5783 u36 36) u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2687,Z6660,Z2687,Z2687⟩,⟨Z3595,(R Z7581 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R Z7815 u118 118),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),Z5114,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),Z6060,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z3007 106),Z6839,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z291,(R Z4206 u84 84),Z291,Z291⟩,⟨Z1327,(R (R Z5283 u38 38) u84 84),Z1327,Z1327⟩,⟨Z2341,Z6402,Z2341,Z2341⟩,⟨Z3199,(R Z6987 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4574 u36 36) u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R (R Z5676 u38 38) u48 48),Z1497,Z1497⟩,⟨(R u113 Z2537 113),Z6560,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z7380 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),(R Z4890 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1786 u36 36),(R Z5808 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6695 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,(R Z7641 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R Z5155 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,Z6092,Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z6866 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4332 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1387,(R Z5470 u36 36),Z1387,Z1387⟩,⟨(R u106 Z2379 106),Z6448,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3235 63),(R Z7018 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4618 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z5723 u38 38) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z6592,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,Z7435,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4934 u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1847,Z5831,Z1847,Z1847⟩,⟨(R u127 Z2841 127),Z6723,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,(R (R Z7671 u104 104) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z174,(R Z4050 u76 76),Z174,Z174⟩,⟨Z1238,(R Z5189 u48 48),Z1238,Z1238⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6272,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨Z3106,(R Z6925 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u88 Z391 88),(R Z4434 u38 38),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1404,(R Z5557 u38 38),Z1404,Z1404⟩,⟨Z2398,(R Z6488 u118 118),Z2398,Z2398⟩,⟨(R u127 Z3257 127),(R Z7300 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z696 u10 10),(R Z4712 u48 48),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5758 u36 36) u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6627,Z2645,Z2645⟩,⟨Z3528,(R Z7459 u118 118),Z3528,Z3528⟩⟩,⟨⟨(R Z938 u17 17),(R (R Z5016 u36 36) u76 76),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1897,Z5907,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z6782,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3739,Z7709,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R (R Z7749 u104 104) u108 108),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5052 u48 48) u76 76),Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R Z6022 u118 118),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2990 u42 42),(R Z6827 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z244,(R Z4146 u96 96),Z244,Z244⟩,⟨(R u18 Z1297 18),(R (R Z5265 u84 84) u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2252,(R Z6323 u104 104),Z2252,Z2252⟩,⟨(R u127 Z3154 127),Z6973,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R Z4538 u48 48) u96 96),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1471,(R Z5615 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2525 113),Z6536,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7351 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4849 u36 36) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5787 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2696 u84 84),(R Z6668 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3616,Z7596,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R (R Z7826 u104 104) u108 108),(R u1 Z42 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5134 u48 48),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2029,Z6067,Z2029,Z2029⟩,⟨(R u106 Z3011 106),Z6845,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4216 u36 36) u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1341,(R Z5298 u84 84),Z1341,Z1341⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,⟨Z3203,(R Z6994 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z584,(R Z4590 u38 38),Z584,Z584⟩,⟨(R u22 Z1502 22),(R Z5704 u48 48),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2541,Z6567,Z2541,Z2541⟩,⟨Z3394,(R Z7389 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4910 u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R (R Z5813 u38 38) u48 48),Z1796,Z1796⟩,⟨(R u22 Z2768 22),(R Z6703 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3651,(R Z7647 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R Z5160 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2115 106),Z6099,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R Z6872 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R Z4354 u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,Z5530,Z1392,Z1392⟩,⟨Z2383,Z6458,Z2383,Z2383⟩,⟨(R u63 Z3242 63),(R Z7028 u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4636 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1520 22),(R (R Z5728 u48 48) u96 96),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2597 49),Z6600,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7440,Z3488,Z3488⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4970 u38 38) u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5853 u48 48),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R Z6729 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3704,(R (R Z7680 u108 108) u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4070 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1260 u17 17),(R (R Z5224 u84 84) u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2191,Z6284,Z2191,Z2191⟩,⟨Z3115,Z6934,Z3115,Z3115⟩⟩,⟨⟨Z406,(R Z4456 u48 48),Z406,Z406⟩,⟨Z1408,Z5572,Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6495,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7320,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4720 u48 48),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5763 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,(R (R Z6635 u104 104) u108 108),Z2658,Z2658⟩,⟨Z3539,(R (R Z7472 u104 104) u118 118),Z3539,Z3539⟩⟩,⟨⟨Z961,(R (R Z5020 u36 36) u76 76),Z961,Z961⟩,⟨Z1905,Z5970,Z1905,Z1905⟩,⟨(R u113 Z2943 113),(R Z6786 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3746,(R Z7715 u104 104),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R (R Z7761 u108 108) u118 118),(R u65 Z26 65)⟩,⟨(R Z1049 u17 17),(R (R Z5063 u36 36) u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6028,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2995,Z6831,Z2995,Z2995⟩⟩,⟨⟨(R u22 Z261 22),Z4158,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1311 u10 10),(R (R Z5269 u36 36) u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2295,Z6335,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6978,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4548 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1481,(R Z5649 u48 48),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z6544 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7355 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),(R Z4863 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1749 106),(R (R Z5792 u38 38) u48 48),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2700,(R Z6676 u108 108),Z2700,Z2700⟩,⟨Z3620,Z7633,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7841,(R u65 Z65 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R (R Z5144 u48 48) u96 96),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6076 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),Z6853,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4240 u48 48) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,(R (R Z5308 u48 48) u84 84),Z1369,Z1369⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z6428,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨Z3219,(R Z7004 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R Z589 u10 10),(R Z4602 u38 38),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u22 Z1508 22),(R (R Z5714 u36 36) u96 96),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6576 u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3434,Z7424,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z755 79),(R Z4919 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,Z5823,Z1800,Z1800⟩,⟨(R u63 Z2811 63),(R Z6711 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3666,(R Z7655 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4006 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5164 u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2167 106),Z6244,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3086,(R Z6881 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z366,Z4370,Z366,Z366⟩,⟨Z1396,(R Z5541 u96 96),Z1396,Z1396⟩,⟨(R u106 Z2387 106),(R Z6468 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3249 127),(R Z7034 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4680 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1545,(R (R Z5747 u48 48) u96 96),Z1545,Z1545⟩,⟨(R u113 Z2622 113),(R Z6611 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,(R Z7446 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R (R Z4982 u38 38) u76 76),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5857 u48 48),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2871,Z6769,Z2871,Z2871⟩,⟨Z3725,(R Z7687 u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4086 u38 38) u76 76),Z194,Z194⟩,⟨Z1267,(R Z5234 u84 84),Z1267,Z1267⟩,⟨Z2212,Z6291,Z2212,Z2212⟩,⟨(R Z3121 u108 108),Z6938,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4478 u38 38),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1412,(R Z5581 u48 48),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6512,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z7334,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4740 u76 76) u96 96),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1630 u24 24),(R (R Z5775 u36 36) u48 48),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),(R Z6643 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3564,(R Z7486 u118 118),Z3564,Z3564⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5025 u38 38) u48 48) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1912,Z5988,Z1912,Z1912⟩,⟨(R u113 Z2953 113),Z6806,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3765,(R Z7723 u108 108),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35726 ok35726)
