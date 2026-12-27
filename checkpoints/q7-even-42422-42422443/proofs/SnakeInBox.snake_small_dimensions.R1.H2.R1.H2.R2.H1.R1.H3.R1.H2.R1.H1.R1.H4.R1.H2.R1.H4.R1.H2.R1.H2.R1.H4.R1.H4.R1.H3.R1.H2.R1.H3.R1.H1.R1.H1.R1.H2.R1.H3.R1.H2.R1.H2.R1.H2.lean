import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s26206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350381572120) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 927853685504589876) (lf 1368103) (lf 1368103)) (node (lf 120960038027404) (lf 122609103339594) (lf 120960038027404) (lf 120960038027404)) (lf 16980533429)) (node (node (lf 13624254603) (lf 918844284810625040) (lf 13624254603) (lf 13624254603)) (node (lf 16107700368) (lf 131954818023496) (lf 16107700368) (lf 16107700368)) (node (lf 135804250415255) (lf 891789697402585100) (lf 135804250415255) (lf 135804250415255)) (lf 17249050845)) (node (node (lf 1220629) (lf 112162668757016) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 76972189941772) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 765702101975515172) (lf 778327) (lf 778327)) (lf 3490073)) (node (node (lf 14832345243) (lf 12080021548) (lf 14832345243) (lf 14832345243)) (node (lf 1663171) (lf 860288695038050342) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 7969822195638356869162) (lf 16040943787) (lf 16040943787)) (lf 3293521))) (node (node (node (lf 1335435) (lf 100066497560630) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8855301946572114755638) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 1062972121699680338) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130775)) (node (node (lf 112710479126669) (lf 837755296490422296) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 1135043459230433400) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 6272631656766815633428) (lf 66526426865737) (lf 66526426865737)) (lf 2105567)) (node (node (lf 1237015) (lf 113263388508184) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1004400583371014164) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876163) (lf 8117396144929766834212) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 221199) (lf 13422362668) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 1004413778987139114) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091621) (lf 828760193340211250) (lf 139104396091621) (lf 139104396091621)) (lf 3228003))) (node (node (node (lf 11074117765) (lf 1671331) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 9298276005921082507318) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512453668972429395) (lf 6272631652368769122316) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 17249018041)) (node (node (lf 11745222795) (lf 117653515894808) (lf 11745222795) (lf 11745222795)) (node (lf 12416622741) (lf 131955757547606) (lf 12416622741) (lf 12416622741)) (node (lf 121510733439179) (lf 7305739396888977145876) (lf 121510733439179) (lf 121510733439179)) (lf 8658034801)) (node (node (lf 48932092846101) (lf 1117024657037197336) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980123835) (lf 765702102982148132) (lf 16980123835) (lf 16980123835)) (node (lf 893029) (lf 945846088681275428) (lf 893029) (lf 893029)) (lf 3424567)) (node (node (lf 1826967) (lf 16107044908) (lf 1826967) (lf 1826967)) (node (lf 5973352521) (lf 1062972119552196658) (lf 5973352521) (lf 5973352521)) (node (lf 16175194287) (lf 101162049732664) (lf 16175194287) (lf 16175194287)) (lf 3482023))) (node (node (node (lf 9664774276) (lf 16107724912) (lf 9664774276) (lf 9664774276)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (node (lf 6241820755) (lf 8707610877302113878028) (lf 6241820755) (lf 6241820755)) (lf 9298289549712696230074)) (node (node (lf 10805715085) (lf 112162266054680) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 14966128703) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 8707836061681529323540) (lf 68725718605853) (lf 68725718605853)) (lf 3178765)) (node (node (lf 14698111123) (lf 13691486236) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 1004418176631062564) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 828753597881057318) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227973)) (node (node (lf 352291) (lf 6863008549512073887796) (lf 352291) (lf 352291)) (node (lf 113813212455051) (lf 1062972119954849848) (lf 113813212455051) (lf 113813212455051)) (node (lf 140753663541484) (lf 8707836089169320017990) (lf 140753663541484) (lf 140753663541484)) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 13087506460) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 113261777895476) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 122609640030288) (lf 1695823) (lf 1695823)) (lf 16980418741)) (node (node (lf 13624500363) (lf 1080976070419546128) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 113263388557390) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 909804097522712588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980484317)) (node (node (lf 46732801187861) (lf 900825483422728216) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 1004421473555382284) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 765702103586127908) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 10805813389) (lf 12214255660) (lf 10805813389) (lf 10805813389)) (node (lf 178127595175940) (lf 122606687223846) (lf 178127595175940) (lf 178127595175940)) (node (lf 9224444023324234301610) (lf 909820588586516522) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293523))) (node (node (node (lf 7158066364012550996100) (lf 864793393975787578) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 109963377180726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434513) (lf 120953259155548) (lf 62127843434513) (lf 62127843434513)) (lf 16577781975)) (node (node (lf 918820095555379338) (lf 10469212184) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638464533) (lf 117661569302606) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601361141784) (lf 7748371182666264117268) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 2056415)) (node (node (lf 5838675991) (lf 136353133035544) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 1004413777510744084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892547) (lf 7969885242734605287460) (lf 1892547) (lf 1892547)) (lf 3506477)) (node (node (lf 778255) (lf 13690896428) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 972870984376451114) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 972875381953134642) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 136353133650040) (lf 4765048839) (lf 4765048839)) (node (lf 1351139264859291660) (lf 12482936890) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12470512453668972421138) (lf 738667310071709708) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 8389615707)) (node (node (lf 13892968591) (lf 138546786959384) (lf 13892968591) (lf 13892968591)) (node (lf 12148056213) (lf 136354072559706) (lf 12148056213) (lf 12148056213)) (node (lf 121510733373595) (lf 7969822183543728963604) (lf 121510733373595) (lf 121510733373595)) (lf 17249050865)) (node (node (lf 10330573028832560988180) (lf 85767544471580) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953493661) (lf 828752495617966116) (lf 12953493661) (lf 12953493661)) (node (lf 15906676901) (lf 990882084955062308) (lf 15906676901) (lf 15906676901)) (lf 3473723)) (node (node (lf 2214830105) (lf 1135039055815114796) (lf 2214830105) (lf 2214830105)) (node (lf 14564270279) (lf 909832140437930040) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 945857083797553208) (lf 16040911023) (lf 16040911023)) (lf 3375481))) (node (node (node (lf 13422952582) (lf 702640708586242064) (lf 13422952582) (lf 13422952582)) (node (lf 131403384971407) (lf 9150666030031676768320) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 765688907835981836) (lf 51133264076821) (lf 51133264076821)) (lf 1711438235534573660)) (node (node (lf 5570207763) (lf 1080962874132037656) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 860277698176778252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567320846287716380) (lf 6789149506826970382372) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3326221)) (node (node (lf 8043618171440365453450) (lf 117658213859356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 990882084351082532) (lf 1564855) (lf 1564855)) (node (lf 8121032777) (lf 909818391173873702) (lf 8121032777) (lf 8121032777)) (lf 3162439)) (node (node (lf 1400995) (lf 819754093865517108) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 972886377539240006) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 1062960569982451786) (lf 7718199347) (lf 7718199347)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 1597484) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 119858847760436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644899552838074382) (lf 6980100176) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136355684057268)) (node (node (lf 24740957921293) (lf 9664364560) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617462112403) (lf 119860458373204) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 76972793921548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056863)) (node (node (lf 83418980840616371454885892) (lf 1116998268757737496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023577) (lf 1062926485121916940) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 8117369123332002562084) (lf 876647) (lf 876647)) (lf 3522847)) (node (node (lf 14832345237) (lf 112163071459372) (lf 14832345237) (lf 14832345237)) (node (lf 47834058006599) (lf 105014501376038) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314408036) (lf 990885382684540970) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211609))) (node (node (node (lf 106501) (lf 112163273834560) (lf 106501) (lf 106501)) (node (lf 129205167055019) (lf 113261912113206) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716465226540187664) (lf 129749620686943) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2039929)) (node (node (lf 5301739535) (lf 95660598984728) (lf 5301739535) (lf 5301739535)) (node (lf 12148170901) (lf 138552290541646) (lf 12148170901) (lf 12148170901)) (node (lf 136354006221000) (lf 8707601874500905631764) (lf 136354006221000) (lf 136354006221000)) (lf 2023615)) (node (node (lf 12282159239) (lf 688152) (lf 12282159239) (lf 12282159239)) (node (lf 16845856947) (lf 972858889748545556) (lf 16845856947) (lf 16845856947)) (node (lf 1925283) (lf 909817291662245924) (lf 1925283) (lf 1925283)) (lf 3440943)) (node (node (lf 1319055) (lf 131955086458924) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 122606955855914) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399366860) (lf 7969885253729721565240) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3244397))) (node (node (node (lf 1630343) (lf 688163) (lf 1630343) (lf 1630343)) (node (lf 11142112669538808283150) (lf 109964048269376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 738667311682322444) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16980599019)) (node (node (lf 1225023080250851340) (lf 112161863352344) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107957927) (lf 138555109113976) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 7969885233938512265236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17248952513)) (node (node (lf 6107144219) (lf 810733700471226396) (lf 6107144219) (lf 6107144219)) (node (lf 105565599989916) (lf 891802892548751396) (lf 105565599989916) (lf 105565599989916)) (node (lf 7047274567) (lf 765703201487142950) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 4362346521) (lf 918844286823890990) (lf 4362346521) (lf 4362346521)) (node (lf 50033081278475) (lf 122607895183416) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 8707836081472738623544) (lf 62129856946281) (lf 62129856946281)) (lf 3473785))) (node (node (node (lf 1812045835) (lf 7084252365015470014480) (lf 1812045835) (lf 1812045835)) (node (lf 16174817455) (lf 1117004871196672072) (lf 16174817455) (lf 16174817455)) (node (lf 48934106587207) (lf 6789203536828359393292) (lf 48934106587207) (lf 48934106587207)) (lf 16980599021)) (node (node (lf 12013707411) (lf 900819985864507416) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 1004393985764278284) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 7748380198661611896868) (lf 139103053766813) (lf 139103053766813)) (lf 3490065)) (node (node (lf 51129237020685) (lf 9150666010240467468316) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253865320504) (lf 122606553202724) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315742795) (lf 1062940778772955174) (lf 7315742795) (lf 7315742795)) (lf 3195211)) (node (node (lf 3020201989) (lf 7379562419573154644020) (lf 3020201989) (lf 3020201989)) (node (lf 8634004080183119200394) (lf 122608834904134) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990835) (lf 1062968266563715152) (lf 1990835) (lf 1990835)) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 963877534721294388) (lf 1204359) (lf 1204359)) (node (lf 7046750245) (lf 102266795671606) (lf 7046750245) (lf 7046750245)) (node (lf 131405532684431) (lf 1004423677276291154) (lf 131405532684431) (lf 131405532684431)) (lf 8121147447)) (node (node (lf 9887652997285959254020) (lf 136349106503696) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929061901273753084066) (lf 16107798640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106603545) (lf 8707836057283482812428) (lf 48934106603545) (lf 48934106603545)) (lf 115457138689183988937637950)) (node (node (lf 98966516703378) (lf 13422362648) (lf 98966516703378) (lf 98966516703378)) (node (lf 136902151184567) (lf 1004392886789505044) (lf 136902151184567) (lf 136902151184567)) (node (lf 13060808272824844976162) (lf 7453313358275015016484) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3326245)) (node (node (lf 270359) (lf 112163608395820) (lf 270359) (lf 270359)) (node (lf 12027664488512367419398) (lf 860288695306485802) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 13429788193594314358828) (lf 8707836073776157229098) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3277149))) (node (node (node (lf 1155205) (lf 13423108168) (lf 1155205) (lf 1155205)) (node (lf 1053937981793255562) (lf 119858981978166) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63227757764691) (lf 6789068428839538032652) (lf 63227757764691) (lf 63227757764691)) (lf 13872528070710259286072)) (node (node (lf 9731956875) (lf 105557411594264) (lf 9731956875) (lf 9731956875)) (node (lf 12416622757) (lf 16107044948) (lf 12416622757) (lf 12416622757)) (node (lf 51133398278219) (lf 765693307493105684) (lf 51133398278219) (lf 51133398278219)) (lf 2105473)) (node (node (lf 31337759301653) (lf 1117012562409111576) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001260109979) (lf 1062930883168428052) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 90166933454884) (lf 1876069) (lf 1876069)) (lf 3309875)) (node (node (lf 1564827) (lf 688172) (lf 1564827) (lf 1564827)) (node (lf 5973286983) (lf 1004413779524010034) (lf 5973286983) (lf 5973286983)) (node (lf 7449731119) (lf 7969903268128231079992) (lf 7449731119) (lf 7449731119)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (node (lf 11745452199) (lf 1117004870659801152) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 7305658327697637818380) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315707)) (node (node (lf 9731956877) (lf 819754091852234776) (lf 9731956877) (lf 9731956877)) (node (lf 100617327796375) (lf 122607895044152) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 8117513229723985657876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 10537361547) (lf 105563585773596) (lf 10537361547) (lf 10537361547)) (node (lf 138551351476380) (lf 105014366961700) (lf 138551351476380) (lf 138551351476380)) (node (lf 16040911015) (lf 7453313359374526644262) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 12953329809) (lf 11677630510) (lf 12953329809) (lf 12953329809)) (node (lf 1486246157188947978) (lf 1004423675531460664) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 13577380161132323242064) (lf 108858631127110) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3219847))) (node (node (node (lf 80396297311661228071944203) (lf 918833289694183440) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16107700398) (lf 981894675970031688) (lf 16107700398) (lf 16107700398)) (node (lf 119311441748167) (lf 828739302619283468) (lf 119311441748167) (lf 119311441748167)) (lf 17249050861)) (node (node (lf 12013756563) (lf 1080963973643681816) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 860288693293219852) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135028616763637916) (lf 8707610890496253411364) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3326229)) (node (node (lf 86322065875085) (lf 864790088797028396) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581217) (lf 860280998456541222) (lf 1581217) (lf 1581217)) (node (lf 16846266603) (lf 1062940778773151782) (lf 16846266603) (lf 16846266603)) (lf 3539279)) (node (node (lf 125356406513826) (lf 8855301945472603127860) (lf 125356406513826) (lf 125356406513826)) (node (lf 121509793849485) (lf 1004418179181199434) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315699) (lf 990907373722501202) (lf 16846315699) (lf 16846315699)) (lf 107215269134360))))) (node (node (node (node (node (lf 90117) (lf 136352529055768) (lf 90117) (lf 90117)) (node (lf 3691372583) (lf 112162266316852) (lf 3691372583) (lf 3691372583)) (node (lf 129756131049612) (lf 1062960569982378058) (lf 129756131049612) (lf 129756131049612)) (lf 16980582629)) (node (node (lf 11476787339) (lf 109960827043856) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 7969885229540465754124) (lf 135804116164807) (lf 135804116164807)) (lf 16980484317)) (node (node (lf 29139004497941) (lf 102260219002904) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 1004418175020449804) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 7748398213060121411620) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 88521223348365) (lf 1080962874132037676) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 1004403883113906214) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 828755796904312874) (lf 16846250187) (lf 16846250187)) (lf 3162451))) (node (node (node (lf 1597579) (lf 107214598209590) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 9150449851752004452406) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 118754235899992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130743)) (node (node (lf 112710479093893) (lf 864776894657298456) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579237) (lf 981897974504915022) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972287513) (lf 6567779561946705330196) (lf 48933972287513) (lf 48933972287513)) (lf 2105535)) (node (node (lf 1677910035) (lf 13690896408) (lf 1677910035) (lf 1677910035)) (node (lf 136352328261812) (lf 828743701672427540) (lf 136352328261812) (lf 136352328261812)) (node (lf 1876131) (lf 828752498369429540) (lf 1876131) (lf 1876131)) (lf 3375405)) (node (node (lf 778267) (lf 1080973869248479276) (lf 778267) (lf 778267)) (node (lf 127008023060679) (lf 105014769614890) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823949) (lf 7969822200036403380274) (lf 132507057823949) (lf 132507057823949)) (lf 3309923))) (node (node (node (lf 11074183301) (lf 1671363) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 918844287629197370) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470404365078758055954) (lf 6567779557548658819084) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 16711884985)) (node (node (lf 13892706443) (lf 360472) (lf 13892706443) (lf 13892706443)) (node (lf 12148056213) (lf 136353804124246) (lf 12148056213) (lf 12148056213)) (node (lf 138003542139091) (lf 7453313349478921994260) (lf 138003542139091) (lf 138003542139091)) (lf 8658034753)) (node (node (lf 10330428900450345598996) (lf 1135043453861691416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550840477) (lf 1004396186398179364) (lf 12550840477) (lf 12550840477)) (node (lf 7315693605) (lf 8707809048879858073636) (lf 7315693605) (lf 7315693605)) (lf 3522871)) (node (node (lf 1564815) (lf 16643981356) (lf 1564815) (lf 1564815)) (node (lf 7047094345) (lf 891817741928415288) (lf 7047094345) (lf 7047094345)) (node (lf 16040943823) (lf 1062950674377605176) (lf 16040943823) (lf 16040943823)) (lf 3506545))) (node (node (node (lf 109960827551876) (lf 16644595832) (lf 109960827551876) (lf 109960827551876)) (node (lf 16040452239) (lf 131954281152576) (lf 16040452239) (lf 16040452239)) (node (lf 51132995624981) (lf 6789167508031340363788) (lf 51132995624981) (lf 51132995624981)) (lf 2072701)) (node (node (lf 1319057) (lf 927840484519739416) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925158) (lf 12818645087) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 990873288862040084) (lf 68725718556701) (lf 68725718556701)) (lf 3195149)) (node (node (lf 12550627467) (lf 113260167282716) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 972882533879054372) (lf 516143) (lf 516143)) (node (lf 66528037642313) (lf 8707691956389057855526) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 417827) (lf 7084369478396991160372) (lf 417827) (lf 417827)) (node (lf 129207314784459) (lf 108858027147334) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990771) (lf 1062958370959196230) (lf 1990771) (lf 1990771)) (lf 3539325)))) (node (node (node (node (lf 9518673074317735018500) (lf 13691543596) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 127005875364007) (lf 12080283700) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 118753631862864) (lf 44535523139655) (lf 44535523139655)) (lf 138555110080740)) (node (node (lf 7453250302387237781643) (lf 1117004867438575632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 13826097230) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191327264458147414166) (lf 8707773006888699510796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056891)) (node (node (lf 83418980732527781374738436) (lf 112163071459352) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119897) (lf 990896930777956364) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 8707628904894762926116) (lf 843877) (lf 843877)) (lf 3440927)) (node (node (lf 14832378013) (lf 1080963973643681836) (lf 14832378013) (lf 14832378013)) (node (lf 1459221260487163908) (lf 1004418176765280294) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1941613) (lf 909820590197129258) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 1089541) (lf 12483584058) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 8855337975369133785142) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843385361) (lf 122610311299164) (lf 62127843385361) (lf 62127843385361)) (lf 16577781943)) (node (node (lf 918820095555379332) (lf 1080949679992307736) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1387139475112869908) (lf 119860592590926) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136903762043081) (lf 7969732111551181389844) (lf 136903762043081) (lf 136903762043081)) (lf 2056383)) (node (node (lf 5838921751) (lf 13825064984) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 81370236452884) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892515) (lf 891802893152731172) (lf 1892515) (lf 1892515)) (lf 3522861)) (node (node (lf 86441664369572614215221262) (lf 117661435084844) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 1004423674591936554) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080994218402152652) (lf 972875383026942002) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3228009))) (node (node (node (lf 1171591) (lf 13825761358) (lf 1171591) (lf 1171591)) (node (lf 1351139264859242508) (lf 119859250413626) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 133605361377491) (lf 7748371178268217606156) (lf 133605361377491) (lf 133605361377491)) (lf 8389615675)) (node (node (lf 7600842263877932630150) (lf 810743593928343576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 8117396136133673811988) (lf 138003407855819) (lf 138003407855819)) (lf 17249050817)) (node (node (lf 10330573028833030774806) (lf 10469343260) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980123829) (lf 860288694903832612) (lf 16980123829) (lf 16980123829)) (node (lf 1876133) (lf 8707854084876131860516) (lf 1876133) (lf 1876133)) (lf 3506491)) (node (node (lf 2214830097) (lf 6715425586424339398702) (lf 2214830097) (lf 2214830097)) (node (lf 14497161414) (lf 1004413779926663224) (lf 14497161414) (lf 14497161414)) (node (lf 16040714415) (lf 8707809059874974351416) (lf 16040714415) (lf 16040714415)) (lf 3408249))) (node (node (node (lf 13422952580) (lf 9663873040) (lf 13422952580) (lf 13422952580)) (node (lf 131403384938639) (lf 963882483865796680) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973385237) (lf 7969759128750899150860) (lf 5973385237) (lf 5973385237)) (lf 14020102025499227553884)) (node (node (lf 5570453523) (lf 1116991671687872536) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 738667311078342668) (lf 1515577) (lf 1515577)) (node (lf 1567320846287667228) (lf 7305658340891777351716) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3375377)) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 1004423674189283364) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820872) (lf 8707773021182350671910) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211591)) (node (node (lf 1466531) (lf 100067638165556) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 1004421477447696454) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023667) (lf 972892974139195472) (lf 2023667) (lf 2023667)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 11678277678) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 131953475846196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 129749620613200) (lf 131405532717255) (lf 131405532717255)) (lf 138554707312820)) (node (node (lf 9887580933094851559428) (lf 1134986279256752144) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 1671252) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777753) (lf 1062926485121794060) (lf 1777753) (lf 1777753)) (lf 1007711)) (node (node (lf 83418980840616371656237060) (lf 1135012667535654936) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639513) (lf 1062972117002059788) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 801730900605157412) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 14832345229) (lf 12885426220) (lf 14832345229) (lf 14832345229)) (node (lf 56630687948871) (lf 122606687420454) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144620) (lf 93465468338218) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (node (lf 129204361715851) (lf 12214501430) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513271052884049936) (lf 129757338239080) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 66528440295481)) (node (node (lf 5301723147) (lf 98959536521240) (lf 5301723147) (lf 5301723147)) (node (lf 1482931) (lf 9150666037728258162766) (lf 1482931) (lf 1482931)) (node (lf 136354006221000) (lf 6789149498030877360148) (lf 136354006221000) (lf 136354006221000)) (lf 1958111)) (node (node (lf 14429642887) (lf 138546787287064) (lf 14429642887) (lf 14429642887)) (node (lf 12550758555) (lf 1004423673115541524) (lf 12550758555) (lf 12550758555)) (node (lf 1990851) (lf 8707773020082839044132) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 1826977) (lf 136353133035564) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 1062972119015325738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 891813888269008952) (lf 7584211023) (lf 7584211023)) (lf 3260781))) (node (node (node (lf 11208351879) (lf 1335380) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 9150485886046581620800) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981902380672499858) (lf 8707601870102859120652) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980599003)) (node (node (lf 10035389081661512728588) (lf 11677319192) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669491) (lf 9298276037806919712880) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 972858889278717972) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1157563659344281792)) (node (node (lf 3959644171) (lf 98966515908636) (lf 3959644171) (lf 3959644171)) (node (lf 138551351525556) (lf 1004411579561197604) (lf 138551351525556) (lf 138551351525556)) (node (lf 7047274535) (lf 765703203097755686) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 4362346513) (lf 8855337970971087274030) (lf 4362346513) (lf 4362346513)) (node (lf 1486246157188972619) (lf 1004418177973239864) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 70926084186217) (lf 990893080071340088) (lf 70926084186217) (lf 70926084186217)) (lf 3506553))) (node (node (node (lf 2885787659) (lf 85771570872336) (lf 2885787659) (lf 2885787659)) (node (lf 16174669969) (lf 1135019269706186824) (lf 16174669969) (lf 16174669969)) (node (lf 65426781003847) (lf 801717706465624076) (lf 65426781003847) (lf 65426781003847)) (lf 2072827)) (node (node (lf 14161191059) (lf 112162400288792) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1004396184787566604) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053652125) (lf 7969741127546529169444) (lf 139103053652125) (lf 139103053652125)) (lf 3522833)) (node (node (lf 85837127537679366701088780) (lf 9298275991627431346204) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 1062954526426628132) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 945847188192903206) (lf 7315742763) (lf 7315742763)) (lf 3244363)) (node (node (lf 6778363941) (lf 918839889179967540) (lf 6778363941) (lf 6778363941)) (node (lf 8634058123378647646346) (lf 1062958370959122502) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880275) (lf 1062970465587003472) (lf 16577880275) (lf 16577880275)) (lf 98966985670680)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (node (lf 7046897703) (lf 918839889314185270) (lf 7046897703) (lf 7046897703)) (node (lf 1071978770998051014) (lf 115455701016658) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7986667575)) (node (node (lf 9887652997286160605188) (lf 138548129792016) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8929043885775664726162) (lf 16644669560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426882121) (lf 8707854071681992327180) (lf 66526426882121) (lf 66526426882121)) (lf 2105595)) (node (node (lf 98966046916740) (lf 1080973869248479256) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184565) (lf 860278798225293332) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892581) (lf 828752496758816804) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 270351) (lf 109956800512044) (lf 270351) (lf 270351)) (node (lf 12027736546106405347334) (lf 1004403883382341674) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 139104396091627) (lf 990885383489945642) (lf 139104396091627) (lf 139104396091627)) (lf 3318163))) (node (node (node (lf 1220741) (lf 13423370312) (lf 1220741) (lf 1220741)) (node (lf 1053944578863022218) (lf 131953610063926) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 666609717644263436) (lf 63228026216531) (lf 63228026216531)) (lf 16712130777)) (node (node (lf 9731956871) (lf 109955994976280) (lf 9731956871) (lf 9731956871)) (node (lf 12416622741) (lf 16643981396) (lf 12416622741) (lf 12416622741)) (node (lf 67626206978123) (lf 8707628896098669903892) (lf 67626206978123) (lf 67626206978123)) (lf 8658067577)) (node (node (lf 48929945346069) (lf 16107044888) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227823600260169882) (lf 1062972117538930708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 1062939679261327396) (lf 7315726437) (lf 7315726437)) (lf 3326259)) (node (node (lf 1826971) (lf 136347495596076) (lf 1826971) (lf 1826971)) (node (lf 7047028807) (lf 972875382422962226) (lf 7047028807) (lf 7047028807)) (node (lf 16175194347) (lf 909828286778523704) (lf 16175194347) (lf 16175194347)) (lf 3375473))) (node (node (node (lf 13356032135) (lf 14631067738) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 113262583201856) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076883) (lf 7453232280287582666764) (lf 51133264076883) (lf 51133264076883)) (lf 16846250203)) (node (node (lf 1187983) (lf 837768490630152216) (lf 1187983) (lf 1187983)) (node (lf 135801968418983) (lf 105015709261880) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 945837292588253204) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 12550643867) (lf 918844285615931420) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 90166329475108) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 828753596270444582) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 105563922071696) (lf 1116988373153251374) (lf 105563922071696) (lf 105563922071696)) (node (lf 12175328519692063694858) (lf 105015709335608) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13577380161132323209296) (lf 1062958370958999622) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3375485))) (node (node (node (lf 9597722763) (lf 810727103401459728) (lf 9597722763) (lf 9597722763)) (node (lf 16107552912) (lf 13422461000) (lf 16107552912) (lf 16107552912)) (node (lf 135804250415315) (lf 7969822179145682452492) (lf 135804250415315) (lf 135804250415315)) (lf 17249050845)) (node (node (lf 14161240211) (lf 1116992771199516696) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 1004403881369075724) (lf 3825655833) (lf 3825655833)) (node (lf 138553297830044) (lf 6789167521225479897124) (lf 138553297830044) (lf 138553297830044)) (lf 3375385)) (node (node (lf 10537361557) (lf 900818886352863276) (lf 10537361557) (lf 10537361557)) (node (lf 2105537) (lf 1004396186532397094) (lf 2105537) (lf 2105537)) (node (lf 15906726091) (lf 801734199140040746) (lf 15906726091) (lf 15906726091)) (lf 3178833)) (node (node (lf 125355399856260) (lf 9150449850652492824628) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 972888576562495562) (lf 130305886871693) (lf 130305886871693)) (node (lf 16309182643) (lf 990910672257384536) (lf 16309182643) (lf 16309182643)) (lf 13691805720))))) (node (node (node (node (node (lf 155653) (lf 819744752848519196) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 13691682868) (lf 6912598055) (lf 6912598055)) (node (lf 1062970472097464460) (lf 1062972121162809418) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16980582581)) (node (node (lf 11476885643) (lf 927853683088670736) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 138551887888456) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 891789699013197836) (lf 118211661586583) (lf 118211661586583)) (lf 2072813)) (node (node (lf 46731190542357) (lf 1080966172666970136) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023605) (lf 972882532268441612) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 7969759141945038684196) (lf 1827035) (lf 1827035)) (lf 3490077)) (node (node (lf 10805813397) (lf 864791188308672556) (lf 10805813397) (lf 10805813397)) (node (lf 178127595274312) (lf 1004411579695415334) (lf 178127595274312) (lf 178127595274312)) (node (lf 16846250155) (lf 8707691958588081111082) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 9298023804341949300790) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843434569) (lf 122610042863704) (lf 62127843434569) (lf 62127843434569)) (lf 16577880279)) (node (node (lf 702640716170477700) (lf 900805692213133336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638579221) (lf 13825114190) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865689) (lf 6789140490831622602772) (lf 66526426865689) (lf 66526426865689)) (lf 2056439)) (node (node (lf 1677910023) (lf 1671192) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 1004403881905946644) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 8707691955289546227748) (lf 1925351) (lf 1925351)) (lf 3391789)) (node (node (lf 188431) (lf 1117002666804314156) (lf 188431) (lf 188431)) (node (lf 118210990497927) (lf 122606955659306) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091597) (lf 828760194950823986) (lf 139104396091597) (lf 139104396091597)) (lf 3342691))) (node (node (node (lf 1105927) (lf 131955086876784) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 13691732026) (lf 59926403915789) (lf 59926403915789)) (node (lf 12470512451469814947858) (lf 6789140486433576091660) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 1153058410315055288)) (node (node (lf 11745222791) (lf 131948911886360) (lf 11745222791) (lf 11745222791)) (node (lf 1482917) (lf 138552827412566) (lf 1482917) (lf 1482917)) (node (lf 121510733439131) (lf 828743700665794580) (lf 121510733439131) (lf 121510733439131)) (lf 8657969217)) (node (node (lf 10330573015638421454868) (lf 810733698323677212) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16980074677) (lf 860285396368900132) (lf 16980074677) (lf 16980074677)) (node (lf 827429) (lf 972867686445547556) (lf 827429) (lf 827429)) (lf 3359035)) (node (node (lf 1826959) (lf 16912449580) (lf 1826959) (lf 1826959)) (node (lf 7047159881) (lf 891813887665029176) (lf 7047159881) (lf 7047159881)) (node (lf 16040943791) (lf 7969939296925250109496) (lf 16040943791) (lf 16040943791)) (lf 3539313))) (node (node (node (lf 109960827551876) (lf 16912769148) (lf 109960827551876) (lf 109960827551876)) (node (lf 96218744414351) (lf 136352327729216) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933397) (lf 7305676342096147333132) (lf 5704933397) (lf 5704933397)) (lf 14020102025499227553884)) (node (node (lf 1204243) (lf 98961684070424) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 860268902083624972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287716436) (lf 6272640672762163413028) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3244301)) (node (node (lf 14698111115) (lf 10469670940) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 1004421475165995044) (lf 1581247) (lf 1581247)) (node (lf 8121098345) (lf 891803992664358950) (lf 8121098345) (lf 8121098345)) (lf 3293509)) (node (node (lf 1351843) (lf 7379517383576880857140) (lf 1351843) (lf 1351843)) (node (lf 120410282221707) (lf 122608834707526) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896979) (lf 972888576092667978) (lf 7986896979) (lf 7986896979)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 13691805740) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 1080962874132299828) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028331806795) (lf 122610042732624) (lf 61028331806795) (lf 61028331806795)) (lf 1135043461781422260)) (node (node (lf 1155085) (lf 1135019265948090384) (lf 1155085) (lf 1155085)) (node (lf 92487031319406406267060242) (lf 1080977173957705806) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571222) (lf 972854491232206860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1056887)) (node (node (lf 83418980840616371656237074) (lf 12885426200) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543129) (lf 76972794044428) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 6789203550022498926628) (lf 876645) (lf 876645)) (lf 3473695)) (node (node (lf 10537312397) (lf 1116992771199516716) (lf 10537312397) (lf 10537312397)) (node (lf 178127595274244) (lf 1004421475300212774) (lf 178127595274244) (lf 178127595274244)) (node (lf 68727060930667) (lf 8707773023381373927466) (lf 68727060930667) (lf 68727060930667)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 13087752250) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 13691699254) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271052884099144) (lf 1062970465587028060) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16577650871)) (node (node (lf 1140973579) (lf 1116978477548142616) (lf 1140973579) (lf 1140973579)) (node (lf 12416622771) (lf 131955220676686) (lf 12416622771) (lf 12416622771)) (node (lf 14564376776) (lf 8117306064141126238228) (lf 14564376776) (lf 14564376776)) (lf 2023663)) (node (node (lf 12282159251) (lf 1080977167783411736) (lf 12282159251) (lf 12282159251)) (node (lf 12550824107) (lf 122605479264276) (lf 12550824107) (lf 12550824107)) (node (lf 1990891) (lf 8707755005684329529380) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 1319067) (lf 119860458373164) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 105014769811498) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416012) (lf 8707836078174203740210) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3309929))) (node (node (node (lf 1237127) (lf 13826023502) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 7969732107153134878732) (lf 120410953375891) (lf 120410953375891)) (lf 8255135803)) (node (node (lf 1187857) (lf 837765192095219736) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 136355548954736) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 828743702276407316) (lf 120410684874907) (lf 120410684874907)) (lf 17249018097)) (node (node (lf 10330573028833030774804) (lf 9150368772665060474908) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980123805) (lf 1004403882979688484) (lf 16980123805) (lf 16980123805)) (node (lf 1892455) (lf 1062939679261524004) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 4362346525) (lf 810743596075876398) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 105015709139000) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 8117540271112959230008) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424633))) (node (node (node (lf 1138699) (lf 1080943082922508304) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 13691846728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820693) (lf 8117333081340843999244) (lf 6241820693) (lf 6241820693)) (lf 1711436586065690716)) (node (node (lf 10134659219) (lf 1135006070465789976) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 1004392886252634124) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766861) (lf 7453232293481722200100) (lf 139103053766861) (lf 139103053766861)) (lf 3408145)) (node (node (lf 15944730714125) (lf 131951865233436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 105014367158308) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 972868784883367974) (lf 1925227) (lf 1925227)) (lf 3227975)) (node (node (lf 1351717) (lf 8855256909476329340980) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456770) (lf 1004423676470984774) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2056435) (lf 990910671452045392) (lf 2056435) (lf 2056435)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 13087653934) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 136351522422836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 972892974609006674) (lf 113813078204559) (lf 113813078204559)) (lf 138555109966004)) (node (node (lf 9887652990688889487364) (lf 119856431841296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133603213631667) (lf 14362968150) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106603593) (lf 945832894541742092) (lf 48934106603593) (lf 48934106603593)) (lf 974943)) (node (node (lf 810733704834072708) (lf 112163608395800) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 860277698713649172) (lf 106115288719541) (lf 106115288719541)) (node (lf 843811) (lf 8707664933691781955620) (lf 843811) (lf 843811)) (lf 3227941)) (node (node (lf 8117288054694580748428) (lf 1080969471201902636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834057990151) (lf 1062954526560845862) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314407980) (lf 1062942977796210730) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539291))) (node (node (node (lf 172037) (lf 13087801408) (lf 172037) (lf 172037)) (node (lf 837765199679471754) (lf 1116992771199762486) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (lf 66527500640313)) (node (node (lf 5301723143) (lf 100059182366744) (lf 5301723143) (lf 5301723143)) (node (lf 12148170917) (lf 14362001492) (lf 12148170917) (lf 12148170917)) (node (lf 16644776136) (lf 747678908983590932) (lf 16644776136) (lf 16644776136)) (lf 1958079)) (node (node (lf 14429905047) (lf 14362001432) (lf 14429905047) (lf 14429905047)) (node (lf 16845856939) (lf 81370840555540) (lf 16845856939) (lf 16845856939)) (node (lf 1990819) (lf 972867685371740196) (lf 1990819) (lf 1990819)) (lf 3522863)) (node (node (lf 1269911) (lf 13825065004) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 1004403883919212594) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 8707755016679445807160) (lf 7584210991) (lf 7584210991)) (lf 3309933))) (node (node (node (lf 13355835527) (lf 1597524) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 927853686309896256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 6272640659568023879692) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980598971)) (node (node (lf 1225023081257508878) (lf 1080959575597105176) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 101717107859607) (lf 105013293342740) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 990873288056635412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162371)) (node (node (lf 6107389979) (lf 8855247889082935050268) (lf 6107389979) (lf 6107389979)) (node (lf 138551351525532) (lf 909817291058266148) (lf 138551351525532) (lf 138551351525532)) (node (lf 6912794663) (lf 8707628905994274553894) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 10805813393) (lf 13691633710) (lf 10805813393) (lf 10805813393)) (node (lf 1486237360290619402) (lf 972882535221231672) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129722695761) (lf 1062950674377801784) (lf 62129722695761) (lf 62129722695761)) (lf 3539321))) (node (node (node (lf 5033271307) (lf 79170474704912) (lf 5033271307) (lf 5033271307)) (node (lf 16174817425) (lf 113263120072776) (lf 16174817425) (lf 16174817425)) (node (lf 103367511432038939215151174) (lf 7305739392490930634764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16980599021)) (node (node (lf 12013723795) (lf 100061195714584) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 860285394758287372) (lf 4362543159) (lf 4362543159)) (node (lf 138553297944780) (lf 8117315080136474017828) (lf 138553297944780) (lf 138553297944780)) (lf 3178773)) (node (node (lf 10478164982626875818004) (lf 11677319212) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320480) (lf 1062939679261450276) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7181262891) (lf 972868785957175334) (lf 7181262891) (lf 7181262891)) (lf 3293515)) (node (node (lf 88255274414894044026257412) (lf 864790090139303988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058124478159274122) (lf 1062972120894373958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 129749620686928) (lf 16577880243) (lf 16577880243)) (lf 100066497314840)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 7046897701) (lf 864791189650931766) (lf 7046897701) (lf 7046897701)) (node (lf 999912930287337614) (lf 122609640210514) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712130803)) (node (node (lf 112709673787531) (lf 85764859985944) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061900174174208146) (lf 16913105020) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106505241) (lf 1062926485121990668) (lf 48934106505241) (lf 48934106505241)) (lf 2105591)) (node (node (lf 810733704834072708) (lf 1117002666804314136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 1004393986301149204) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 7748461263454904713252) (lf 1925349) (lf 1925349)) (lf 3424553)) (node (node (lf 778273) (lf 963880277192015916) (lf 778273) (lf 778273)) (node (lf 12027736550504451858438) (lf 891817740988891178) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132507057873101) (lf 8707854088174666743850) (lf 132507057873101) (lf 132507057873101)) (lf 3514795))) (node (node (node (lf 1351813) (lf 13690896419) (lf 1351813) (lf 1351813)) (node (lf 8633913991695749628042) (lf 138550679928886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 8707529812508821061644) (lf 50033618214931) (lf 50033618214931)) (lf 16712130745)) (node (node (lf 11745239183) (lf 13690568728) (lf 11745239183) (lf 11745239183)) (node (lf 1515701) (lf 16912449620) (lf 1515701) (lf 1515701)) (node (lf 104576584825608357357961242) (lf 801722102901522452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067569)) (node (node (lf 31338296188949) (lf 16643981336) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953542837) (lf 860278799299035172) (lf 12953542837) (lf 12953542837)) (node (lf 860261) (lf 7969939285930133831716) (lf 860261) (lf 860261)) (lf 3391797)) (node (node (lf 1237135) (lf 14362001452) (lf 1237135) (lf 1237135)) (node (lf 57729796874311) (lf 97863514972210) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194343) (lf 8707773031077955321912) (lf 16175194343) (lf 16175194343)) (lf 3408241))) (node (node (node (lf 13490069639) (lf 14631329882) (lf 13490069639) (lf 13490069639)) (node (lf 16040452267) (lf 12885590080) (lf 16040452267) (lf 16040452267)) (node (lf 5973385299) (lf 747674509326467084) (lf 5973385299) (lf 5973385299)) (lf 16846250171)) (node (node (lf 10805715085) (lf 864790088797028376) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418967) (lf 122608834625599) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605909) (lf 8707809040083765051412) (lf 68725718605909) (lf 68725718605909)) (lf 3318163)) (node (node (lf 14698127515) (lf 109961632350236) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 122606553006116) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 7969822193439333613606) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 303139) (lf 119858445107246) (lf 303139) (lf 303139)) (node (lf 120410416455883) (lf 101162049855544) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194349) (lf 8117540278809540624454) (lf 16175194349) (lf 16175194349)) (lf 3391869))) (node (node (node (lf 10403029131) (lf 98965710602256) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 117661166649416) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415303) (lf 828739304229896204) (lf 135804250415303) (lf 135804250415303)) (lf 2105597)) (node (node (lf 14161436819) (lf 1135007169977434136) (lf 14161436819) (lf 14161436819)) (node (lf 8120639543) (lf 1004411577950584844) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 7305676355290286866468) (lf 1826911) (lf 1826911)) (lf 3408153)) (node (node (lf 121506572230805) (lf 112162266054700) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559289) (lf 860285396503117862) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 7453313361573549899818) (lf 15906726059) (lf 15906726059)) (lf 3211601)) (node (node (lf 1026919682161262724) (lf 918844287226544180) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629901) (lf 1004423676739420234) (lf 130306960629901) (lf 130306960629901)) (lf 16980582643) (lf 1335320))))) (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 927840484922605620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129757137707148) (lf 115455096930384) (lf 129757137707148) (lf 129757137707148)) (lf 16711983285)) (node (node (lf 13624369291) (lf 13691387920) (lf 13624369291) (lf 13624369291)) (node (lf 92484965266054652776169490) (lf 9150666034429723279432) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116066455) (lf 8707754992490189996044) (lf 135804116066455) (lf 135804116066455)) (lf 2072797)) (node (node (lf 46732801155093) (lf 1116994970222805016) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 972854491702034444) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 8117333094534983532580) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 121506840682645) (lf 112162400288812) (lf 121506840682645) (lf 121506840682645)) (node (lf 178126521434116) (lf 1004413778718703654) (lf 178126521434116) (lf 178126521434116)) (node (lf 15772246187) (lf 8707755008982864412714) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (node (lf 32438747488267) (lf 918844287360761910) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523123217) (lf 1062968266563772504) (lf 44535523123217) (lf 44535523123217)) (lf 16577880247)) (node (node (lf 918813498284261508) (lf 112160655245336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 1117005965339295822) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426767385) (lf 738671708118220820) (lf 66526426767385) (lf 66526426767385)) (lf 2056431)) (node (node (lf 3691192343) (lf 131955086458904) (lf 3691192343) (lf 3691192343)) (node (lf 11584834533905444192282) (lf 1004411578487455764) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990887) (lf 891802891542118436) (lf 1990887) (lf 1990887)) (lf 3457325)) (node (node (lf 778263) (lf 113263388508204) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 1004418177033715754) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127590605) (lf 8707691962986127622194) (lf 139104127590605) (lf 139104127590605)) (lf 3178857))) (node (node (node (lf 4764917767) (lf 131955087138928) (lf 4764917767) (lf 4764917767)) (node (lf 1351139264859291684) (lf 113262180548666) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12470512453668838203410) (lf 7305649320498383061004) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 2056315)) (node (node (lf 13892706439) (lf 136347495268376) (lf 13892706439) (lf 13892706439)) (node (lf 1482901) (lf 131956025983066) (lf 1482901) (lf 1482901)) (node (lf 138003542139083) (lf 7748461254658811691028) (lf 138003542139083) (lf 138003542139083)) (lf 17249050873)) (node (node (lf 84628054252200188107210772) (lf 112160655376412) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980074653) (lf 1004400584444756004) (lf 16980074653) (lf 16980074653)) (node (lf 1941733) (lf 8707836070477622345764) (lf 1941733) (lf 1941733)) (lf 3391803)) (node (node (lf 8191210140627507527822) (lf 1117024657037197356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333810761) (lf 1004411580903374904) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911055) (lf 8117513249515194957880) (lf 16040911055) (lf 16040911055)) (lf 3252619))) (node (node (node (lf 13422870660) (lf 16913031292) (lf 13422870660) (lf 13422870660)) (node (lf 131403384971431) (lf 138551351017536) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241853525) (lf 7453250294686092181516) (lf 6241853525) (lf 6241853525)) (lf 1711438235534573676)) (node (node (lf 3422724115) (lf 12080021528) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 1004384090159480844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567303803656110108) (lf 6567788577942053109796) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3293453)) (node (node (lf 14698373275) (lf 1080949679992766492) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 990896932388569124) (lf 1564859) (lf 1564859)) (node (lf 7584161865) (lf 8707755006783841157158) (lf 7584161865) (lf 7584161865)) (lf 3342661)) (node (node (lf 1368227) (lf 918834391621746740) (lf 1368227) (lf 1368227)) (node (lf 129206375243915) (lf 1004418178912763974) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255332435) (lf 111057654382666) (lf 8255332435) (lf 8255332435)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1335340) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 117659824472116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523106831) (lf 120952655151184) (lf 44535523106831) (lf 44535523106831)) (lf 138555110080692)) (node (node (lf 15944059559947) (lf 113259361976336) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619602099) (lf 117661435084884) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 990868890010124300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056879)) (node (node (lf 83418980840614172431630340) (lf 1080969471201902616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120705081) (lf 122604942589964) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 801730898994544676) (lf 942181) (lf 942181)) (lf 3490079)) (node (node (lf 121506572181645) (lf 12482723884) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1004423674323501094) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 972870983906623530) (lf 68727060930605) (lf 68727060930605)) (lf 3539287))) (node (node (node (lf 2483134469) (lf 1116994973108994106) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649227) (lf 1117004869988712502) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513254010252492816) (lf 1062972122370768988) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 9150697582724241866934)) (node (node (lf 3154255887) (lf 1134992876326060056) (lf 3154255887) (lf 3154255887)) (node (lf 12148170917) (lf 136353267253326) (lf 12148170917) (lf 12148170917)) (node (lf 16644776150) (lf 738671709728833556) (lf 16644776150) (lf 16644776150)) (lf 2023647)) (node (node (lf 14429642899) (lf 1117005965339246616) (lf 14429642899) (lf 14429642899)) (node (lf 12550824091) (lf 1004418175557320724) (lf 12550824091) (lf 12550824091)) (node (lf 1925315) (lf 909817290051633188) (lf 1925315) (lf 1925315)) (lf 3408175)) (node (node (lf 1319063) (lf 1671212) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 93465468461098) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413930598604) (lf 891813886658396216) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178861))) (node (node (node (lf 1368199) (lf 117660831105108) (lf 1368199) (lf 1368199)) (node (lf 25841409253391) (lf 918844288031850560) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092909203) (lf 8117306059743079727116) (lf 133605092909203) (lf 133605092909203)) (lf 16980599027)) (node (node (lf 1224996691971784716) (lf 900815587817930776) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 138554572243056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 8707691946493453205524) (lf 138003407790235) (lf 138003407790235)) (lf 17249018049)) (node (node (lf 3959660571) (lf 918833290499489820) (lf 3959660571) (lf 3959660571)) (node (lf 16980025501) (lf 891817740586237988) (lf 16980025501) (lf 16980025501)) (node (lf 7986815079) (lf 6789167522324991524902) (lf 7986815079) (lf 7986815079)) (lf 3375425)) (node (node (lf 2214797329) (lf 100067235512366) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 101161445752888) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 972878681561825336) (lf 1974385) (lf 1974385)) (lf 3449251))) (node (node (node (lf 1006739467) (lf 1134986279256260624) (lf 1006739467) (lf 1006739467)) (node (lf 12953444497) (lf 1080976074177642568) (lf 12953444497) (lf 12953444497)) (node (lf 1761367) (lf 765688909446594572) (lf 1761367) (lf 1761367)) (lf 1711438235534458972)) (node (node (lf 10403094675) (lf 864791188308672536) (lf 10403094675) (lf 10403094675)) (node (lf 3825655861) (lf 860278797688422412) (lf 3825655861) (lf 3825655861)) (node (lf 121510733389981) (lf 747687703466000420) (lf 121510733389981) (lf 121510733389981)) (lf 3457297)) (node (node (lf 18143888187405) (lf 138548935098396) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047669792) (lf 90166933577764) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7449976939) (lf 91266445082662) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 3557138469) (lf 9150404814656219037748) (lf 3557138469) (lf 3557138469)) (node (lf 8043708269824413548682) (lf 108858631249990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990867) (lf 118754235842640) (lf 1990867) (lf 1990867)) (lf 10939924496)))) (node (node (node (node (lf 1138823) (lf 819754099167117364) (lf 1138823) (lf 1138823)) (node (lf 3825524773) (lf 138550545711156) (lf 3825524773) (lf 3825524773)) (node (lf 131405532717199) (lf 1004421478253002834) (lf 131405532717199) (lf 131405532717199)) (lf 8121147479)) (node (node (lf 9887652997286160605194) (lf 131951059927056) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 6863008549520194945170) (lf 14631403610) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882133) (lf 972854492306014220) (lf 66526426882133) (lf 66526426882133)) (lf 909407)) (node (node (lf 85771907383428) (lf 927851479636181016) (lf 85771907383428) (lf 85771907383428)) (node (lf 136901614297269) (lf 738671709124853780) (lf 136901614297269) (lf 136901614297269)) (node (lf 942187) (lf 7305739405685070168100) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 270363) (lf 1116998268757737516) (lf 270363) (lf 270363)) (node (lf 12027736550504854519879) (lf 1062972118746890278) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 13429788191944845590572) (lf 945849387216158762) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244381))) (node (node (node (lf 303109) (lf 1116999922857476160) (lf 303109) (lf 303109)) (node (lf 1053944579064422562) (lf 117659958689846) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618231379) (lf 6272559594774731063308) (lf 50033618231379) (lf 50033618231379)) (lf 13872528070710259417144)) (node (node (lf 5301985295) (lf 102258474057752) (lf 5301985295) (lf 5301985295)) (node (lf 12148170901) (lf 14630469716) (lf 12148170901) (lf 12148170901)) (node (lf 1794139) (lf 6789167512429386874900) (lf 1794139) (lf 1794139)) (lf 9445859000902036996286)) (node (node (lf 963870385950048390) (lf 14630469656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 122605479460884) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 990882084149657636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419)) (node (node (lf 1269903) (lf 117653516222508) (lf 1269903) (lf 1269903)) (node (lf 5436416071) (lf 1004411580500721714) (lf 5436416071) (lf 5436416071)) (node (lf 7449960527) (lf 909828285167910968) (lf 7449960527) (lf 7449960527)) (lf 3342701))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 13691781184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 6789149493632830849036) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16846315739)) (node (node (lf 1225023081257508876) (lf 1116988373152940056) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 135802102669463) (lf 105014367084580) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 81370840432660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3187075)) (node (node (lf 10537361555) (lf 9150422815860589019164) (lf 10537361555) (lf 10537361555)) (node (lf 138550948823196) (lf 1004413778584485924) (lf 138550948823196) (lf 138550948823196)) (node (lf 16040911047) (lf 7305739406784581795878) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 12953329821) (lf 113261375242286) (lf 12953329821) (lf 12953329821)) (node (lf 1486246156383641610) (lf 1004421476508172344) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 13577380161132323242088) (lf 972886377069412422) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3187075))) (node (node (node (lf 5033517067) (lf 9664036880) (lf 5033517067) (lf 5033517067)) (node (lf 12886327440) (lf 963880277192114248) (lf 12886327440) (lf 12886327440)) (node (lf 103367511432038939215052822) (lf 7453313345080875483148) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980599005)) (node (node (lf 14161207443) (lf 12214255640) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 1004400582834143244) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 747687705076613156) (lf 138553297944732) (lf 138553297944732)) (lf 3277077)) (node (node (lf 10478164982626875817996) (lf 819754091852234796) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581241) (lf 1062972118612672548) (lf 1581241) (lf 1581241)) (node (lf 16040960235) (lf 990883184466690086) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 98967120789636) (lf 105565196386356) (lf 98967120789636) (lf 98967120789636)) (node (lf 130306960629963) (lf 111057050402890) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846315731) (lf 8707836095766389784658) (lf 16846315731) (lf 16846315731)) (lf 102265520603160)))) (node (node (node (node (lf 1204363) (lf 837769597188259894) (lf 1204363) (lf 1204363)) (node (lf 162734700544036) (lf 105565330604086) (lf 162734700544036) (lf 162734700544036)) (node (lf 1071978770998050958) (lf 1062964968028889170) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130791)) (node (node (lf 112710479093899) (lf 810733698323546136) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 1117024662674407536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882073) (lf 6125057704176870785044) (lf 66526426882073) (lf 66526426882073)) (lf 2105583)) (node (node (lf 98966516703364) (lf 1135017065582231576) (lf 98966516703364) (lf 98966516703364)) (node (lf 1116998273120780468) (lf 1004396185324437524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990885) (lf 7969822192339821985828) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 221207) (lf 981894675969933356) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 1004411579963850794) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104127639757) (lf 1062942977796407338) (lf 139104127639757) (lf 139104127639757)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 1671203) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 9150666024534118629430) (lf 24741897609229) (lf 24741897609229)) (node (lf 63227757748243) (lf 6125057699778824273932) (lf 63227757748243) (lf 63227757748243)) (lf 17249018073)) (node (node (lf 13892722831) (lf 5637505048) (lf 13892722831) (lf 13892722831)) (node (lf 12416622757) (lf 119861129461846) (lf 12416622757) (lf 12416622757)) (node (lf 104576584825608357357895706) (lf 8707664924895688933396) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067521)) (node (node (lf 48930482233365) (lf 16912449560) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953542813) (lf 1004393987374891044) (lf 12953542813) (lf 12953542813)) (node (lf 7047258149) (lf 8117513238520078680100) (lf 7047258149) (lf 7047258149)) (lf 3359031)) (node (node (lf 1564823) (lf 14630469676) (lf 1564823) (lf 1564823)) (node (lf 57730333745223) (lf 122607492726834) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194319) (lf 972878680488017976) (lf 16175194319) (lf 16175194319)) (lf 3457393))) (node (node (node (lf 13490069637) (lf 16107462768) (lf 13490069637) (lf 13490069637)) (node (lf 11745419407) (lf 117660629778496) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369429) (lf 747674510937079820) (lf 48933972369429) (lf 48933972369429)) (lf 16846119099)) (node (node (lf 1187981) (lf 900818886352863256) (lf 1187981) (lf 1187981)) (node (lf 135801968320663) (lf 120959097626716) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294557) (lf 972858890352525332) (lf 51133398294557) (lf 51133398294557)) (lf 3457291)) (node (node (lf 12550627475) (lf 927853683893977116) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 945860936114782244) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 8117396146029278461990) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 319523) (lf 9150666020136072118318) (lf 319523) (lf 319523)) (node (lf 129206509478091) (lf 122607895380024) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248952557) (lf 972886378143219782) (lf 17248952557) (lf 17248952557)) (lf 3416479))) (node (node (node (lf 11476770955) (lf 105562780467216) (lf 11476770955) (lf 11476770955)) (node (lf 131954281660560) (lf 119860189937736) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441649815) (lf 8707691942095406694412) (lf 119311441649815) (lf 119311441649815)) (lf 17249050861)) (node (node (lf 7748434236364146507923) (lf 900822184887795736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1004413776973873164) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 7453250307880231714852) (lf 778331) (lf 778331)) (lf 3424537)) (node (node (lf 10537361549) (lf 98961684070444) (lf 10537361549) (lf 10537361549)) (node (lf 1630403) (lf 1004400584578973734) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 828755795293700138) (lf 16040943819) (lf 16040943819)) (lf 3244369)) (node (node (lf 1026919682161262724) (lf 109963242962996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129757137707210) (lf 111057654505546) (lf 129757137707210) (lf 129757137707210)) (lf 16712097973) (lf 1597464))))))
set_option maxRecDepth 524288 in
private def p26206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e60f48238846f07a411b44d18a0a13421fac38107e90fbe1c083ee87db0e041f6441d8a12107220dc50908351086284842085c70da417142e786d20b9a174c36905d111461c1845086770d9c19d421383ce084a10ac1e7042908ee0f4823a9c0b020c702429783d60a5a14dc1eb053511661c1845888a70e0c229420f83ce083a1d8c37f076112462838490891f141c247448d8a0e1232170c36905c10b961b482e4853f07ac14f429983d60a6214ec1eb053908f60f4823c87670dfc1d943af86fe0eba1d5c37f07550eb61bf83ac87e30e041f843f387020fca22bc38308ad122628384888917141c24544d98a0a136226ac50509a9134e28284d289af141426b4eb586fe3ad2746c3831d1939f60f48e7c9d83152c0214e218a0e3882722c1eb1c8938ce1b48e328deb0a2437a81108f9f064403546ff8f9e1bfa75fc5d51a353af662b8d630486353a75dce9d02211c763e7871c8f1b1e743c647418f9e1d0275cc25b010608e275bc59b0b4214da135c6b704d6071a75ac05b0abe0eca759c0c5018200a2758c529003a084222ac38308a93abe0f2803d1d1e146c0fd4ead82ca02e40e347078eb61c1a24bc4a5092e24d2755c5bd0b7614da3e6c7cf0f9923be18982fd061e23ba3fcc313061e1fe2754c04f1d4f00ec0304ea584b208da751c035021e3a76735838a88ab17ec22a4a2394463a7222ac0fd08a920de3648e491d1614da401c837061a200a750c3810b0e14da74fc03d009e0182511c30d05f6288a74ec8fb05ea244274dc0f308ad3a6600a801d00c13a5e7458e8e9d2b00ec08b8e9380320182748c507095d3a3e02782129d1b141428384509d1715742ac86b68513078c1444e89870603cc22a4e879d0e32a42308cac9d0f11b42328d3e9c931b247244e8587061152741c54903f53a0601d80669cff0b9c09880669cfb161c044823a91b32364116422983c201cc11449fb8b92171429b422d83c201cc11649ef9102256c04889988e3f090c38f49e3894e29f2475c49f093a2a0a46cce170dc10bce17988d911d6278c18889ee91d70bdc17f89fa91b30bcc47588d905f2237273dc6a50d36191273cc6bd0cd139de1b385ed0be20cea73ac0311ce139ce0f08077045939c62a0838c8e3f15042b981e100e600c4116871f07191d963cd876483ef01040fb4e6f8a8e1a143064e6d8d0e183a735c7670df31d3437c4e698a4a149c3304e678a3a147c33046158abe1852355c10902e9083635586a7041a09b2732c5b506c602bc12a42c98d7e0dca021c1e50592010a731c54107111bd639b86f49cc3395436386b69cbf0dfc28485070765397603b822a8e6f1f5c39b41fd935e163c54e4043808607f272dc0fd08b1396604083ee954711345514e578a0e16c40148157038d1cb63f3872c8e071f7c3814e558ca2193c29b40ab8afe1732054c0a9001e02aa108c1e70421394e04083f08c2b079c30a441f8a12032420f4e5181020fca727c04103f506961b082030b6a095c0d282ce9c9b19340aa83289c970d9c32e8e498b761ada723c50506ce197c35b4e458bf603f414d4e438bd614dc30f86108f5f14643d785969c830c3417d8a1a9c7f1554024839c9c7b021429585290a4a08f40af80288daf1b5c6e74e3b81be018271cc0f1007e063408a4e378caa1ada71ac7690eb91ebe3d787d70f3d38b60ee802f048a07d2715c03901be029a0c1c5730486164a0bcc0a502f2060c0e34e298712165c713c7610f631f1c3d847878b9e09ea06ec18901ba029236ec5230a3a08e236bc6dd1c5a1b5c2a58d1f006e07742a38dd10a72148c290851b17aa2f5c71381f5054208646ae804f0f0e084c1088d8104be38d466482a71b460b64715802901f238a40e34e2b8ae614e4291851f002200e414e8c7b064a01cc11683890e3f38ac38f4e358a46148401d802901da38a607180609c4f1b5c2a58d1f0a8e3744291851d0482360411c8259043235723c3c5230a36086471446d78a96347c01b85391c6a152c68f85471ba2389c036801703ba148c28d875d0dae1c7c10c8d5d0422096412687871b011b7638b86dd0eca152c68f80370a7238d671883889c6718b409a82e49c6336fc717c3c31b9d38b61e18dbe8edf1dbc715c7d70eb938a66ae82590421389e12082451b0201fc63d4e218c5a04d424646ed8cd203543ee87df0dd91bde3dc86f68fa71dbc3eb86e0823f1c043ce87d28233194c26a406b823e004408c406980d600340344599870238822cac5990a1a1652712c0ed0229388e2b885969c43161c04483f09c3f01fc12c823881db03bc07681c6883f172c20f4e0183d60adc7004e1d8006385270dc509083d3846708871e9c331f5c3b747698dae1da270bc7d70e3d1dae3b587708f530ddc19147878ae608aa36dc6db0f0d0006000855107351b6636c87a88ed71b643b54e158ae20f5a709c7750e4138463eb87ae9c1f07940fb4e0d81e204723bac6dd0ee907ee0f281fa8e371f5c38d41ff83ca07fa705c0f302391bbe3e086ee8b6304bc09980288b5b16c428e85ac9c1304c409680289c0f194c0ae84d48c2b016c109437586ba0dd2307c6150a3e183a179ce071c120c2c17988ee9c13381c51182f11221381e18282ed060623ea702c1e704ca08d2701c46708c23712700c0f10be20a6a6ffc425151537f622e846719b1) (q (ReplayFast.packedGroup 6 0x149400b82149ca315ec7284f8780a2019a59ec551072d25de4bb82bd16793e1602883b09ef701d404c4b9183260d525c0c19306ce0d943438354967b2e047bd8b3d043a2e427bec36b06ca3df27c1c5ef0c153e0607e85fb053d2de65bc80949eff152c0fd4f7d81be09da7bdc2c512ed3de611b82350a3a003c0fd4f77932e0bf44c24f75932e0bdc4c64f6f86ce0dac7794b95831a0d425bec07301312de637287149637190c18f4aef86ce0d941a949e188f23a224e5c5e901d611124bbc9771eda2df24bbc7df167a0da41b28f6f06d20dac58d89cb06ce27843ef8b3d12ee088c5bc8237046a15f403f8b95048a2bba58dc36906ca0c7458d4f738d0a0d4a58dcb1b06ca2e0417a82fb11b93dc61b4836506392c6e7b68b7d06d20d9458d8b3d1edf0a8c7b74b1b9eda2df41b483651d822c6c1528f6f863a2e027b6c36706d23dae2f882989ed30da41b58f67809e083a7b2c35f0c961e7a7b1c73f0e9d3d863628edd83a63b72441ca8114ea10a44414efb889e12422fcc5f91df53d7e0da84d89ebb059c32f84d4817702e405d8028859f3ab41b9412b8c3604ac1674ef584463bd27adc54507153d66704802905220b927abc4e109be2af24f1c2ff024e186416741fd83fa2a62475c49f094a2ad224dc8eb127a246424d893491d723ac4f18ac29eab04d42484f538c2e18e207dc0fb01ee071a7a8c03b022d3d3e0e886bf06060dca7a6c36702b6071a1f1c15d07c6135a789c2390b863c4a44ccacd113210a45574f4b8b9603242104ecd81863b327a4c18501d93d1e3a387509e8b01fc347c57d0471095611182490e461c9c396875504aa1a3c1ba4f438be21842355c15109be1aaa7a0c03901491b7e36f86ff02853ce679c8161052d3cfe2a3860c9e73391479c82989e7b161411d4f3b8c9219aa79cc5f909a93cde09682e09e6b03c414b47a3826a123a3a1c7430f453cae1118e651e560caa799c3dd1e5d3cc60b081c69e5f1a6c34f84d71e5b06dc70d41778e0e05da795c7470e5d3ca638386689e4f00fc05244bd82a212f2792c1b709ad3c8e0188389012a3c8637487669e3f1b643af4f1d81da046a78dc03b144600a278cca2300c13c5e37f8f158ea60dca789c5871c353b3e3298ece9e2316942f04f0f8076046a786c51d0a5a1842785ce0f03f2003c36e4f09873e0f2a783c37502ee1c143ab41599dd20e2a0abc15702b200a2782c12702953c0e2f78e889e03071c16c826c9dff165c37487b69dfb189435b4efb8bea1ada77cc5b904a93bde356826c9deb053c325832a9de715f411b4ef18d7e3bbe1ba866b1ddb1e943a84eeb82ba3b3a774c7190ecd3b9e39686ea9dcb0dcc380814a9dc738241734ee18cbe136276fc105028d3b761ba8ead01a51c1e38387e298d309146344c6b98d609146cc4edb9afe08746c94ed9809e08420cbc19706553b5e094814a8dfb1afc1ba41458dfa051276ac54903f13b4e0ae84d69da3157c1d844bf82a2138432484be9d9f0f7426b4ecd87c2022a765c3dd083d06863dd872d0e8a068412a4ec982ce197c26b4ec7820a05d2762c1cd0d8a0dd2761c5c10bc13ab637887569d4b002c3ae46fd8e061bf2380c7010ead06860d0832a9d2f0ddc1ac46f38b72095a2edc0d50de6176a73fc6db0ec5397605081949c93101c20183dd09ed387e04180891c35288e025804d038d23be0d587a0906f034c2ec86f38de61f12401c5bf08411fe601c80a50fdb005c03047eb8b1e32c23f4c20319d11f9e2df85e08fcb0e7c24747df807a383a3eec0fd0bf60a723ecc1e7106d09ae1b5826a82f300fc0bc47d786d239fa3e3c1e71d2d1f062828eac8ca3194472447bf8ff2200a3cec1e71d491e6e4778a2285930d7416447938aea397206ec03901b91d6e0f48e1e850f078c143425586c60952115c1e104550b3e1b082ce840f077c103425786c6095a128c36304a1094e1b1825283eb07740fa428d83c60a32145c1e305150dce1ae837286e30d741b8436f86ba0dba25fc4ff097d1c263ad87088eb31d6c3ac47438eb61d0a39ac75b0e691cae3ad872a8de71d6c37941ab8f3a06aa382c79d0e091d363ce87928de31e7437847018f3a1c0238cc74d0e311ba63a686e88e771d3439d47818f361e02373c79b0dcd1e263cd878880f31f0403c47b98f821efa3bbc7c10eed1cce3e087328e4f1f0439347a58fbe1f723a3c7df0e8d1cf63ef873c8e4b1f7c392479f8fce1e7a36ac7e70da91e2e3f3878a8e8b1f9c3a2473f8fce1cfa3ccc7b90f311e5e3e387968eff1f1c3bf47738f8e1dca372c7c70dc91e463ec87908efb1f643be47118fae1c42005c7d700151e0e3eb87828d331fa434c47a38fda1a623d0c7eb0d311e7e3f286988a331e8428c47118f3e1462387c7a50a311c363d1851883571c3c0d5470b8e1a06aa384c71103551b7e38581aa8dab1c240d540798dbe01e2005c6d500153ae620383f2864f0d7c193432986be0ca2195c35f065512f627f84bc88eb140423a44778a0211da208c503082137f62358dfc9d4307a475c41198a0a0462747c1e71d1d3a6e0f48ea09ce70e0c74d41f783ca07da106c5751ce50316062820c9cb30e0472c4e5b8bf6396a728c3811ca138b62a18e2c9c9b0d7c7264e538702394a703c4f11c0d09b61b5826c83f307940fc44238a12108a11ac1e90469) (ReplayFast.packedGroup 6 0x2efe0468400976315f42d44b719d1a02345fc8bfd08c21004549476b8ee61b943b54b3796522ccc7468b2f0972141455b8e8d08c22cba587c505137d2c1629f802f03e92b8625c873a93d31b642b5476b8f621daa428c54d1cbe2fb2078c5f101e20adc14e476b80ea15c470e83d90ed609147608b608ed701d43b547798a8a2c122dbc3f71f850e4e5be8f211ce102d67468c1d0a0a02d47e38461166e30ac3438fcc816b02d41c98035006e3f5459b40b58a7215042a28c3316e23f240e086af17be16dc5df82e50ef20b1405a4779854a010c59b40b597be02d417d89e88b6f17c415a8f96872716dc7f88a7b07160e4c3ae455587f239621e8c0490aaa0e6a1c9c5071d1a30742828509156e2ad45528851087a10ec1c983c917e10e4e2828509072a0e4c005871100da0f442b683f5180116de7f8838b0ece1ba43ae8e8d183a02d457086b3038a141c27e85050a12309455b8ab5154a2144094843d087611c40598bf11d6a3d3c59b813f1fae14942a68711079e16dc60084111fd60fd43bc8bb104da01b4040870913b22c3c0a8822501313d3e35786a10a0e02d461288eb157619142848aa51d1a3074428875d0a0a2adc55a843d016611c43b18799058201ac0b58f4f0cc613ac61584f315253d3e1608a0b016a01ac284850717e23ad45528505156e3a3460e86b3038a2af40c88c2b097230047f5826d13b216e420887790eb23d3c1bb8a5c9fe3141c1da8ff1095a30927fbc24316f93fd628e823a9fe7014472f4ff19fc60ee45f84fa58a363e9227ac5050d060ff427a4fef871a3ba45824fd78a0e14246128b0b1fad3fb616386129fd714142848fe98112161c1fa4fe78be20a727f2c68709ed3f7633184f69f83005c05240b59f8202d47ee8c1c816b03cc05a4fdd9fba10dc4984fe38a0e14241da8fbe816b2cdc7e38930816702cc05a800a9fc3141c2828e5a9fbf0cb41a84fdd8a0a24da7edc8a9126e138449f4fd98be2184a7ebc47117e13be605b8ef89fab3b045b84fd387923efa3c8c7910ebd3f2e2838a949f8f11947468c1c9f83141c49a4eed9dda19a2087cfd3021e2c3c28385091d822bb410c8af1009e3ad401d83cb00cd043e5738b0f1fa62c2423586a10d5e043c32282bd006a3f0429e838b0ece1be47eb86851f962bb410c8af106ee0d640b58111054e2bdc168831c821f2b9c0878fc715f60af450a8e6f1f9617c457682a715ed043e57380351f8214f4584846b07161d9c37c863515f60af45848ae71fae043c73785f115ee0a9c7ea410f8a0e043c24f8a0e9fa73f4c5874fd78a0e141407280e901ce2c0c57b85fb08b103ce283850501e53a362f78e8c81e703cc2294fd59daa2bb272dc3831cb53f4e7e38afb1fa30ddc7e7c2bd0c860c8a7e6c19109ed3f2e2a48fc9857207e27e3c21d15da3f1601e8e8295fb2bf475a8af0808715240214fc38a0a14242bd83ec9f83141c28483b507762bf47dfc05107593bbe35f86491ddd3ebe2b885411f5d3b4602d8ed09f7b1b343224e378d9238da7ddc0fb1d093ee6192823a9c3b01d470e4fb78a2e111a7dac52d04751e267ae83f48e731e2439c4f738d5a17821cec445000e0e7221ac43509b63dca7bec65309a13dce2688f7189722a427b6c57d0b5d3d5612c868e9e8715ec1f84f078472385629282109c17161c1f94b9580ea02525c8c4f502ba13ea5c0c4f509f62dce0ae84d896cf15c45b1c5d50b252d7e196829c96b301d470a4b4f85a2084a5a2c62d1ea92c2e02883b2960b00dc0fa4ae5856e3d0a4e6c36706ca0af47b9407980f225dc7be8ae5139a085c57c49cd939a11b42358b0b162a2c1257ac2bd0c1d27367b68af5054e25dc1b4836b057a27a410189cc962b0af43218e6c95d307343618f0695af0734783473b81d617a4223470f8a8e184a37bc7590fa91bd6145873b0e1d0a1e36186390faa1d641b942278d860dca03ccf6d00f22d2c15e8f7082a7054c088407995d201e4113836706ca0a1c58a846d17210a1e1b38365031a0d52113c287058e089a287c03f01e6045a143c50f16be0d9c1b2828716ce064c1a8428788da2c5401f82868a1f11843438b66881f14741adc52d0c150a1e0c68e0a844f2c542368b8116cd01e65a28977059a2ba403c850f0a822dcc14382a5044e2c52143c36706ca1a141a98355058e05ac58a80e7006a1bd203ccb4512ee0b34574836900f22c5411382c713d1089e1b3836505422e5203ccb4515d2039c01a82a501be01e408781538dee1d8c1c64079854a00d40738977059a2ba456b813d028204e45b1803902a6018c5ac83c9169e012403c415395ae01140288b4f16b201e64bb855503be0d6c1db838b0eba1da438d873700160e6c103828702a6102c207822700f21c2a7b6c2b31ed92e465c88b669f67004400f80a69f6315cc2c94faf871a389c2c94e518a3e14b42d74e2387f6394270ec4b907b11dae04c84e11c4500062058e1d0ed600027d6c76b07ad3eae2f78e849f5303a40874fa785fe0c444c24fa58a4a16ba7c4c2371f1208d27d1c53d0a8a2db24bbcf6912ed3e8628d85250b553e7e08f81469f3b151c341860a9f3713042284f99801a006408d4f978d0a184a7cac07301293e4e1b3836b1f23161c044823c8f1b1e343d04f8f8ae61c427c5cf8b15293e362ba83d69f172a6c24f89249f13))) (q (ReplayFast.packedGroup 6 0x2e1408e8ae7163a2b82059c54d0aa6154405982a11fe61114168450b9fe6142a222c5530aa202cc150854d170a11143ef8a8e888b0a9c154813d088a2cca09ec5070a1204f2168c11d15ce2e9457042b585960b445db80e7051102ce2a88553056a1aa45d980b28a172e14222c04f169d0ad615a8a0b057a02ca15ac5510aa63a3422e81388167154c2a88b3301662bcc5fc413d976e3ad45bf40b3816615442a986a91666050435786a10c8a18d449e41398a0e14245c58eb517cd02ce610855117fa21442a98b331fc215443b58be708ca00d40748add0926153c28585130a2a13f441e83b507163a8c3ae8767027a04e43c186f9088e1114088847702a21e3c38480b3140e0ad45fc4a078a12281a612c54b056a07e2610c5530aa21dac5c281c10d5e0b942a68e8e97fb154c2a88b331d822fe610e8a8e978f0b445b8c37706392cce2838509178e3ad45c14afd81e62e2a570c5070a122bf2547c5070a122a3a27acae715e6047405a850501e62ccc5b08aed1c4613d45ab8b6b0a7a11841c2875d0f062b845b88b4697db01fc11c42b7856e38e25b8cae7056e2dc25e0c5471f2d2ece3218e909757141c2848fbe96672ccc573811d021e0a845d2c18d00d52cce573811d016a14140878e23043a086427a8b33163a03cc2828b8b17062e1c16084b914212cee2308f7096672e3c58ec0df1d512b9e579811d016a2b9c58c8219163a2cb60278b27807238ea58fc2d105312bfe282850901020fd2579c041023a3b0457347af95e63fac57f471583c214ec7c746f58606146678b8146851b301425c8c20808301047bf422d81d617a437a411d8a0a1424146811d045a15ec1fa800f0a3200c428285090af60fd400b806d001e02d45f887670dd230bc049816b0a0a14242bd83f50dcb007c00781168133026461289c10e2a16944e245199d062c62116c28d016a08b43d785191fd62c7c29d8031164e1b941c44519816a08b43d7828d1fd62c7c08e8b191666152c2b9824310a214ec0188b270a3238a42f18663058a184a3d7c22d023a0a3476080b51fd62d0c3d78b6b0ae6090c039853b006203cc5b084611cea1c7c3ae87670ec20c943c186e90f6203c404c8597168e138439d49e989c22ada3d7cfeb0f5e2d0a2c6c58d0ad51ebe018853b165a1b962b9824300e600c45fc46e39e3e0e2228cc0310ae6090c0f085190e221ebc372875d16fa138c73a422d823a2cec7608b76823b0a3405a811d0dc627a459d8ba5045a03cc6104ba58a0e14242a9855117d908b6282850903ba14fc7f58b25174a08b42b683f5003e003c0178219172e3aa40668c2b1f292e967f58b25005e1b8410c8b971d5203347ca422d9c2e1c4411685e9064a03c45e04b279fc60eec59349e98dc60a3408e8feb164a02d435986a10bc200bc29f8b2d0ae601cc017853f0eba1d9c3b08e170dd21ec41158f9516c60934066821d17a20ddc13f47158a0a13844df46e3851a3fac08e8b1f1fd62c945d980b513d21c545d586e30d661a842f08ba50baa2ff42ca87b70e3238b4619c2a100d52ff628284e1158d1c5605a8feb043a2ff45cd46e3805e14fc7f585050a121b8c38b87150dce1ec404c806d07ea15b461946e39c5a087415086e3173530ce7f58c3293d33fac4f4821d173530ce5b18ba493d305ac7f582bb0dc70ddc017853f0a0e142410c8b7b00763ad4027843d00c20c8c5cf83b5019a18c42a8809b174a1b8c2ea89e8964b091411f8bb2823b00bc05a853f051a3fac28285090af60fd4007806d002e2c9411f8b1f165a1d9c374811d02d6024c617c0cd00c12dc62a386851fb1047605a85050a1215ec1fa801f001e30bc5b8811c985f1414284857b07ea007c00782bb02392c9601780b50a7e2c943b38b2c964b141414685090af60fd400f806d001e3f0c01780b50dd21c6404c8095160a05ac066821d05422c941bb82810b4a0d62592c11d164930ae3738717160a0a8408d4c258a12307621489b49833102c1e84c01871a3c8404c4bf98a0a2fe21e7c9e90ebd0a361e78beb05192ff60c882bb00d52fe63b387610dd21ec404c859702d63f725f8c53d16592fb65fa8eb5172d2fae0c885051fc92e9e2018a9880030ef40004b7183821abc10e821917362e0c158804f04b20b941074b378afa08ea596c38916430eec1e283c317ca1dac6064a8f8aa6154459f8eb516a50a3605a8b2910a201d4547853d00620eec1c4875d0ed21cdc70c8b2d08160e6c1e883d7000e011458e85170ada15d458f82590f3a083c19282cb051a0cb45904a91807a0a041a48e0e951f2c9c05a8a91151e2cea548c5090a0e3ad458e82191f8a2c62547c0b5011a1acc350858b0bc22cb420185d515312a2604889b490a3141c28485530aa22c7475a8b26907b141c256451188162a2a1cec5170a220e723b5c5070a123f4a354c5070a122e3475a8bea887b00ec21ac04f00cd0f3e04680b5166e2dc421a8401006202d429e8e8d183201d428385050a121aa45478a91151220f41c6843b087a0f3c3ae800b0e2201141ca88508d533a3460c86a90a0e14144d6843713551aa67608b6b048a08fc6178bab0a8e2fb221acb7100ea3a343548bbf0a7a00c421a8a9318120f0c1c487670ec21ba43b58c210a8e2f7c04c8ec116c208fc5d38bed8d0a3db25efc50509be2a5a21ac4610869) (q (ReplayFast.packedGroup 6 0x3366189890e985f015c1094b5f85662d7a615c1d11dc92e7e03e8b9e98431f741744c17809a12423e2c58f14e51cae39587c497fb059c19d4bf980b608424f1c6c303a2278a5fac16702ba0d5a5f3c05908fe0ec25f2c32f05392f6611c8bc7801e005c0334bb7801a3f025d5c32d07392e9624f89bc973f05fc0524b978772349a4f1c9e31ec60dca5c9c2f9116911de199823a87230e4423b4949803e029204dc1071291025e04d8003012d0fe61fc8e5284cf099c2e64b8f81ea0a6a5c6c051075d2e2e73e840296c73a347dd45438afe3ae228ac5430a291f1e29d8b628ba33da43e34497892e1742222c54508892e2606f8f408273151c09c4b8786ce38da5c2c03107192cce2a28b3295bb090c56e4b838c4a3bea1f1c4ef07c52dfe0e686fc96f713b47674b6789de3baa3c9c1e10f252d3e05f8802967f141470342b7856e2e4a599c03707112c760f581e915fb0d4c579c35915e3056c19d4ae18a8a11b42224add80e62b662b9822a87e713041f94ac387c2030c20e489780a20f2474047a38c5a1e8a441c89711052a3e0ae84d48897195c2254a7780b20eb2503c1b5035e0652225c15d089613bc26a4897912e109c2158aac912f223c2128896930715fc1fa48ef8aae0eba434c055038d21464438427151520f6443842b15311ea608d81948f3b0eec1e18d268f1f25dc10c821717b51c4e2fc829c8e13142405f81c68d5307440a3460d839a074c0e888688bcf140456145e5886e137c66c45d1927a1264561454f8b8614da222c0371fdd0e7603f823a81ff1414798404781fe011c019838f07962b9c21e82b681ff0b44023803307760e3c1e58a7a813317c4306404789ea011c10e80ff073a00cc1dd853d15da047401682d101d20e2c3b386f90132042c1838110813314140b58fe50131077607485e9054a3a8c17d828881332bb40b88b6a808f2ecc02384f51699011e1ce8afb023a00b401983bb0a7a0b441c587610f621d7c36c87670e321ba43ae8e1701fe03a456c82b7016613f40ee804f01322f847168245054e2ed42228b9b0e2a15cc039871f1f2a2df42f285e70b2608ac005814f02de174c2e880af008e23ba222c259065a10ee76c8525046d026608e802d0166070435785470d0a10ec2d485af0b9e15ac5e8863101322e6c12c879d041e0cb41724099847e01cc7ca81f501320a847368bd888770774292857b0afa08445e58b9b049a08fc3c9413d8a8e15f409c40ff9d1a03fc10e813c877f0af43d4439d965a0ade15b8b8d073a2bcc59f8bb3043a2e0a1cec2d100660eec2a7853d07161d9c37c86a90a0a0efc1ce8110877f0b4401983bb0a9e14f41c586a90ece1be4282843b02160e760b5839d077e13dc5c7443b856e2e347488643060e2e0a1dfc39d0d0e2e3a1cec2d115260b4401983bb0a9e14f41c5875d0f0638647468b8b0d520e745c384b9088e145c21d83d2873b0b447468b8b0a9e00cc1dd853d07161d7470c87830ece1be4374839d0ec21ec43af86d901663fac1fd8aff16f62e245cb856d0a3a14b438a85d50b2217a42b5866316fe18c4159860c873b136c35485050a122bc40b8811105420e742a383bf170e3fac2bd8b7b07ea2df4007823f03fe2cfa1dfc4b91f6e38721cecaf1172e10147f58ff716f50ade01983bf016614f42a78445023a2bcc5738af1167e077457e847108ba0e2c3ae87690f060e7438885e9056e2dfa222c44500660efc28382d11d1a2e2c2388a768d53141c28280e901ce2e2c72d8b7e8a9f00d401b8af3167d1116019838f09260f2a21dc40b17110b4674682d108d6119460b8bb3043a2f4a168c4651d1a04f627a8b6081ff2ecc5e9403381fe2f94019844515c100ce07f8b8509ea2d4c21d86b30d420474168803317ea17841228983054e0aa409e8bc7166500ce16880330a4e146c7cb42d181fe13d45a982bd05a113d616287de888b03fc222443b81fe00cc292851b0b9e17545fa81398d0a16a207fc5070a123ad45c480ff167e00f409c85d51d062e5a09cc5090a0e3ad407f8b3f0ed61aa427a8ae708d62eac1da853d006a0e2c3af86d90066146c059856b0c6a3f2459940ff9d1a14242838eb50ed61aa427a8ae708d62eac1da853d006a0e2c3af8b890efa00cc292851b01fe033409c8b970baa10ca09cc0cd0d0a16a42e7843281ff13d457381390a12141c75a80b30ed61aa42358bab076a14f401a838b0ebe1b645c487610f621d7402880330a5614a429385250a3603fc570843b1fd62e1c28a8b970d0a16a42e7856b0c6218d430682bd166514561228b6688771acc0e2826d043a2ccc1bb827681ff077470c853d01662bfc5c380ff16f615d403b871107b210ec25c8fcb171e0ff45cb824116cd03fe01c81c1037601fc014823b065a03fa27ac5090a0e3ad45d58b89076a1dac35480330a4a0404079811d15e613d409c8ae1167e2e5c22e8aff006e17545c38faf04822dec03f80df0a270634793450b807a07ea019cff3006604f42858c2516a5142e019813d0a160b4610e8b3280673fcc5c2804f03821abc141803305ca084a145c73703c61c44145856d1f7100ce7f98b851d1e3b640198b53057f0afc3ef42b58072037c032403385a200cc153853f049a2e142228ae104b22e7c11f807303ea1c4c70b87370456145c15a444580722e140278e3a85a3) (ReplayFast.packedGroup 6 0x373c63d8dd10a7617540188de507863604537825d1f5d211e475884714b123ae17a830f145d211e17e8a1a908b1efc15e82c50696177480786051f8a1ab4422879b1c6e126c3da48459f8a18142508fa68f7f0b1447547b58f6a087410d8cf28f6b351410b8d748c132e9446142c5857a18141a587b50f361efc162805d0d5a18244228e371c66388409a901b05263dd2422c6ad033e0f2c30485571616172c7b1854e9017155c29b47b580be211c34282bd01be01741da8663019a40644a387b504ba31aa3dac80b0a7621142ea87b50b2215cc67d880d8432353a3dac7b50eca20324a3cd251ac608646ea42c5857a181402e834b0d5a4064162879b0f7e067c17182930c1240bc7558278909321246ca8a5890930c3c189890a9017150440545199b82356c10c8d1a858b0b1428c48478c1207ea422cc791dfe35fa405cc7d1dfe360a3fdc2431afd146606f86850a32180634384068a331804342860900ba037c80c8493057a18141da834b10160d3c2e08faf0b9e1fec3318519189a150440687610f6216442b98c631063091467d480d87122ccc0188c44901709e468288451062203440589fa8ff716f42dd86ad0ff520c641889b68a3326cc4a388bd1322261c28c89a8906331342ea88468ff7067c17182e70526048429b87fb1092381c418502f8d5a1e6c3df819f05c60a4c4fd4fa79a3e357410c8dce9ba731e46bf823f1a3533d610d821d19e9357e6af8dd3043234826cac30d1251324e008801900cd26de4db8d95192608fc69d4847908e090c1228d08908f3e9c1208c6e908b211c42289fa9b3f35346cf8c9c913b22747104dd9878a0ee46ec502d8026006c033502b80a223ba814c3b9078a0f046ec4dff9bfe2a62813c14b204b1c041b750238aae104c5c64c99809e406a3cbc7970ec12aee55d8c9898d331a46265021861e24f26cac9b71b29156650f82fb1219099e2ac826698d333ec1218c44936f26dc1208c68936f31241218d00917f266c45f849d136d36664c882f5130d051e08281469a0b097413c4c4d9a4a31fc11f8d8495772aec6828243189932666cc8c99047e351a475c6050969125e24b88ea9f1b01dc7c641598ef2151401b81589d4703a42328ea29dd31de47748b32a03f150429e8d4ca03b11946a0501b8ab2084280cc55904c2084280bc48509b1405653e84991231404e527830d1229404619082ad12a9403e130834b04f140362b48567153d3fe624b88529f4f31442ea8c489b3f08fc6cf4c6b8b023e9a55dc24118d523ae4758aba9dff00c46f24ea98bf63fe26f2c573048601cc77f8094915322a46f24b939d522e4c463500b9baa09146915009878636ba7dbc7490e663be228cc1050a3138ee0e887fc94c7294471d8a6289433edc48c8931094224f2475c8eb1261401e247849aa00b28ec17b893aa007088c129500187ba107223ac61708e93ffe2b185d6915307440e688a88e0f192c0a7866b8e0e19aa7fecacd155e10945414da39992347c1538da29ff71f745a24ec789c63b1a7f8c6c31fe13d4e37b8f5290e307440e488709ff303f422b40638072018a7dbcfb7094e129453d4e6d8d4e1ab47364ff18d76299a7f7c919084a24aa362c6c506e53f8e25a86d69fc32b3449d8fdd893e2b027ecc5570765186e280861a9faf17c414d4fd5817e10727e9c6c314c52f965f28d4485e70bcc36b4fcd8f46126a7e5c55707551cf639e87509d033a044924de5921a07244ac4b3b9bca37ac59d8dec9f9315fc1f8407d80fa01ec0e34fc7801a003c0654fc381f20cbc14b4fc18b0208e27ddc085038d3ee6454810911cd3ede55d84a31505227609a889d05d13ebe2dd8fa7868a08da7c7c6c306223e3a79dc311094a3cea7cfc64914953e5e2c082369f1f041426f81469dbf072476f4f758b8a17243568383113a27ec0f382e89ee32c2c1e54f6385263cc27a7c5270a5a17320a3c1c9028e0dca28cc1d10d86049c28c4f3b820a074427182c9028f1d4c3ab86ff0e0a051a77dc30314291f6635a86a70d661ab475587d903d207ac77d4f3185ca0b8c09882109df73bec1744e9193863a444dc422d83c608b277dc1b506753bae2bb85a8833f079c0f582e2828f067c0a3454f8b8e153a66ec45d19b93b9617b851893773b944d288c7094626ea772cee5094e12944cd4ee59176128445f4ecf87060dfc2444ea99f4e3dd244ec1eb070617ec29b4811901e204429b409b813622cc45f810911393a4625288c299bf123c66f84889d07020c11c4dd79bde0eec6eb4e8194da129c54d4e6d89b206d424847078e0e05d2615c1291855397e09a87c09b5f37041dd8dae941b283418883051165283645c830b12f1186e325861a89e313c4769497f9f3e18e24b3c32d046d0a3e1478e3292ab04d4174494592ce25144aa4967820604145064945820e259a04dc97f013625124bfc103020a25fa3a1c34106960a7230dc3610c361d0c0954e5b8f3a34e266fc12f08ad334666883bb19bd135e26b84d102c23a12354c7010d511f2e3d287ca9cb300dc1c64e5381da04da71dc42514b538e607c81c6823f052c08f86389c6f04d41734e298032018a711cd9f0776361a6d5cc9d0776321a5d2cba513852f9666f82a71b55066607c8be482a305440bb8f3a829b040c0a14149829a06640a4419f833e05d2703c6c31855)))) (q (q (ReplayFast.packedGroup 6 0x6f40db86930346067434886ad0d4e106424781a509561e14536891916ce2dec4ae83db150906963568145037a1064248844d0bde0e0c20b8ee1018e030c0db8f9d034a2dec56d80290072100a0d2c6ad028a06f420c848f02c3124c34a819d034e1a443e441458d2a06740d38691028a124c0d2816109560e7c20e83dd0f93249454d83a98626047a0b0c1a5028a1f2423c847d02c2386c1ee8a6d09fa0f0c60d8ae308c21adc2638c2882c3051425a81a50d4e05143e48479082613640b0816509a22dcc2df83a906fe1a4c0d1819d0d222c1c2768ba90ffb21943fe83db100d2ea61bf80290072100c2a38eea96ab181c1ab4b07908240fc27d47c9883a10841ee87c914d92b6e29185350c15277617f811e90170414189897e88930acc71943db89c63ca476341a587b6069470d841d073e16fc2e184ff10b629fc563880b0856151c54b889508060ffc0508fe4834b0514249869509fe06740d38691089212ac0d28ac9126e3aa483a811e8893051427f844908f21e1453f48038b8e0e9c21047c988261e161e18bee8ee705f408b4449828a0f6c25a838109fe190c49b885b14fe112421083a7152e0f7c29b860714220c1c39fc3c317b9112653f885b0702104c2a78b450c0e305c51c82f114210f6e0a2869509fe13f434885f10bde0f6c0d28a7f096a17fc3218a111c6624dc51c82f115b62f745eb83bd08262f120d2c49309560e7c49b8ac91e96200c5a289dd158e28e417f86390f921cb439f81a487b713fc20f841d073e29fc1e9c5ef0be2178c1e184ff0a022ffc5de8c1b01d611243c2877307a60f6c1ea8c31175e3d14586414589fe14040a28c230b86172c5aa85e30be217bc841839f082629fc49b84a317f630545dd80eb08921e143b983db07aa2ea45f68b0696ab1ab47678cdf08262fa42a7854b0a8e1dc45aa4c23828a13fc210839f18071fbc53f4be989fe216a5aacc2708d6117459c8e73183d1dfe1c085470efd05160a28e1b08420f741cf850e8e132f5c2f785eb037e1232287c7ef14d9051638481450a1e0f742098be9079629b20a2c7090bde1ab476785c30b8e051429b450f8a96143c3b8c7ef0ee20f4c5ff8b551073175481947ef8786308a3b8ce190eba1dc43be905116662dba287c5470a72300c6138c31078611ac2339063167230b42878b108e131ab47af9082828b1a9c0a281b510820f7480b841c828b16fc35a86a70d5a123c24687e50826210441c885f08561fbc0a28709098a037c200414596ce201c0d68b7b0ffa21942518144972b1a7c34e8b94a073149c29583a7207142260b08028a10f163c4da50398a9e106c21083e9037a40e429b4be987820edc5f44f5f8d4e104c7af848ca10b06dc20a84d8a107122c24481bd0d5a1082611c3c118453cb620d841d0d5a3c960de84909dc3106c20e86a71e49134626884d30d4e3cb20a2c4e3020a05120bac1671dc105160d1819d034e05140ba50818a022ad283fc41b1c3611e41d381b70cae1362736ce6d0835195e32b865b0a6d41f62df8e1aa0f702fc21050798a022a5283bc6ad082612425f7c3b717dd41d6175907385fe38cc51c50718a062a2a837c4ff152d41b627f8501157d41ae23c84c107e614b4228506984b228ba833c3bd167941963cc84e68eff15ec29b476d8efe1db2831c03107aa1dbc1c450618bba1ada1edc50309fe01dc2ba83daa0bf037c0544f87807a3e1a82ec77d0ee1416e28185011552179c82cc5bf20af1b342f05055801e0182829c3fb0102029a828c5030baa10b21eac50309fe0f52827c4ff156d41366498116a0970204014407b80f6020470d43d38a0613fc2b883d2967b140c2808b3c87ab01d41ea4e7f806a11941c38e7f0885412601e8066888713fc28080e90885411e281904596663d4c21750338a0640ca144c5e90511410e2b883d89c3f16fc70f868ea08310a45044f919f2e3e4470d503f8bfa180c2a7503d86d2188c35b503b83de163c6924e0b8112382a02dc05b2075325e64183bb192d40ee2af83aea07318a42474f3d866a3cf281bc5f9053140d62fb85f30d6d40ce5998f53085910ce2198f538efe1d825ebc5ed0bd61ada5eac1d30d863d4c1b946f38caa0cea05bc0b70de51d465eb8bd5038d1c0e381875106dd40c630f861d0a6d17662d984290bb140be3108b95873e1f940de84208fa72e543e98b588e031c04362501f8d1a0dca807c39f1e9540261b483210f363f4a125c1ef04953ebe3428fae9fa71e3c5a54faf8b7e3dd636485e09ec7121402c83b09ec318842474f018af60fd277fc55b0d6d3bde7818b3e9c6f079c1364de59dee0ba202ac055075936be77683748f971f2c3334d958eca2cca1adc54706b616a26bac5ef08a1341628d85250b5130862148f6080cb01440324151839602440a841138d4e1a6c2f0410d826a1e8c7108a2f1841011e02380b4800b044c002810c90170dfc4054cf3861a0bd447b4c6b878a370260bcdaf20120edc6d942678b02099a5fcc545203d143e0c7850e90e3073c4384ba58d823f4a278c65309e12e0e3168e36945f157c5fc48eb825e2e0a1f1c65b07c5077623281dc908b0dac78047bf80a2305a162c2c501be21141a587bf178e101c20184ed1436260a3dfc2c501be0af43df8605108a0d2c0668849094223aa50dc5cb0b7e09e2475c6631b7e) (q (ReplayFast.packedGroup 6 0xe648198b50834b1a6c353847a82ef140c2a38a8b1712101a0b9c0630a0613fc5558693033a1a4426d8a8b09de13b40b98ab11b5e296a0b9c0630a0613fc5558173156213b4545417380c6140c2a3854b028a0ed428e816107f205cc4b18177155a13fc55584c109b626d434981a3033a1a442c7866b1cfe307a0bbc2751512223a0b9cb11161a20e457541618a8e018c28184ff15561a4c0d1819d0d222a2c1ff840309de136c276808d12c62ac40bb8668828b146c031850314ea2e343c2406383461a44031869b034a05841648b95028a151c3f781730da229441e38f2f09b629b45b3840312ba023456b43c782c21fbc03182c9172a0f1c0d2417382c21fbc03182c9172a06940b983c787ba29b20b9c161028a1fbc03182c9172a151c0d2869f0d361a4c0d1819d0d223cbc70d84db0cf629b453d8417017e2a145b38403184e1994287808d0fc211ac3828172828b0584031869d05923b3c5ca81a5028a1a7c81c83c707a6210429b83e91c3602fc32d43d380c605140e143c782c2018c1648b95034a051434f869b1e660f745b3867b1c36070c05f83d3078e2b3c542842b11350f4e53d8ab9085622421e3c16100c60b245ca850f07a60f1a287c95d12da10ac43943d38d26068c0ce869107b50f1e48c83a9927610ac43542c9834a018c34d869303460674348850120f23ccc5b3867b12d22b141648ab483871b34364860a82c30694031869f0d3618fc0b083dd08360f4c23c84ae82c3018c31f8160834b13fc0e183a9034a0c3c53041a589fe018c0e183a9034a29fc31881450d961b44565860b158e18dc2a385631861069627f8501157e0bac34f869d073e069449b8ea920e50ea60e1869509fe06740d386910a022afc1e38a7f073e0ea21e3c1c300c613fc2f383c715961b2c3648a610a1e2b1a1e3c5e703860f1c3ea875909fe067431b822714c118de03184ff0da22b1c2c789be8bcf070c1e387d10f72018c34b869309fe1a442f38fff158d179e36487cb15950f1e34a86910c720f1c31b450f8d2a067434885d50ded070e031906d0d3e13fc564863f205e300a0a2c1c30bde14d429980630d461a7c34e84ff0a022afc0d2839f14fe143c0a2848d036a06bc0de812f126e386c1f084ff09fa2adc2518c151e3611945984145838613fc031869d0d3e17bc2808abf028a0692287c1c320dd134631f84b48387018c34d869f0bde0f4c1ee81c320f10f4e20d90851c35070e03185ef0d3e1a6c34e81a5073e421470d83dd0a1e051631f8144834b3c942104145873e12d2031c063028a070c2f781a5083e3cb41cf83d314f5069603184ff034a2ada20cc1031415070e0a2806309a2179c3b888530386153c83f83e907ba14dc31484191005070e03181c309a2151c3f38ab90f920f7454947c98a8e136c34981a3033a2a4c27784ed080625943e48abc8ee3051403187ef1e1229ea2f3c38307020dfc73644d180c6413a0e1c06309fe2adc0a28063034a1344770839f08f21fbc53d41a587ba018c5494145a102018e0a2863100c613fc2808abf034a179c3b889690fca182c2a381c28fcb17b42f78a8e8ee3140456284fd09c62b7c3b885bf17ae11ec30547718a0213fc55f8693034606745608a95158a0f745df87708f9302343b8c1771cf1179e0d280630a022b1427f8abf0d26068c0ce8691152a13bc4b482c987b624d20d2c06309fe140455f86530d0e06941ee8a94834b135c2f784d0828b018c280893500c6179c27f8501157e05144b482c9141e041c3b88ac5167e3c0c56a81a48ee3198c28080630bce0b245078107028a25a427f8abf0ee2184c2f68b6715291dc6280854720b62b043b88b391e06064460f846118591dc6280858f13790b26280814512d213fc55f8693033a1a443028349158a297c3b887e30eb20c3416447718cd2199c26d858b03872a541ee83fe828b140434981a3033a1a440a28a0f0c0a070a0a2c501028a297c1b2810502d61a4c0d1819d0d220a8403581a503870f6c56241a58a02215c42c84ff157e13f4329903f207a1adc51b863d05e22c8a0a2c10502d6140442b885909fe2afc34984fd0346067434883db158a194c81f8605141e01ac1818ad5164618f435b4063828a06f40e180bf00c6069427f84fd10ba216c44a8ac90c421dc453f842b158e16fc5eb86b70bc2151c2bc8537074e1e123b8c62109561f920d2c06309fe06942528936834b13fc03181a514fe0e7c34a84ff033a069c34889370ee2277451c4771968a3aa471982eb023d0ea61e58493075224da0d2c4ff00c6051405f889508562b1c2df81a508f7151c2f041a5838613f427f80bf112a10ac56385bf17ae2a5c3188f110c15018e0318145034a10643e4847b0a1e05140d2806308321f2423d877107951bde1b986f70c6d1f260d2814500c610643b886210c5a420c2498695033a069c3488a9b145a277449247718d4a120c8424419817e070c0de84fd0d6e10641bf83a7073e210432b85470bc2196e41e8a6c88331244265841a882f152c3b84063834a0f7420d839f028a06dc5bd81c309fa2f5c03184a10c1612d42a585470ee2309a031c1a507ba106c1cf8145036e2dec0e184fd17ae031c05f81bd0d26068c0ce86910c42391c35b865b082e123426180630801105e1d3837f07ba11e426884ef0ffa2d5429b41a5828a) (ReplayFast.packedGroup 6 0x2b543ff84a710c52cd640484f310852cc642a84990ffd2c8e1228c7a87af188c1714395876e102c405876f16b103ae6eb83b70786377a005c0eb070e1d7470c878300160f5c1ca89ca96430dfc1e54b1795be008c27980a109c92b7e2768ade96230dfc1c08fd4961b3a641378834960f14cc290852f0a5220422edc6c1016210a42d985650bb52bae1c0840310852b964138b4510b12b8e43186c110c12b7e1c083831ef92b5e2558ad58c423b3a211c5cb06fe0e040648422909f37e42328ce290470dfc1c181270252208c5a2884e959f3d1c7264aaf9fce1f7407c811895130c64311836905ca0b8c0e0813120321ada53ac4e312c11e5e4b98313115d132e35b84cb0f2d29a61fb8e1a94b73d4c2184a51999a11946e44a3785ce28862ad862d1f0927e62ad86211f0927b62df902a93bb15dc2bc86b6913b18b444e49d7928a22ac08488e892ff1b1c3224969898213da447c7cb01fa38822cac7610f62165242bc857111e0bdc17889f892ab34f42328caa921f17bc22b489b8d5a1a7c32243eb81860faa44ac5fd0c0614da33dc6cf0cf5223e47482ed121d215e4f688f90606288241ec089080520e62ad86210765202e01883888ffb188c17447ef8c4212323f2c0350711113e1bf83a3025e123422785368fc7093451743eb87d6386a286cc5102e232ba115c03100e6025437086e91c2e1d9c115850d07111f8601a846d1d751f5631086448fa302fc83e40059d3a00123e5c62d12a91f262608ea88f7302242c382388f2f40d422b47858bde130422b41438162140c3a987570dfe1bc40d5814302da033a068cead01a11dee7fd8e328ee308d40618f908eb7147429686128eb30bdc782474b8a5a115a3a2c3b719051cfe0238bd68e57141c77e4487890e0eca0cdc32f053d035e12c8e150eb50346068819b01ad1bde0588c208d971c94397466b846a08dc00f866a8d2f091c39585d68d2b146c29386128d2708d40418fba8d233b9c06a4315862a2e0a33dc3190c461912261c4c308a119ae292852d053a3cc2332c3070626285232dcea9168918de31b8efb125118de182831111c1179e0a481d11e2d0a2607582888ac71ab464c82e68a1f394c0e344f18a62148c2d744e980620e24790809289cb1004780840686db0db47bb44d39b8a119466444d1861e336225ec941061a29a220bc1e91c6d0fe6122839687b709144cc43d38f4628bc5c143c786d204b471c83a58c460b92148c29105c10db61b68b92873303b47874397865633842328df6865711ac66e41a983a2074c43541a782ee13d45b541a583c201cc00541a3802e41520cecb21016905de05a81458432011a062c4df0979027e1b585c90d6d018e163806a808b140c03180c5013e258c34981a3033a1a4455280450bfa0692022c50300c62a940d485011552031431081450746027c4b18045109a212c34984fd034606743488537125604140bb8ad5166a0f6c5588e610ca215dc55685d5167105de4958aa512c601ac30283db1561031628180630352027c4b18045018a24ac2818aa5155e14045548695033a069c348810502ee129417582fb166228c45728e328593059484442558072412a0d4c50300c629d43f784d100c605142818a75171a149c815850115521fbc23e8479008a13fc55584fd0352182c329907109da1adc0dc811883530514031850314ea1fbc02d85011552190c5c1873f12560bec51841a595620f6c495414580c6140c0a2878514e905de08284a512fd05863678644818b14042818aa90d2a06740d38691018905160318503013e258c2808aa90d2a06740d386910796031624984ab154a2abc405892a813f140c03184ff1556027c2778a8a813f018c281809f1515028e34285ae813f027c031850309fe2aac3f28045080e028c52386850189028e280850300c62aa442584ff15561f94022884d07c614dc314815d0d26068c0ce869101461f943428fec8147162c0ca8a0703ae1a144958a5b1562199c3ed87e30e8a1d64194837305060bac17b82e51461027e0318503008a1a4c0d1819d035202340b080a1136a223c04f80a304820514523832b0e961bc406741738f2e139a0a2c50309fe2aac3f28347018b0d0c30940a382d613fc7278b69031a2c5c236803509ce1e5c738409f8a06018c42584ff15561f94022884d02c20f8c29b81451c9e140c4da80a3013e13fc55583e302ba2134425850115522dd41fd8ed309a63b242268a47047600a45a080c50446275a0b0c50300c62a2a0a2c08d00c6140c27f8aab0fca0574022884d10961404554819d03520f8c04f80a30a6e26d40a283fb09e23b4c2698ec9089a291c11d861300520d240628a5b04aa275a0a2c063028a0f0c61841458a9a14042818aa914ea2ccc1d1875d17e61da41cb40458a06018c426884b0a022aa427f8aab0a96151c0a283b502c205cc545840707ca01146188c2d16ea411c59980cd0eba1d8c3b4879920ce2fcc1d28f4102d6028c273802908c2113460f404582c2018c28184ff1556151c0b98a8b07ca101c0a283b50a9601142ea8c2916de411c59980cd0ec61e6427f850302ee26d4793858f166a11b4272417782d6421c274404582c2018c28184ff1556151c0b98a8b07ca101c0a283b50a962134425850115522ab4216877b0ed205dc05181a5151e11340148045074a))) (q (q (ReplayFast.packedGroup 6 0x7a463447e98efa10c20cbc5350c72148c0cb860a8d171a2c201478d98a60864630463981be09d43f4880f00261e340ea80250c72065415d811a8f0f00c41c3463989b61e1c0cb86cd10ba18e432386a70bc2162c4198ef110c921760cb880f0f1a0af41a9485392ee0adc0e347e9832e203c3c685350a62056c0ae866104ea0af458e478d8026006c03381d502ce14d40f5802503ca079c13a83d701be036c42a8829026e217442f81c7030205747a6817b08b2214c3c687e9103d214e0b381e503d2088c4298d031942118c683485f92ee2db410d8b4a90bb07940f38b4d056e086c05a48298c4212ac7de478d8f1a20a242ac1e703d2215442dc21d10b3085c62f823f1aa521560f381e910a320ec426c23f1097353c421c2191b0520ee62b821918f91ff60f581e70ff90e562a08394906b02fc534482d8d9e2a2239fc9770e7d1c2628387088f9f214453645f7858e1f3a243c55b090d130e2fb84c2833703e40cd4291825a0a421f5c5c307d501160228b2a904f01146084823808a303a40ec045179d206e0228b5a903301145804815808a304a409c04517ed20460228c06901301145f14807808a302a3ffc015049a059c75947f19bfe29b23d4c3111c0d1e562f78b628d570734355474f85ee278a345c40709de0fd20cbc167032e1a2c111880e8d170d1c41543758a8216420cbc347069e0d347d7881b02ce20ac419884b06023be4397872d0e8e1d3c1ba836f0d16065a3c8c0bf1c351e360f581e705d60bd41eb881e8f0f38ec41943759c760dd239ac7350f291d360188b7c8e8307347784727849a1e1a382c7b51f4d1c060f581e70f961bcc18b8ff88de707ac0f387cb07ae3fe2362c21b043a33e2337ccb1054a3452336cdf31a6e09046c845338de60d420b3c167102609cc29945d98d923c420b3c84102ce14ca2c6cd0f1a360a9465341678a4614c40b3858d0b52204c137802306aa028427784068b8b0864692458d82ce13b440980bd082e0b14011826f06a202840ea815d0cd9059e409826f1066204c05e84170d4e09bc2e2858d0c72028401081670bb2136c272466d804a004c3d4463983d607a457845d990261714137858d10b620ac32685d910ca38ec77845d99026059c050802109e613922c6c8330b1a201c42f81cd102602f420b8ec50eae1c1442d8eef10ca0b1440d86ab10a5171606f85c48b1b216c2c688068b8b162c01085311026059c1fa84028b1b137c42945338036004c03041678192172c20b402382ce008a297c5c504d914a6337868b0cd9068611185b50342175a290c105020e253a124c2490e4e1d2223ac35d0d86185c3c6847488e7096413c442391d2163c47643838c7618fc35b43819c6a0e221bfca8512ba138453f431b88da11946e341ff83be154c2c6871082eb187c2b041498d7e3bb41b8412b89be138c5654027839a072c43f402383d607a432f833a803b2e543f34015960e1ffc00a812b0bb2008c40e801d06360c5c41a882703a21c043a0401d8046007431c88590a0221540958b31002a207459c87ff0b9e176456a85210a5e0dfc1c186050b52219c35e858f1b9636d4239846502ea1bec0a440158ffe07fc1c082a1004e005408d853310a907fe56a83810a4200541508b0703fe07bc69a438188460e0459044238e9a20ea1c0c3810256173c3ff8529109a108c13d4381870214a43ff438186fe0e043624529854217640118027002a0dfc08d8855020e14a4205864319811d36095842b0e9a1fc2299c1070bb2008c3218cc48a53176401183810c86330a095c5330a5221840958b3f106904ae1bf8e99169e09cc4138815040604aa3a0c5d915aa3c12095c5d900462b541bf8383109a02dc39886ff0e8204ac42c862109221ffc09081d1029514ce0668e988a53008c2948319106a0c5c1bf8383168a1ffc0e885d915aa14cc3a986ff0292052c0948823020e2062299c5d906dd14a64308e990a5217640118ad5070209cc758835f0242037c3ff884303a2052c20185a50dfe1e4478a4529804620d458686230a66009c29085291e621d0c3d0c2b30c25007600e801500cd1e7e34185ae8bb317643ff474d86fe0e0421286c59faa21322ecce9901be1b1413a85d88d8b14bc1c0852115d616ac2d4868908011a662058d308c732b5c01145d9861a20d21afc62305cd008e1af884315be21743ff8023105a21544318ad5068e20247c7835f004620b41a08834860b0c145ea435f8a66148430542f98c320be431c41478c220d1430540238a661484305802315be210a062c1d10d8902963618311028d008e42e8843018a218c2d2815507020ffc20184db166a023457483810b4a0ffc27984030046005441a827501490316430884310ba2b8c1af886306fe0e0c27f864d15ca2154598879f0f421a643dd874d0e6620442ec8827168a216421b80c48bb313fc5718b3110c62b943cf87bb0df6215456a85d90ffe0bfc0938ede818b03142eccb35101221341c08b1707fe1fc42c585d8902314cc290852f0a52108c58888150fe2399411188108c9308fc63d417587020e0c3cf8f650c9205d2572c37f0706185c30c8ae4968302bc0674b3f84ea1fc23c8c6bf10cd12a62548791070d2ce61ae8363161a20520bac85d02ea20b2598c5b30b6a2134211881495ab2cc442c849315aa2c8441d4ad58926) (ReplayFast.packedGroup 6 0x30141208a0b17422eac3d740d383ee141455b80d3079a136c0dd81b301e6065474680410c6d034e14284370a0a116c06984dd03de2842069c28d08b60a1442f84db037606cc07981950142023421b80d3060a07bc50b4305869a07bc4fb40d390be0c142d986b303a6103405886f71dba034c36186ef0eaa0dbc1548a170bb2284a206c5050a121032182c5050a1216cc0e98305081b2aac5588a09068e0aa41538a47159e0dba182c46910be1acc28385050dee103455f8acb14222b1c18285a520ae2b22206c40d081611a4231885f0d66141c27e84bb03de285c507886708ea17662d29057142916ce0f7887c865322445058abd05520a9c1a3834d1492297419481d31e8e0dba22dc285086e07bc50542cd816216cc2c78836851b03cc573428589b606ec0d980f3032a0acc74682bd008202d457380470432070435782e5168e2d845a68463059a28ca0fbc0f308da2b9a079cec101e50476007801f023503ce08e8505156e063421b80f3051a136c56a411d81e6063408084370a0a17640fb83471d820474581845b16121a145d9828d15f624dc50841f781e6063408081f714b226fa0fbc5d9031a040421b84db0a0a137450886f5067e292c49b860f15ae0c6479a8a3903ee0a1249bc1011d82047457682a301e22bda37ac5050bb213740c68a610d7e141426e8a1101e6040437a845b137d1bd62838505157e040437a893695af047457d45d981e604040e085070d5e14141a7834905760ac417285d909ba2afc530893714721afc0e8849902523b922ecca5914ce24fc51e82f717a510de21b89b9161e137442f84db0d6606cc0dd8509032a02340508877136a27141a689930dee17644e04437820206340798437137f047458146f583a21bd221bc5070a0a26f44df8437137129662838505158a2b2c21b8abc897310a4552428d89720a347f58b2516ee090c5a1428d851a091431b47af977206341538b2889732c4c5768b03048212e43d74285850a07bc5a3463796ae12e45b0430b8c6e2964485830b13e507de0d981bb03ee3b040ca4ad5836606ec0ca810f0202047242fc85f0a0a2a265448a9690bf217c56a8a5715ae0d3c5024ad7924a07442838a950d522a4a56ac505152e0d34544ca9d09ba2a4a542c52d0a3e16aa53fc6850b59217e4b08bdf15251e3e3c7885e88930af42244a698bbe41824fdc59d0b4600924f1c4291571257601c8f18929f181c2ff802491db09d43cd4895913a28bc3d1486985660a6a433c42914251bd609486f490cb088c7db8ef490ab13bc0ae885490c726e446184991379016602c886882a313840a84861900a065242ec157032921560ea8e5c9067031c014482f945e107c02d482b8ef6016c5c146a9820e0c0c24c81290d520dba412c5571dfd005600a889484ab005412a4657802a195a164c0150591055e00a815690430054818481f802a3b8a2a7c0150a9d02ee00a80ba902f00547ac480f802a27ea402c0151e35200600a8eb68fef005475547f5802a39823f9c0151cad1f6600a8e428fab005472a45b1802a382229bc0150b6100a600a8028804b005429b4013804a004c08d470187ba1e42379c01b101d18e644d90568a570f0c405422d901600c47524197999a08646524115987e33e41218ce48047088c67d401b80360af408a401b822a059c31c82230046006c009806101be21540cb833d1055065e0cb852b10660bd4412419782ce07940f38d1f0e0233a208ac01b0026065c08a806101be21520cbc167049a0ddc1168276822b059c31c8223022a14ac0cb87f5060e205a0cbc2fb05de1fca08ac0130036018406f80230a62217409c816703ca079c67482031a3e00940098197022a1bcc65287f5102e040c4024639803607940f4801300c2037c3ea822d10aa208467d422d82ce09341bb822d04f218e419147d583ca07a43ea8821057a33ea3eac0130036018406f82bd10a91c0610187011049008e7e88022845b00540b3824d06ee09e429a81eb0a46079c5b8832306a20d6431187d905d207045c3420583a2409a011c7d502ce07ac00d81e503ce07a4009806101be036c03380e310aa0f2442f88010542008c6868cfb19d2348c1128223040a14f411687951a39008e0b38535004a2084111852b0fee008c22c886310491fde40f82fb0fed14ae0b3824d03d6079c29581e907ae0b8479881b50d4a0cec41783130fed20860f281e703d22182400c1e70026006c03080df03d620841eb88650cca200418487f290cb215429a886490430794009801b00ce0f2403080df10aa1f5429a80251e1e3a1443187f5102e208418381071949218e0b381eb03ca079c0f4820319d233dc6728ce719d633c41778225044614f42a8822c8fab14d40f5801b0a46079c00987cb10c62dc43ea8067095618423eac86303ce07ac3e5801b0026018406f885510ce0dec3ea816703ca079c412820319d2199447648678026006c0f3806101be2154033886303d61f2c0b3824d0a6a09e4414879b10cb39bc42e486383ce07ac3e58167049a006c0f28013057a018406f806710aa219413c882910c5219643282bd06f61f5443348ed85fa2002433c34b15b521960f381eb0f9614d400d852300260af403080df00ce215425588650696182a432c16703ca079c431c79b19d2080c412486199ca086c684485d83ca)) (q (ReplayFast.packedGroup 6 0x223e2be802490cf007c09b48619a4211b4652485f8e7e39ba1cdc39b030a05ec3d748458666021459b4837866602d2412c94513ae24c2402c6750cfe043a3fac2c51dd51fb604180ca8fd338f405a47e1878631e23e2cd83078635fa327c5af0c9e00923d9c20112ee103416d84cb00491db67448c4a885f1db4218438788ce10bc7a983868f5f04dc05a479f8a8e1e7a3bcc75f08161fa23b5c82103390e0623f83ac814f0e0460c407d80fa029a3aacfbd0a8e20823a8c15701691c4e07080d901691c0e46c8f948a2f07540ad819489ab0b2426a44478a2e15b422384b707e9070612281c08def103414d46f593fe28242128a128d431a8437a8c87047e361a37ac241048a3192377c58307e91ade26783f4817701d40e0409d817600a422c809d0d670b241f2808a8d5f1abc15482a319791abe66282a71b411aae6228d2102e23292350cc471a5a090c67e46939a0e313c1218d4a8cd3058c0af80288ca337646eb464d8b6a400a31bc1d505e117e674d857d080502ce27180b28a53138c29445d98a8a39622e8c7ff04d905e612c87b880af015c02980b48097013402e804b02f116de07180b4829b0734181814c8b6726643e28a6e8b3f151c387875b0bd617b427e85a88aab1884255864480b318b409a810d111e00a405d81630169001e00380588a1f001c78c4509800e2572283c00710491416003886089fb001c5344383800e0e0a275c007206d132e00389dc8977001c2654475800e143a238c0071e3911a60038692813f001c04f4399800e0e621e3c007078d118e003871280fb001c03e445b800e2f5a21bc0072079103600385f88737001c7a442f1800e3d3207dc00701f50b4600388048583001c42242b7800e288a135c00704d505e60038178851b001c32841c7800e3a2a0d3c0070ba1067600387f48323001c7254145800e3892076c00701d9043e00386b6816b001c0e340b38d7619a204cc1cd0e061aaa023c00703ce19c433c859f1d160092020c02f005a3292003c2f1006a01040d380b517e21d843d880071fd616dc0c880470436086429e82c1013202cc0198be1057e2dda059caed057e2bea04ccb9b057e2d0a019c5d50305001e02380b5000e086c10c8bcb057e2d5a003c6b30d42001c2f08035016a2fc43af86d90ece1be429e80b3033a040404c8507056e05142b5810f006608645a9876b16ca11ac7ee8e8d0519043e00382b7028a1acc350810f0581051616080b50baa05145bb42b7800e0b0401a80b517e21d743b4819d056e17541688c19008d0b4605a803304360afc5f042b7800e1acc35085e10a96393c5d3410f8bc200d405a8bf10eba1da40ce85091832102c15b8a8d165a100a003c4371f8a001c1608035016a2fc43ae8769033a026402081a7008e086c60c8b4d16a61dac5b2846b0d061034074811102d60af474b4007858200d405a8bf10ebe1df43b387190eba1da4059819d013208643bc8033056e0b44205839b000e0444596810f012210ba21bc0b51f8a05145ab43938be22d7a160c2c1181a02d45d9804704362f42160c393058211c47468c08881b02d4746804704322d821c9c0b50066086c10c8bd1057e2d72160c507092e141c55a839309261a84357845d08d63a3459782c10c890e4e04c8507141d0e36560842515510dd65bc8b04865300e406f87ed014d0706716802f16f1064602081a70a0a14242aa417781ce04420aac5270c2102660e082a10082069c7468b150d0e0bc40bb8329032202d402380b306ea2d845b28465006a14f41c5875d0ebe1da436c815516a63fcc28d852516ba0264318856b0b9e175409c8b7686eb0afc0e04191832205dc0e082bf168d0ca619483c501690ca60bb8041034e070458a82bf16c90bc602081a717d62b9a0e0c2f1016a011c0e08219169907061788191176a17c415086af0382011c10082e705360044707419183220dd417882a706522d321bac28305420704357804704020ba45b8419195ce01040d3819118650bc6178832985421f7a178c04705d61abc0e0820105ce0bc402081a70d0e3a34150850509ee2b9c0b5819305520a945768b61168e00b42f8870f05322ddc1968b4308ca0c16121839285e301045f581a6851b2d847d48b1883ef0bc450f41c5860e0c0448441bb81ce06ce0b887e0800b00d40024111806a0444735838682ab11c471f40a18a7a00d41c640418366055405080410a0e12bc1468605141601ac573810312c906ce2838305092e0ca402381c1016a07140d981bb03ed0ca61828047016a141c15f8219092e2d92182c6a10d5e191415f8155014218c402380b5016608645b283c50a7a0e143af86d90ad61a145bb85d516b90a360aa8930850b278c55241f784361d420aac15508c601040318ae682ab3a34020846d00c62cba050c04102aa028455e41558a0a04ac0aa84dd12dd055628280f3825625aa069c4dd09be25bc2d2896c814301044b2850513d10106146846d09b606ec0d980f3032a0104069828510be02841fd86850e1e2d5c2f887af1415028626d81bb036603cc0ca804103ee034c146828510be136c0dd81b301e60654050808d02d614142848891154a2adc55e84eb068e0d343cc8a4914ba1ecc32681550dee0ca45ab8b7715fe15b41ba41f789b606ec0d980f3032a01040698285086e198c3ad8aff16ae) (ReplayFast.packedGroup 6 0x2d41e584ab10ce259c7e783d68ca315ac78f880a8b2313d41614435960207b6120824518dd000627a85cf04e609d45a781910bc21ad400086ad0ca207b41ec8273032217842de86ad04ea10d43dc88310f363cc4159860e8a73091441d400184e606442f085bb058a1f7c16180db01c616f45a782750b9e033429c86310fbe198c64c86b517f200043518b010aa215ac3d687ab0eca1ec440585910ae63102351c1e9002900061208245108a00043dc8c6f04323152000cb290002086462d45398d6a0b143ef82c319320c8c29c4635892e2aea29cca5f0a2310d43dc88310f362e0c24b8510886b100c4248b0716050b0e1da879d048209145ec8b228323037c0c842bf85aa0c82158c2b10235006e366869d04ea006c5898435162d070e3348354834b10d43eb419184e609d45a7869d0d461b2436685cf0322024e32880930a16146c29c8ed90c6a1ee40e187e90fbe0afc63f8d631b0a00c44058049055e0b0c3ae81a51b4e039c6674635819a100c42486350fd30afc6da4635857e0a3e6e18dbd085e358a049c1ed019a2fe46a68c531a7634b4018880b0aa21d9c3af86e90db21df42b58431081634cc3dc8d0b00e6024c0b5835906aa0a3c15e8d24851f0bac3cd8635051e14422b8cbf9112a10cc62341918b9e09cc13a8b4f0d461b3434e865103da13d40c841c38fbe0bac579879a83230644366827503860f6462241c3832209cc628821b187e3b6428d85270385064613985cf04ea1a7436486cd032203342b8850b0a7210ca2b8c5cf04e609d434e86c90d9a06440668bf9086514462578aba89f3146c293860a800300042178b2a87b30af419141918a220f643dc89b70fbe142c15f82af0a363cc43cd819087b314ec066840309ea31246978031071215c403a875d0ece1d8470c86e90f620f640498591096e05ac27084f91a6d14466488d3904861f7c2858d930a361ee415f82af08063cc44238dc083db297c2a280cd01c6036c3a281ed190e10ce219880a83db1d142a281ed019a1de428887e9043a086463f8b2f18c11fa60f687b9047e087410c8831165e3552288c0cd03da15143a287790806144458c8c8a8a2308fc536805d00be212410c85111b1a35ac6de8ed9041e0b543f447799b3e32743dc880b0ef237a23a2c1ed136e37d410e821916061d146b84a5f848a09040f680e301b6297c3dc8c6f043a08644188c55165f3b64027820f05aa149405a808707e22c961fa84c9080d297e07180db108a091412080cd08062cbc52f8b2518cd2cbe1228849077e31d252fc245019a2ca4536805d00be21240f8821916563b641078e3d016a0b5452f8c769657297c62d4b2999122c9601b8a5f8816296a422c24503da26dc648821d04322c0c62e87459db2013c107852505aa11dc05a46518ca21e74285851b1db200f41da82bf0fae1e6c60b465183da19444db86a1077a367c1208245164519463dc840301c61d146d5823f1c46297c42286508e8b07b43a28241048a297c591c9b70d420ef46374a5f876a2f1c52f84b3109208e40068c170a4a0844590d0110645296e52d8e62963b16c4190442f9832102c2174a5386260c3452940778aea01dc2058fad18312c662058a5b16652c5e5e385b115512c361018a26912b349c1228c80908b0f041db8de08e8b2254422824507821d12422c3c1108922565868b97048a0ee464041919afe31e41218dc2821b18b444a819102192c561b480250c4e10347984b1384ea2c46476832110612c3e2058b5920ba10c2586cd351be209146464b09a0422432583cc451a2e34641ca8d249607346c63c82451b852c0662882431a112bfe11a886708d12bee5b6823f17592b6e64a8d41047e365a1c0c007070202d252fc067178e0adc199823485af0b5c1b48ad506662b6a2c2c49b14be016c3e542d786d208dc234858505ad20c66268afb048620c257dcc450482318a57bcdd11646347a579c2af1e612bc610480288fab166c2d087d515612bb633a85790b5d278e0e788728dcb1b942894477810a11da32cc35915da0d5219dc33b0cb2278a51cc367021e064451c4ae58d4a2b92422c3b71a5120de41b846881731a3c4228f6f017202d2400c0510d9220040874aed855a0cea575c6850a8e2ba626585a895cf27e42104ad58b0a2b52572c5890c4d2b8e32f8bfc8f3b1e7472d83b71a55275e60b89d7179a0f0c5ed448780722e7c2844481890e12041e54adf88b63cfa433c01710cd2b6e05a82d785ae043a400c507076218944004ad79c663b4256ac335046d2b3e1f08e1a959721543304ac98a363cc2563c45b0c22146c317468183aa065233bc6770d01135e26b8450957f168433a8ab18c4e043a555c353052a2bca554c2e705d20ab41914a8d8a4e3a124a2c343128929a644d894f06392576692895d199d2986363843694bf124c7e64a59838e084a525c10f038e189c10944498c2a112475a41f793ee07dc4864a478a8e15e451cc65900491cae3958629004928ce47382ff13d5288e1e283b91a5527a64f48a5c94130e8c2b049e9921a126452f49e38cba0092340c681021d2776199817f06a925a627d89690805275e28383ae8c4f18ac3138024937f160c087495d854e369a118c24d02ce08c44a749458a3a0e7209bc0b50e5604da49bc63d0c82043a3f0c7e118f923666a283bb1a51))))) (q (q (q (ReplayFast.packedGroup 6 0x348a0f8c53d079e0e120a3c035186904460b88110826f19942b8830106122442098c1ef043a07cc0f88adb07121d7439b82891af608fc639410d978e324c37786b705a221547238354817309cc05c80011db2013c10781e70a36149c21c860a8173036c06f80e30002177c2ee827504e604342d2859d0b460eb41fb80b906d21bcc3138aa909fa06d409881370a4e051c02f85eb07ca39a419883bf05c5051e554812d036a0da45e38505028e0d5209bc627162a28e4191835505761a0205cc6f30002043413a832111da177c2ee80b9085e0f2409b84971f4d04de1d18136885f23b413a8321075a09cc3dc80df096a192205cc8ed021a00041d683f704e61ee406f85dd04ea2d3c217805d00be0f2c2278029095e23ac05c89fa889f000408683ad04ea037c1fb82730f7223b45a7842f079612bc1d68087000209d406f810d07ee16942c2835506a60b1c340442f864216942ef85dd178e139421784b3017216144fd844b06a910be288849b10a2347a1d6c6f3021a037c000827304ea17742ef80e301b600843e885a30b3a10bc1b48627155204c42d8813500be0eb42b0845b13f510be08680df000209cc13a85dd0bbe038c06d80210b4a173c066832111da19441da805d00be00a4240844f079210bc29b84ae889f09d4328805d00be000408685a504e617742ef80e301be036c0108029090223b4190868f0b4616741e5844f092e18a2227c12f089e1ac405a465184ea0c8447684b5000209cc13a85dd0bbe038c06f80db021a00843478649894218a66c086491a3d18961e08e2e8b0b168c2ef85dd017227ec3128a388a2302e409bc70913f502e63148560804300042d1859d0b4a003c00b801f004210d47b7847715aa02e40878627026e219c31489fa837f18a4504410d821a017c02e80db01c6000413a81bf0de610e42f585850a2200022f5c369087200a42d88481016916160df810d00be017406d80df000209d40108439086a151c7b64571942a0c4c18788dc837f00042188511037d0ab641d8c44837f038c086805d055a00042188fa509e223b413a832100be036c06f85df0bba03343e88435005212040df83b3025e402405a448182ae057c1aa41bf9f4a13c41da85cf085e06fc29b84810a73151c5764481821e17ac31744358116055c0b18354855b09cc56a82ac88631a14000442f816a214c5e18bcd085e2f22156c0010bbe17741398e1f1ede02e4347810f0902219a086c001205a09d408684391f4a10c419182ad0f963e145a7843488630004086836901b6038c2ef85dd0a7210c427e8aed094212d43da86d688630da420682dd086202d229cc001205a043421c8fa517063e145a78275086910e61b485df0bba166c55f410d88720434291c0011f4a2e343e885118af6151c2d7443991da09d4190800104e62f1c347902d01be177433a8a6d182e1f144008af9047e2d2a21ac585096603ac5358a71122a293c09487a888630acc0cc410d84ea09cc19088ed182e27445138a71122a043452742b98b82326200dc3670169000606f800100361b343f385e100b316f42dd86cd04e628bc13a80e300a227b47ec805f0792155402c8523113a0af45b840598d6a253c02c8a6883f30ae4191401b89ea0efc00d8273000228bc0fc8d9f0d8a20c20fcc273003609d43dc8403109234946ea8273000228bc10c8d6283cb07942a5894f03f10b0e34e8f72851f003400b86dd03f50436101874e803713d400d85bf0b7a16ec35a869f0d5a09cc0008a2f04ea173c06680e301b627b402883b500be0f247ec828f0586226c15e8b71021a148c02c42c3962604d4161428f8d6a07a43dc8fc10806021405a813514d2211c190828e858709cc0008a2f04ea2aa458841918a4a0eca00dc2c30bc21b3434e8273000228bc13a801b07922c4c55d8aa9026a125a00dc2c3136e06442f080010b9e03342188fbf0812296c015801a88631b341398001145e09d4218883117061e6a218c6cd0d3a09cc0008a2f04ea2c82161c001032217843668273145e09d42e780cd0f72100c42483bf051f2fe428c8539086631120c8c3b50322000413987b90fa22e342928bd8832326dc1e184348003037c00040939bea08646b84001800209cc0c885e119321ad43568b4f04ea173c0498de3190e376c6b380310aa60f0c29e83890ebe086436c8d2d0ad61f7c3188570812713d400082730322178464c85cf17f20a3c4db8d9f0aa20ef404986310ad61eb43b2880b0f19024e14780011b3e09cc0c885e10d6a1ab45a782750b9e024c64c82c5064620c410e8510851f2fe400080db01c606442f085bb0d6a09cc2e780cd0f720b0c21c87790aa20a3c318856b0f5a1d943c0843108162ccc699428f819a173c13981910bc21ad42dd800105861ee42018c990d5a2d3c13a8849051e0c8c2b8c2c5012510e63a28d3a85870ed45ec400189ea000413981910bc232642dd85cf05862fe421c86310ae2311c6958ceb0b23154c3284571848a321410c8c58887309cc0c885e1000216ec1618b4f04ea173c35a80cd14be15c2000c0010c6209cc0c885e1193216ec2e785910d4613d45fc84350aa215ac3d387ad0ed21d944058b331cc60e1461f8c41006a38fc38a8c3508de10e42f1876c8d4709cc0c885e10b7600042c88c9901b6038c35a82750f723f04201808514da) (q (ReplayFast.packedGroup 6 0x144618688de89c31cec39c828889032c24186831314c9113e0cf881e8873124c80341f783ee10e447382ed11ed10e617b830313d50eb649f82f714790e5607c80b486eb36c463d8dd11b7e0e546dc42f592160bd447942c5861a0bd447a41f383e6244a15dc08504790abe310897e84eb28344638efb132d09ce395810e841f079c3528627034d056e4108671021d046e02b821081e70d6431b835281a726e446184a3134101e60ea80db00ba017c3a840598a660d62000c00104ea034c187807900b2037c3ef878f0a2203cc0ad80db01be038c03c800104ea0d641a982f1026a04b42f5811b1e1e145a0adc5a50c0103ce000827501a60c3c079410d8b8a358a069c20f00b201e427a878f0d9a09d406f8bc71926056c08680590d9a188c322849300021bcc13a8273055e17842de80d2855f10e472884cb0a8e3e94012415b81be038c27a878f0d9a09d4139800102b6043608685e10fce100c20385bb07ea1a1c2778358821b1bcc13a827309021384086415b89ea1e3c36686f302b617844f68d99182e26620adc48109c239441ac83530576056c32e879f0a09083e02c807910520b12079ce910c5101e603c800104ea0c3c079800100b201e44dd84b51b7e18944d04165805e0dd2079c27300b203cc0b28fc50a160abc1618ac882cb017c02e80db01c603cc03c80590de6083c1e48164861f0c3c4cb830d118d0c3e1878313117105961b484af1c6618b409a8b45102e02d40b28ea8841f09cc1e983cb0bd628bc38241c382ae070a079c0f300f209d43cd8001092618a2079c07900b209cc7b3800104ea1e6c74886d70a163e9a069ced91706264445e830d0a7102e601d904c80f3000437986cd0b421784302858b04ea173c03c8369086e188c265820f0c8e17b47d282c7075a0d0c72389c51326252c069874080f31bcc02c86cd0b421784302827500f2148c2c2862109ea0b1c2ff80f30b3a27ec05c80df178e16e41aa844f1c8e13922dcc343075a1e3c087458580b2181403c84ad0a4503ce3c780f28a471b3400086f30b42178432287550c3e18842bd87d1161616e203cc00104ea01e4190ccf3132501e602c83210a4620a436680010de616842f0827504e6173c288859d0b462084163858506aa0d9c72384fd0c8e01e22d0c5bb0b7a253a079c60701e50c8641486cd0de6226c7de85ff0bc2187c3bf87d11ee1071e4bb81c6858b000413a85a080b309d402c86c90de61a041918321058a10e42f046818de6197c3028b708cbf17f433986030fee2982324c17f0e25186e30d89928237060408d405980b20efa314c993118610c44c440598d9a144402c8bc701be09d43148403080e192427786518bc21f9c4c14649857a0d62314c27504e61a3c15e810c8237046c05a4585868616122dcc0eb134116164ba89b50b72161230dc9c51186270c4dc8f3b129517ae00086088b43264c46189bd130226e42c8c1d10d5116164e2899312ea26f44c4898f0d7e080c30d411b82420b5a02cc275057a0c8c08d86cd0bc21f9c02c85718c860f2a29cc8bd135604a445e820513210b5e2b88992823709d415e835306b2056c0ea85df0bba1bcc13980df01b6017402f832305e22dc409685eb05ae10dc21a853907ee046c3404571840a230a29cc6f31f4a291a291c3c9169d144600089ae8043294c484830f123900060108fc5000113c60da808b0b6113862d0859b104219c427e44df8a8e182a240c57d17b107c62a981f087fb0da42d88029016a03e417443a790ce02d21d1c3c902e90e662a383a2841f188c265894e804309d401041f385f6289203cc4f7115201e452e890d01a625640828cca80f313dc2c5807901a60524665896f020a2af203ccfdb00f102e61d38b4e80f33bc449f4021800201e42d280b909be008408641318a7a1b8c2b5410d86b20d4c0ad8e770e1d008605c86cd0732000403c85a30b3a008481688210eaa16944a782c70bfe12b42de80e301be036c401878f07060eb4086844f0801008603c80010b4a0ff405c80790732137c01080010b4a167424083c91052017c02e83b50d9a09cc318858b0b9e177407180df01b61bcc4a782b3058e15340ba885d1ed2083c0e3835511521e5416586470cbe07cc09884e11d0e2972270c131061a3a1c7ed8ef1126507ce0f9853d0ad607c43d68d9510c1137e13980010b4616740f48f6f15aa208427e4021800201e42d2802107fb0d4c1b3859e804301e405c839900020ff41fb859d09020f2402f805d0d9a09cc2d185dd01c6036c37980211042253c40b820f02e912063798754889f0d0c72384f68863049c102442f857a167a1ccc00100f216941c2c2bd139a167a15dc29b15f903ce576838280f303cc1da80db01c6000421880b90c62173c1c282bb073225dc7b78fa300f2164457d4399870a00042ee80b90a8e2bb449b42bb85762bbc1cc438581e6017400085dd086239447d284f1017220a42a3877f15da1f441d983cb0f1e0e0a079c0010a72000405c86cd178e17742188437085e13f4577800112ee09cc3478431058e01e429180f3070910be05c89f90c7603ac53643cf856e1eba079c79d047e2e741db8ba281a70f3c06980f2879f2af41e78ab687cb2a5c54984df12c10f3e27080d312c90eb656583548747116c30540eba05203aa1c2cb0d13a107ce6c18c7d047e) (ReplayFast.packedGroup 6 0x30c41945618d3e15822e6c1c70b9925ae04585368d031a04108496392de13744b5487380623122358c96d10e610a44b142738d4a1ab435882728037006c14d4a399e9618540644a3599263c3a3d3ca0b0f4e239a2c9c615079513c627885929467259404888908caf004400f8ff503f5136632b84d8944f382c7ae8e7c944b221c0488960944729d454e444b9f5613621f1c3e3089600924a4c0111291287670881828e0f1c1c4184a0f8ce60e0a506c6f30b7616f400a4a098d9a1bcc2fe86030fee17822d0c6f30b42415a313c33d072d13c6713838885c30b8c1708627037a15ec27849fb837a13c24fac66511c20c2449448fb839621aa1cbc39711f527ce68b8cfb1a3633a403b8d1893e3405453d43ad8ace271a0f9c3ad03e527b67bc833d1e15046e0e3811a93d3402c63e43ab80b60eaa4f2c31d07312736563810e937f1b443f349b5908e043a104c20904ed26ae1bd8ad5021d26966818c4b0486350a119c23304d9265e7748d2291e726cc18988bc916b23cc46382fd116906360c680a887572e0c1d58a770ab60b9a064c5cb0191244e4898a82931f0c4c541498d9a6a323411f8d8e8193032413647518ea224c221dc25904ee0cf421d49138626244a4bac62705c5256613b8281017a09b2499c53d0a82375248ec58f12851b960c6831d007d045e48d858f123d03861bd837915aa3e247cb8e05021e0b7c41b40d9872a0a7a01fc03f0dca045c06c80e101d9176e0e785da92270bf447b48f195a2127c5624495892a24c20a8c58f0d7a054246fc473106122ce2ea8dd0914f1b8c387484580fe20ee12e8fc0903f35fc6e182411a35205e407827a8ffb153c3c847a98c2a30bc7b0448989123b4232ac65505de0c1c47847798cca247418488de8913388430a848909161574617431d86ca0c72384c665118e0c2445946418d9e1902377c30705de22d232ac9e505f6237a320c6cd050113161ca829c877f205c42243978cca0c2440f436b8a660ada13fcf4b04fd01e603c831d86d609de4ac8276833b188c0ce42e99cfa107a03cc079077d0af609a8b45016a115c13cc4c5099a100203cc07900d2000413c80db01be324c5e3902d0c820af418e8f0f072e1c2449b845b05d2146c292820b0c2609b432a823a85d301441d88b8d026a0ba420f43978c861904377863d1e961e8c0758fab14f60e5c3bc85fd0c060676407819c8ef31d6c2d9868b06b11bbe2a387790f52167a263c4070806131c3774709943640aa371c52d0dc515c6345870880f301e41df42a79a8e33841538dac80f301e42b8449980722cb42e84187958a126449f417d8076061c0be850e8feb34e464882451be9179e2558f6089771b0c2f3442f8a4a105e747852e833b20ec0ce43d98212041c453407980f20f64320842f05ab09dc761828081e724cc549407987b20f2402880db01c6017c15e831d00f204d471087fd016a03ec16484ba80f30af418e805f01b60f6402887f512b2244c20b893700f216c433982d501e51fd615e831d07b2017c07180db01be10bc02889591226105c3fa826d07fa08bc1a847f59226105c320863d05aa157c75a80b5083e0b24043857f0fea3ae24acc00104f124ce54a8499124903ce000827906a603cc1178135121609b2217c685085d1f4e01887d28edb19e4338876c9227172c7ec49119c16107a485ca1b1fb1062e4db89ae8303062c0c080b487fb188c1fe417f831205fc05a49098d5a2b9247dca33142923d614e8f4f08c523ce18982fb131923b601a8eba91cb0e5401448dd8a6e12341e48490872b03d41ca48d99c420f245a2489d85f6290244aca2311b121a60e38ed890c319f40d34853934a15944d14851999a348c1538da4908f151c26586710b511cae3958ab89077082c0ba47e98fd220ea1f6c57f07d921164bc830d116520ee470830d13e503e67eb85f1003703e407a801b05311aa680686a8903f0bbc47d4817860e0c0445c480193ea0c3447247f5802a13da3f4c3070602242a2bfc57f137d1d2e3a583f48977243c3f742e98c82190c3118369204624dc22d84bb1c423b447c282e90a363f9c32a86128faf3fbc49d47d1993241ea3e4c4c108a51c0e2b987028f5f399c01245119426410443e41c5838a14444f847ad9f7e3e142e387908f5710dc52c47a98bfa203c0ad47a78932283a3c6c30711791e0618389308ef30da431184ca8d471a8c2d647398e721ee23b6c36915611d4618982fb14691d3e31185b88bf3149428e852d0bf113462578e330f922d1225ec4d109791d16492830d14ad1d0667989e88e733d2c2cc472b9276126456041478062051a38ac887151610a454c470992d2101a383c7b908050b161628a1d05f624c20adc6c702b51b8e28f85a88dbb37ec1dd8ddc8d8b1dfc20046b79dd234d235ac54f08411aa6538856514dd138e0e4810509c61c1a351c5470cf2132c2d546819cd2071a32ec0111d25191e2b2888a8b4f26c42b289b28097005c02540478b4e011a019c53b006518de1db8076841f1a74107462980021fd217cc6c305f118062f88868860b00c418245eb806e3d6a2e2c6f313f5071e10081c683ff14ec0ff4143839e050a252c00104ed029625280a48b73067c40b45858fee158229cc45d08d6331a299cb2508050bd672082f48a47145c486830713ed145e180830d11cd))) (q (q (ReplayFast.packedGroup 6 0x9bc1b282eb01c60f4c1e4816281e70bf437980df018209bc1b282eb01c6036c02e805f000203cc46a88ab120a23e443280ff125a030c49340f38d760304137858f0aca03cc46688a10b6a175c3de87a50a52240a079c827018209bc07988d283430c240008709119623a446d8565104e03ce2c786c10b6a192c0798633034108be189866501820d2c568800100be017406d80e301be0bac060836504de08bc118834b0de60bec14989c30d7a1bcc175858f09c61d4454d832506ca03fc19280c3154e21944ed4293864a271c4ef8ad3147e3bd411180ff0e921ccc77c8a9f01862aca118c66504620302061c771018503fe00f8291025a03fc2dc869d0d01030e01480c307c227ec2b1422f818208bc332833d0692255a118c33d149908be0608665045e0d244a5422f8cca0d2c1378349000225c44a687970d6a07ce111864b0b1e068410e821b048e1b2c32641bf85261f0422841758f823aa20b1ce5f0b190306060848081e7192c3608f650fb6199a060c2eb0de60c7413b8a770de609dc190825d02c60c7402f805d01be038c06d8001045e08c406085271a0a06fc0ba8b6307921ed4431872b01e6100c0448029046603b40f982c50b1e0caa118c05f1efd030602f805d01b6038c379816304ee0c8412e822f063a03041198f3d04620d541c187f30e821ed2060c05f00ba036c07186f302c609dc190825d045e03044a7422f84ee1bcc0fb83fd045e0d4a190c1630de609dc18e82eb01be036c00089590a5e172427a894f0b3e17341df41638de609dc18e805f00ba037c07180db00024064239816306423abc0fb82130c2a28e40f985270aba341416281ed03861d1410e80b514ea00a429b80fb134a0c7406f82c708be2aec263838288bf0004395845f0fd529d643386b30956337a0b1c6f3000211cc13b831d05d6038c06d805d00be0f1c105802902c62a1453a88d8950b017c379805d01c6036c17583c700520d4c4a783eb0c460ecc379831d00be037c06d83cb0c7e15fc21a416380be1bcc02e80e301b60bac1e3802904ee082c00084732032058c160833b0c0e148a53bc19d0c0a07da53ac1350f82243a41ec2b31fcd0676311897f0bfa180c1e4819c8f3f14e441e84fa8d4f1a547f38f3087471a9c1d18e7a8c9f39ec44d87aa8aef1a0c3cf8e511f4a15dc7ce85798a8e15e41c145d1971a03aa2bcc5790c9d08be00f800f045e1742484c9fb12120b9a538ca7119fe037c6338d891f8a36346c585d50a7603341e1843294e329c42b08d7c94e308746c54a6f809e0ad22dbc0db0b6d1f6608783831e1a1f622cacc771b6e0f0c2ea859510151dee5c18a2f0ef529ae65284651a39297e1918a5e835306a41b94a69868a0c8a530c4a11fc5297e09b839d892e12bc36b4195873a11dc0ca4a5d87562d1243fcd5f19ea21fa0b4c33d02d1296611f8d8287331a0c1cc42bb88d60aea529c5d5078613c2523ce451eba3ce2518c9730b99244630a891084970244125418f800201a201fc18f007d285e1228d1a833f067c17185f10049284679e8a4683c704f429781388017078c005485382b233ec1158c448f9730dc61e82411869051e01b8146884b0c0c10242f78002298c00087d705ee40142128a2888bb380c6e3845d1b991abe07d878489d7043c16984ea8d331a6469540bb992234e405d8df48c5f37cc64782451a6d02163e58135010a02d22f9caa10b1e2a7a2adc4830ab617cc31746a1869a09da29cc4f70d6613ea269c53909a5141e4bf86128763141c1d8467f80ea410a05dc0bb1bcd19d660b82170f39196e65a84651ae51736418811583da086c10e811485d30ba451c458d8cb638ca2b4c67f0cea201413085cc866f348c63e8dd5017636ea0aac51b02a9021604283371f6a1312139c27309210ee63da8624875b1abc2c643338d420ee455d423790a615a41d64191846a08dc00b8190865f3b4413680c91f95057e1a8833302be058c1978af11bc9275e352869b108d21fe43f8d5e92e70ddc13b48fb947610962128a308ee723ec3b98acc91f715a42b28a8083db367c58081ed1b3d228e69c8df50482364a43fcd49042e35da3b9c5671505073e0d48773039e21fa3f6c1c911f51cf639e836e8f67156c1d947738352243237bc5bd037d18ae2008a8486cf0d9c37b460d863a2ba22b0c37700f1027e315809e874f183445142cf8d5e329c1528d0e842b071c10a42bb88ba32a211ec69d0ac1074e3258f9e819f074c16780ce810708f415d8083074d099613287ec8e9f086c69c46b58d821af44b9455999e615621d0c3a10d6913765058a1709ba28422d5c3690f650e1e1e08386859b1af416640ef81de1dca18bc0010b5508ce18b874e8177091405d40c1818208ca134c58104d1223e0f4888e886b005c21a47d5876a275a3d9c6c90fa910a60f587b2859b10a4166443185ee10c24b1c96312c90a161428890949f270460e887692d706d40de896a948f20ec0874a419dd2346a488c91101911146754845108ae1f2c12f80fa92df02444be426984d23a0a4b6c26304f909ce34e8272885710ac4ff40c7883e28bc063492b8332065243ec18502f60ada30cc0111c51136630c8127023d10ae509842b10f90d9e1b3829685930b2426c40c38052030c56740c7883a106c063901a906721ac4958429127517362e6810e8187) (ReplayFast.packedGroup 6 0x1d9c3b287690e361ba471f809508de0f3c1658207049a089413b870d0bc610fc3a18d1d013a16b2042c03116661d9c374884d01290106612801b0106010428c40598baa0432020c0db01c6016415080f901c6036c041831d00be037c00d8059054201740f583950052021405a812110622e0c04f80b3092601047f340b3800226c404188631166373a04fc0b300b20f2c02f81eb00ba036c0718083063a0e540148ac301be006c1508085016a04844188493013e0a5416b800104de0dec47a409f8542037c00d81eb01b6017c02e80e3063a0e54014808501160f9c2628025066208f404f82770e86184a059c0e301b6020c18e805f01be006c02c82a100ba07ac1ca8029010a02d409088310a3e13141e5849300821acc203868709ee0cfc16b4041864a0c741508831019a22f4156842513220cfc4a581450206010465b8703199d02160f58fc3010e066428f890880b3033406f8083003620c402f81eb00ba036c0718fd3072a00a4036808505620162042cdd518fe0594692405980b231f40e08d2280b30ab40208165012a33ec37487b70065006e04280b3003602dc02c826f02aa3b6202cc05f01b6038c7b4847101be017480c81e7000209dc239820b01e606d416c82df00b2217433b835314be0cea079c0b502ae057a05bc0b300ba084c0428154803702cc042805d003638cc0aa821280373da40f380e301b6017402f8395005202dc1098527003502de071813502ea2362059c0851ed2079c07180db00ba017c0598277016e0d14079812d072a00a40b18135037e23620b1c2130a4e0362096ce330ce62182079c05f010a02cc13b824d0876020c1da80f3073a07ea079c0df095e033424b8c7b1a3e360411f822a816f017c02e8085016609dc126843b0542037c0718f6903ce020c06d8001019a0ed40e180b509ea0b1c1ad84f9042604d40968fab10623ba45358852816709bc1a584f91db1021606f805d01c640647b481e70106036c02f8001076a02cc07980b71ece3b6431183c70a360e8401481fb04ee26ac0b6808510620d241a582c7129614e477486aa816f017c7bf81630abe0f2c07180db1ed2037c137805f00ba079c80c81630aba02dc0e180b501060964000851b01e60e840b68831041612ac1c18867098e26ba05bc605016e25fa0b6c55d0a4a15a4682416384b2038c06f826f01e602cc02f805d1ed2079c04180db0002084c1e3819d005210d40b1851d027220c4303898082c700942bd83e701ff20c44d740f380be017407190191ed2079c06d85270a5a147c76c82130ed609bc12c81c305820cec2ff8352818334946228d171a32175458740b38166096407182a1010a017480c8f6901b6017c07987ab01821b1c2938aab042503ce000805f01b6038c06f80830542021405982590fbe3da4352869b0ce6211c2aa847106a620c419883ad12ba21444de88c3137217542c889948183079c3d586c703862bf4160801a81670a8413b808580ba40647b4820104de1b3c76c864f0e7e146c50786128107017417580c106ca09bc04286cf01660a8404190191db2193c05bca0f0d29020e06f80c101660bbc18380850d9e017c02e826f06ca038c06d8001016e058c04140b78cf623da041c2eb06ca1b3c15087df0de6155431d80b701e6149c296851f033e020c2e686ee816f0c1c150836505d60d04334875b016a03fc05b819081ff0bac377886704721732079c2a105d613141eb86ef15fe1732059c05f1efe038c06f80c104de021417586cf0aaa03fc19e816d06ca02cc0d08f67059603ca0d0c2b307ae2bfc0c8c5cd118505b602f80db01c603041b2808501fe0d241a580b30de60bac367855500ba09bc0008fc51a0a1b8c76c8b630c0e1dfc1648fdb09ee21fa0b1c63b15d503fe47380b38de6030404286cf05d6017c02e80df04de0d9407180db00020bec07989eb0c462bac0598a0481e71bcc06080850d9e017c02e80df04de0d9406d800106960cf41a480e10c4608cc575879f080e2a744d789d5153203cc52240e1947a262451d89cf01e6286205bc6230cd60cd4196882c81670f1c0148403080e1ee43438539067e188c1e386a6810b037c060836501c6036c02f822f01660d2c1a687df0e120e5c0a2834104de0d9400080850612232c47488db0b6a1b042b28223016e1934398872d0e3a1eec10f85d7048a31bc0708c5e816f0bac1008217170634e468487b90ee2064434c88e2810b0d94000894111ae2854456890703de053c11180b70402086c69c8d090f721dc44978699010a064205bc22303de0bac32687310e5e1c743928747043e091c19385d505060b3a059c22f018209bc02e805f000202cc4a088d7118e250c07989070c4e038c06d83650de600044a0826f11ae037c463894301e6241c33480b5024216d41b186bd0b1e0cf43ef8a150b6207bc40d833f115a051449480b70436175c34b8c51195e1f0c127816f02da06aa05bc0b70442091c3658252816f3b3404586b3125e0f3449c80b70e6a12fa079c6bd03e502ce117893f0d760c2411780c104de0004059833d067e1c2446588e90846227c2da85650bae1ef43d28529126102ce35d86f3045e0304137836505d6038c06d805d00be00040d0834901e622d44a588b71162231407f864b0b6a1594014882702c6230430b8f650fb602cc49841638182)) (q (ReplayFast.packedGroup 6 0x149401d8bd90f8a01041dc83c30dd211e452887670bb105363f889a106260ab4383868f011205242b28a2b0406274a0a4ca591a45049e0008ffd0fae298c3cd8ba503a20dcc3a986ff0292049c250814a829323ec514413d869205a2062c0c5000604f400087d7061a298a09ec0c5000600043eb813d060e1bd209ec00300021f5c062813d06263ff209ec34b04de00043eb833d027a038617d80e0827b12b433d40c58002000c3eb8149027a298c0a681d1093a3b5c37f8753018a000400187d7029204f4531814d03a2127476b86ff0ea61bec3c58129155a407c1c8414d8006000409e8a630fae07440a4814d1dae054e37f8753018a2a020a4c38d14f904f606f8001000609bc7df87f1027a05145e3814d095a05220a6c7d713e212741c641499b9e31ec68f8db1077a268457b823f0d1e36020a2c1d906ca000c2858fc520922f1c28e836a827b09bc4b9412d83a240940a641178a8a14f469c410d94462a4a07dc0df00d103e669183c31a3503ce2868d4881db0d441ab83651009039671984291705015676880c900aa0cba06cc5a30b0a1712061c0c3113a250a061c31305fa23f2060c28104ee170413640b7863a05f2059c03118010276236803502a5022e00081171175020e15d895480ef074c0a4406d842e087432d405f883609a420e405d84360874675401b836a06e441b40038ac2000c7e2808301be000406683b5003631f46918b330ece1ba4020813d1b050106017823f1f29006e0018fc50036020c06f82ad00ee154c00183b5011600c429e83890eba0124041804100063f14686806d1a2e2d2c03b81df0036037c06d805d00be00042a3813903c615b4292852d0a6215ec13b871105c21ff41bd85e907662bac68e85550ab5022e10c807780063f1400d808301be000406683b518ae04f4044406d8036020c0018fc500da33a46ad80df12ee0e3c07180db00ba017c06683b5011601dc6ac840b2089022e62b80cd011333a46a7823f00e6358429f8f2280db000c7e2801b0106037c156838f00063f1400d808301c6036c02e805f076a01b418e8077071e021428c8b330eba1da460c82191b75021668d8031013901de2be81e901121ee473e873900523d2c1fb80fb0f1101b60018fc50036020c00083b500da01cc28c8077010a08640538d18810b000c7e2801b010603341da80851a4501b604180031f8a210c67d40038036020c06f800318fa315c10c84f51889000e06f8083000601b427a883080db000c041801b00da022c12284f5013f3afc691408b9baa358c10c84f51a4901b604180cd076a24cc03684331b8501b606f808300060ed401880cd048a01b415087df1a36296c204808b0112161c3dc859907ea09bc203868b09da0d62036c003048a017c02e80db01c6020c00d8041063a0ed4499803107121d740f484f51a46343467485530116022401480e500d9022e06f8001174d01b600f80fb051617a468e40038106010400d805d00be03341da808b013e000c036807500e201bc49983890ece1ba404b80b3010602dc499801b0082017c0f4805d00523cdc06f881d01c6036c06c8663018239f46de85951b7503063348345068202d406080c3024206ac3ab836f117225e408186de81b313d40b580830036037c1da80d906b209bc3dc8403135d03661508a4100b2265a061c1c9039a22e2060c36106ba2612059c0e301b6022c0f4809f00da00a403a80b701f603b4066800312660e243b386e9012e3cdc03780710012207400080b30cae23143ef898b068a07240938361139206ac19e875716fe2652059c93307121d843d8875d0f06033406080b31a46346c6928a6b1a3a1f1c52d8409088d02ce49980b31dd103066dd8d590432346205bcf93179102ce06684330759027e06680c08117033406080cd00e635fc6c18d850a7a175421940418036020c06f80e301b6017402f80cd076a07ac04f80410166022c05b806d00520e5457c8073173102de61280b6818324cc79140b797f23c8c156408b984a20c2020c0df0082020c04f83c903d6006c07180db00ba017c201831d072a00a4061808b083e1e4406083eb11363e2c36b81fb12ce28c2045c1eb01b6038c18e83950052037c05b83b3036a149c045832d05661312061c05f03d6017406d80e3063a010406f83c900362e0c1cf80b712d60cb418e80e301b617c406c40b783d602d433480b68183010404f80df0806020c1e480cd08120e7c3c8889b1f1631ec6e887d31b7102de05b8b830f660b9a05bc0d91f02149c2fa848d0765027e05b80410036017402f831d000204f406d80df03d6038c1ca802901820004045809f04de03cc68286e30b5a066c0618b83076503ce3a186890c5503060f58669065a022a05bc001014f15ec09c409f872a00044ac890b1706036414b851f0c510106020801b0106017402f83b5013e029c6128518814f036c07180df019a309405340b383d63e4c04488e4814f07ac3c782ad072a00a40368089128e029c0608d22814f00bc12280950dc21ba43b487b7014e35846d98c191b75029e10c85151ab1027e0248040813b348c68b8ce91a3214f405340498afa000409c40418036020c02e805f076a010406d80e31f8a037c066878f072a07ac01482ad00da0004018808513e6348c67d8d1719d2021c29e81e10aa20124405822d0eba) (ReplayFast.packedGroup 6 0xcac044800300020cd47d0827713ea3e14310815e810b3f142b08069076a0f2419d8085064e1d743b4830d1ac236cc1e88c19081236ec0d18f42864f15847e2833b010a01a41da8329055a1bcc3c38b3305c221fc2368caf00763a541938060861b15847e2833b010a01a41e483b506520ab41a28f4b03460d4c7a182171ad2359420588851242269c186830701222954500834912bd0d162b08fc50676021403483c9076a0ca40d1868f06a621643c6834486a733dc69583d108123d0c34c434590b23ba219dc3370a31088e34289e4810b01a419d827b0b9e09dc1da8fc50ac20ca415680310a7a0e243af877d0db21d7470c83c903461a3c1118085081210b2111c05d043a086c2a88ce50ad618c418988f313ea2344111833d12010cee03483b51f8a158419482ad006214f41c4875d1c320f247a581a31e86021402e821d043633b42058f8d124233941868307166e295419e8a00810b3d0c04282191aae35642058f8d110a269c6a7809103de2cdc4af834314010cae33a8d648047008c80942ad86560ab219bc337042e08746b743378e9e33ba197c32f042e08746bc432b8656085c10e8c5e866b000413b834b0b590cbe6a6821b19f10cae628821b187d0c760da824e82db0c740b640b9863a02e20afc31d02bd0c9e18e887c86430c743ec42f7863a16da172c31d07310b8618e857685b30c742bc42d7863a193a168c31d14210b3e18e84ea85930c741d842c5863a1aba160c31d13990af618e8a0e80fb0c7403e411b863a046a15dc31d09890ade18e839483030c740c042b5863a275a158c31d16c505fe18e817e854b0c742bf4297863a0fb214ac31d0f550a4e18e8aea851b0c74351415b863a056a145c31d0c9109e618e867684db0c7456f4269863a121a132c31d0735095e18e893680af0c7402b4253863a1c4a128c31d0b3d011e18e8046800f0c74003424f863a143a125c31d0a11092618e8504848f0c7427e423d863a0e0a11cc31d099508ce18e847484630c74234422f863a118a115c31d08b5089618e840c84430c7415b421f863a0a32087c31d021d02d618e80b48427096c7e3420d84c23262103c9f1040e128c24e8ab4840f125449a41fb863a292a095c9631eae04ac55b41f3933626742f2899e83d300ec70641d183a21d620f0ca2f203641ea0efc7f100021f3a0e9cf6b075907360b581cd12460f6447041cd82060414501409d81ce0a9404e41c9863a11e43ca41c39e9609da02fcf4b0f72017a0cfc2411f6103be18e825915aa09dc1bc837b0036046a013c02710e20e9a064c53d0a5502e62a387550fee0e0a044c26d019240aa02cc0df000600040668519055a00c4077853d0786070c3ae87691c3201640248089043233ec03984e902d6067c05c86ab0d1216b468283f7171a02120cfc04919f6037c001840901920f447c682771a2e3464011805107ee019c01d86aa80b30f0c01880cd128e016452d8409004903be06f82ad0f1e000c6498bc7205a036c07180cd039a01244a389e9033e101c20181c9007603ba0e4cd2300621e3c0e486af14a211120e6cd230a8a14640188d83029201cc7ca8f230dd2305c3128767112e176452884791f55067e69180df055a000c64980cd128e0f6c4f489471a4614641568031182e189444b81970392111419b8ae114a2067c43f41c9854221447f38325065a1c0c6c141c396660e2429e8d22832f065c65941c1945e1f420dfc04f087a000c75341b98d9a3b0a0d5c575041a384c70e419f88f2067a0d0ca1b0f21067e3e4801f20d5067606f81a28337191c4444191879605f601e80511f0e05d6001806082db0adc82440ef81de0b420b4c8bb119e245c48f88a510ca23fa0b2cf970265058e377898082af16d412b41558be21a1c3d0401b836e006a01fc31d007d054e00187ac80970c74025405380a609920a6c54109e104ce1b289aa825f151c3b640f9868209da070c00300cd008e07c8001133216b4070802281f303e452186850b5a29cc4cc88810b160ddc13889d11de602bc111812f0692256c4f782491de904be4cc858b13fa3b540f78d09048e33ec391821b0e5a094207cc6850b5a2664440858b067a0cfc4fe895b13de072c125872904e21bc45a089d0804716b41a589fd068224540f7830714860ddc13789d11de6008a070c34b1da903162b08025829a031407c86210002000c3f887d701be038c18e8155036a04cc0979049178e40b41688025080e100c263815304de1b3c3dc857f0d0e0fd43008ae301c21fc438387d51341054e00087f10806101c09781210c421f5c53182f703a2054c32287850d72134c1b987530dfe29ec1e0814a82a704842498204804b031418e8155026606d409080db01c6053407c8621000600043eb815702be298c13b81d1004a0bdc2498c1702a6052a012c003205a000415785471a0a1b8c012888f082d057e00086cf15d5055e1d78381055e34120aac0df01f2031400080030fe216dc31080030002324c5e3815509221efc1d788ef0a4a14cc68286c71369055613c890e829b031407c86210002000c3f88369026a0b945c183ab14ba17ec07e804f056a038c06d82bc81f3031400180f907561e8c093c003096903e600180011ffa03143f887d7019a037c5e3812704de05147b3814d094e23ec17f8c170fc203e402883af00ce)))) (q (q (ReplayFast.packedGroup 6 0x101c1a0832d0506009c0b98a69106105ce4a588bd12fa2644081873d0555029e0e982b31ed60d0458d85f1053600447bf81730d0a0cb40d888310d0e007c1a38325148e39147008f0d01363ae405341d385663dac1a08b1b0be20a6c0088f7f02e61a1419681b11062007c1a383250d0e291c7228e010ce608f404d8543014d06c61598f6b068207da0b9c5f105662e3c0cc86850133094c0b14085929626444d6897d1352021404c41678be20acc308416382c60d0433e82d482c717c415980cb12920a72078c1c70421032e2f8834f068e0a7400c8b27069a0d1c07885f1069e1a1c49581b1155e0a7400f80cb0a8639f414c80a105b60302065c5f1069e0d1c14e82990032007c33e8673069a032c58f82d3059e0b44060804d84c601344b640cb868e17c41a7829d01963ecc34383fe823b096c11a40cb8d0e10141a385f1069e0a740088f7f069a001c2f8829d003e3c3411d830b01fd01362df80ca800f1a142fe860302c6001a009c6f30fed001e302867302ce06140bd8f990d8e028421b83470c06001c3108013046620840de858904b608c2003c34d0ce61a1c02680a102ce1b1c3108ef70c0a0b0c21b8007023a101c1f7400782f606143108173082a001c1324173a0f609fa0b3c3470c0a1b1c33984371ed6095c0b3868702d6074c0b98def1b5236fc6f68cd31be214ec04e417382e6181405082c3069a081c0018280840f10ac37a80bf15cd074e0b98605014218843d34173809a059c33982570d8e181405082c3068e10dc7b58621069a05cc431872b03ee074c3ef83ac83a71f7c4f485d512b905ce1a38f6b069a1f7c0e98be5054e175442b8da2809b0d3402680df0501059e33985fd0c0608f40b1c6a102b709340b3880e81a709747cb40b9901e1fdc13e404380861c2a051c0430da9028633e8673021d0226135811a810b2644176898680cb15ec2a380a2809b2824379804d00ca17f42cd86710171019602680010de601947de8e7b0eaa226c30e861f0c4215ec2ce80a91f66021422c8089014201ec71540a19ee2077c2e889f11675022602680651f7a188430e80010de61d542ce8fb31cf615ec054808508b22e02042c15d0895019602686f30d9a18ec11c80850172151c2d78039165a171400086f301b20e8c03240858c7617b4123404d870a1b3431e82390a8e1bcc2fe87f702b501162bd905307f60c5a021c04500a22c9c0214045901201142a5882710360eec02687690eba2cca022c163008a1da43ae80431666393c40d4045809a209a021c089008617dc02240438112011427f8501010a20540698685058e010c050881b102217643ae87830882178c38740d3810a20544118089008a118440880a18bde0b1c5e040859046022402280a108ce118440388110bde27844048085104d02864118089008a206427f8e750ec61e64273816b00c5022640c803109fe05cc40a8089104611b40698e70811305cc40a8541014220442f788190a0613fc41380851012081c403846b078a022440987851f361304551839f14f1081e0b98815104e021440480a1102217bc28084791f36100c54a4085903200c41dd808482e7209c0508811103213fc29e8207104611b40b881731709081e29e854710321a0c7c182071026418c1da83c50776201c404863f00a211e426182c8840f0fdc2bd83f3003e1e12050c46508861b6c3b180a1104d078615a81d59dd608f41ad41a18d0608f426f418b878a14f41c54085810a398a0b1c3bb104d034e3b1817120c902261ea876f1709021671a8b3c809b0eec59e402585d60214044802504de034c06d800301be07540b18067009a0bc411889af034217320b1c003178e00f419f82350b9a26ba069c003178e037c02781c11e0e41240ef818a804b0224042826f02c60bac04281a104de000c5e380db066e009478980d283430d243ef416380062f1c06f8ed903820c32069c089010a000c06f82eb0b9a034c3da84ad06922e0c0b14089810a0bac1a6826f0006037c00080cd1f8a34142d68ed9066e0ab40128409006202243da838710fe20d444d84a0810b1d14240855900062f1c64980df0de60bac31181a5001a00ec01e8855010a101c201852305420c9c0d080c50e960eac7f489b714ba0a5c10380eb0d6d06860f083df0416253a042c2eb0ab2037c00081a1010a0bac0018623034a003480c803b10aa324c1fb8835105e03142c6829708a603ac4f88deb19a6119453d41a18006188c0d2803d0076037c1af833b140e00941fb81a0864f0acc1eb430d8a4a1a2a03ac07300ea29c214bc4ef0b1a12b2149c93108322592014c029089a13520f1c10f0ca60a5a0e2c7cb0486091465041ab847e1e4a0afcd3f02e232a2053ccb71996331c61c81ab198502262b08fc50676000c06d8049014e0f0c1db832b011209dc0af81c506f6000414941c588fa12c20afc00313f2057a053cfc50ac2016400180a70ef2195419381c4814f036c07185610002008c05380b5061a078c13b430d8006036c00085611f8a0cec1a583491a0a2f9c18680c4864f188c0af430da00210741fb837f10fd029e0018bc71926012406d80010de6029c0448277069604f43718d05171a151c2a78700814f3f1419d80a707ee3f5406240a781be0004042c0a70801008e7e28561010a000c02c80db00920cdc01183c3076e) (q (ReplayFast.packedGroup 6 0x1dfa0e2c377106106ee04888890b1e22320d8c96f10f106ae2f989b2833f0884033419992c201ac0cc409f813e34920ccc1cd008d065e022846b008d061664d823f1b3905ee56b83d682eb13442014037806e21ca0b9c40108061a2427b41678a36149c30f850681bb41ec062400d802e003406e80df173e08820b1c23f101904be68681bb1a410476138833f0ef5046625a804481ff031444140ed8d620414419406782ea019a070c03d1d3e013c07040cb8ce2032a072c4b50942011206bc0450c4a31aa04cc09b00d6011a022c6d71b9e01146ae8219023901166df8dcf008a37442ea853d1c621b5c027850b1a3e2ccc3b087b101ad01160728045165a31ea022ce311f8a347c59987670dd21d7470b8045023209ec12680e50132360401b820d1b7e1b5c11f822903562df477489af149e0c946dc816b05420f7c10780ec81cb3f147d340458dae047436b812f18f600e40228e311b9e2ccc10c875d1aba386407f8a6f0796157c75a82b90b26177c072412f823201a471886d70a16347c6e782191aba02646c0823f1dd20a842ef804f05ae177437985930796157c2d5826c81af067c6c0906902f2035c1ba411d8a16347a08ccdcf0dae033428580df1a3e31ec08c853f0092360411f80731c623c8a08cc6d70a16037c00180011b9e36fc6e885d515ee38c44d140ff9b72102420f8f8d1e8a360207cc73b1a3902d60bd8185016903d60e287cb196208fc65d40d381be092a064c10f066208ba03ec28b031201f205cc7a30f5102ae20189608143060c3938adc808f33140558c39017232dc02380a1199902e627a8ca5017209040238cce817313d465280370a8a011c667857314a63332055cccd008e333c06487610f6200cc65b80ef0155018601e828f00c102ae659821909ea3292053c1930ff1028666780a100fe037c7278f41128a1f7a050c3c30baa14ec6528219166632cc3b087b1033e03bc65b40479f8a065c1068ccd013232dc0278fc5194a011c2ef8cc5014e084451780f1198219c41de8fa5017a0a84050823f1dd1029e1068201008e177c39f8099196e3f14652825f165a30e411f80ab076a029c06980bc81573f146528099196e30e411f8cc5199a0f0c064899901561d9c38c80b881a70a8477440a78a8e079c053857b0efe083c2d783a103c5029e6628cc320fa029a023c099196e3f1465280d301423334100823f01ea1cfc2d3804706b503d633c835a81a70ad42a3804f052a19e432085a90af6331406380c4814f08fc05389a70e42102c0d587e3198102e611f85450de615ec01b81f50542151c10780b904c202f415a85a9019719e408740bd8b4a094205cc04f19323d9c108812f0d2902ae61c823f198a00dc2a28cc308021a0c053871703ea0a8412840a78a8a1b9c3b287750082202c2138f8c81432cb461c40998092068c7aa40958bba177c1114089801a005c104844e810b197403484ab1f5501d63ce833b043a0edc195404d819a01d404a402785be02d200fc0d3045e007c08e82b6803301fc7a04011811217c41598199000600643a183790022093a00cc08900060a0413b8019056617c405386110b8202843168a5e80330acc343867d0d0a029c7868089004e17c40cc8673171e3dac1a3834101320acc7b5832d0be20a6c00c801f148e39145c786110a96000c02682c109160e7c75c847b07fe0f9404287150cd90136001804d20320302053c60301120acc2f881eb0006029c7b58341017217c4159867d004e022400180a705361a147b5801906821a1c523816301420f2c41c87e7080e244413e40a78c0619f433985f103d610dc32f8816811319cc04480a70cfa10dc01385f10c0607ac407867b04ed029e04480070d0e19cc34280270be20acc0cc867d1c022e3c7b5829b1c8a291c3f7832d002200641648f7f014e1864055894b013633440f940ab84a62aea053c0890d0e19cc34285f105660a6c0088f6b1efe19f400c80271c8a2e3c3f782c9065a38040cc8dfd117e029c4f882530665029e15985f10c320a6a044c027056617c40448f6b06821284308831f05e5022601385f10566066434386850112029c05082d305ba0b6c0b3854b08aa046417b80cb02c628dc0f4849b08aa147436b80ab017a252c4cd897b021207ca05ecabb065a3f7c7508379057502ae44a8c970dba3344154817112a20fe44a540a781120acc2f880a70c221a140b180270566146c2a580bd065a0d040558280817b17c430c829c815716fc24d85d115762682053c0890cfa17c41598673014e03e4356829d003203d407882e706ee2aa2053c2b30be202f40ad8a5f03b20d0415d4089804e0acc34385f10c5a38843d180a101fa1f743a184571d92104c19183aa804f03fc25a85f1004e19f434380ff011207ac0538673095a18b4050880f0a9e04d400082b30c860d7c52e882b038e03f4055845681ff000c01340ab81563b22044c6030969009e61280a7004e03fc34382b30d0a032c1a885f1053a03d40b18407033219f433982eb13ea188c1af8379011103fe34382b30d0a032c01385f1053a007c0b1867d0ce607ac07f823b0a3a160419040ff86a2101c1bb80fe804f009c1a086850d0e058c20380a7056619f433985f103d60c2c30180b9086d009e1a0832d0d0a1a1c0b1840701960acc14181b10c8620c401381728363) (ReplayFast.packedGroup 6 0x27400080a6813b13d400b809d1a360cdc0898149009e09c436880f0829313d401c809d002e0b0c00082d50d9a346c07ec1370f36068c0a4409d813a005c0898001033a0ca43fc83ff151e057c328409d813a17044b984f51a36083419b409d89ea34dc2368017041e00040d08d1b15260ffc04086f31e8200340b58255013a03f468741a1802e415c0d0409389ea005c69d801701262cb40e3c22f038d083e29f820e838f071c1da818e838f13d40e3820909ea005c2e7809500622fe41c487610f6208c40c18df51a7608746e142319db63402117c973038f13d4017414d943a2b72017c27100f2005c0c783b50b9e02540e38dc31a360804017814d067615cc12c8d7e838f086c138830f002e09c40e3421b802e06e2100ca171b85071e4db80ef00f20cea0d0cf7515e902562b08c9118f2087462480e1012903fe1da8f8700e9025610d8c5c802f063c0d080050bbe17742b080510de6005c100855f145e0b5c42f81c7083e112200bc56100a23f1434286f3012a3ef43aa88390b3a15ec07f80170ac20d2427d810d10fd047e117890d14ca3fc408f422f840a0a1c49e41cd895e0732116c5f90d1508ae41a8b8c830309e40c084f68447150429e8df483bf28bc19d40b594da01e405a80751f0e20bc19d40b580ea24944208a5703be02fc70d85c30aae088c44d894f17ce2a4c5028107060602d40234223924a3a0454d8311044208342188b8314590786035804703c20a4a110c49b0966011210bc30113010846478893e830f061c55e40b5816a0662107c53b1a75082e2b0833a8047008c023420981de25cc19d40eb8da203aa103c05100cd07ee0228def043635b20fbc00301c605b20eac2b50a8e07520fac66f1a4907ce15482a3197d07be342825083d71e0440040178eb61d54453400f802e003c03341e985421c220f1c2c703b107867dc8105020e254a0a8c925060e0bec4f3414f8636011a054c83306262262043c08713b202a44dc4087810e25940f08ab903c62af40a8814f0c9607ca0f1c34b03c1054619e8a488153021c519896503c2224449881e315720d2c55e81510b1e2adc05482cd1d962a92054c0a9021a13ec2d68c9a83c3021c035893112ca282c081837703d1021e0438875069221ec55c8781069a224c453837703e9021e1a68349141626e40f78781010e07ac0f041f5952240ea0f5cab909722a4c367833f04f607ac765841f0b96188c1ef810f045619820f9c8911e5626e20f5c2e9050907a63c0804683cf239c17d89ea83c71fb44f141e18fbe346a0eed00f04ed023e047822c81ff107c13b40eb9076178205dc25507fd021e18c8b7080eb0ed403480df076a158403a81e103ba000407f80bb010e03ac19d8bc7041a131c11e408781be078405d840708060ed4000856100ea038c070816d028a021c2648fe91306256205dc4f503c6158403a81dd01d602ec1f88fc90b0608f205dc9250f3a0ed4000856100ea03fc0f08c1701be033410e83070175078e1da8bc683c300140754075a0f6083460b84f500e907761da84b501d5020e269806d0105076601d8f9900cd074e7488044839b125c02241b185fe13620d6c1b112c1068600283ca83130de413e418592822474463417782aa11b407a415f86fa01e20aac693030a09041228c6c829302242dc412f81f20624064412d835e0c7207cc0df0ff103de07b81cc803706b400d40f38a7a294a074c32f128d0366181812c8193037c13440bd8ee63702042c36705b60322039c0f91a19008e653821d19ad002e023800b043a086c64f400b995e085c65a40058a8e001434281e0800b002c00280228017000437980050a8e16942ce80690bbe17741e4822b01b2171441084f8800b1a140058b2d03ce151c0328001000a02147c140658dc616b468286c4800b0014005804f00ce003c7aa802b165a08340df80e103ce151c2e780010bbe01a42b0822b076a0f24039857b038e01940fd854d017a0a84159812f096e279431880e9026203ca074c21d01d204460888ce308c2336a088c46d109d03a60a489b915b603a40888c730a8a3a8c17d84e0822308fc0888d9a829332e461d823f137104be27286611e960cf425240f398fa0524774407380162cb41068072800b002c596820d00e603cc005804f00ce00ac596820d037e03840f385470af616bc2d485cf0002177c0348561038e02f42a682b305420ed429e8131071218c43ae8f830e6e3a1c0978005186a312c62181dd188904be6568d211a22077469f4005800a1aac0af817105fa0a246514005876a04bc6868005194504be1da812f008e32a417e8288825f027409740f380162cb410681bf01c2151c0798d49195e11b4039857b0b5e16a40008069076a02f415982a102ee344a039c40103a5002e0278067001e3d540158b2d041a06fc07081e70a8e1a0c170825107ee0a840d085cf0002177c2ce80690ac20b944a783b5079218c4042854d03b2078c6288d2b1a1232bc6988d4100e615d423281550016344a0f1c04f00ce00ac34181e705c2094410681a10b9e000403485df05ca16741da8631129e153409841d982623ba42a28b3315b61d740aa873703b231f461d81dd18e507662a28149047e32e40ee8d7a83431a0c37182b503410016189800483a71bcc2a38fa50b5e0b6420741cd890a2a347b141c78456))) (q (q (ReplayFast.packedGroup 6 0xf040028d44818301dc0078003192640b403e809d016e031413781c100b102f603b800f0006324c816807d013a02dc062826f03822e0c4898058816f038c06280030fbe00f40be816d0a6e03747ea9077099a04f204ec07d00ee000c110849b096602744c78918813b031413781c100ea05f43da407d800601f4240822080fb01f4093848101ad01f603b80c5017e200c03e82771e9605f400180210232037c00180011376237c02c407d84ee107c001902d00021b8c3bf407780fa01dc0018001205a027405b8a2103be09bc20f85cb0da60a94087833b0abe3b4409a8e3305ee089419c84cf0f5d02de7a581c106750276001803d02fa0694356907a80fb01dc00180e300fa09bc7b3833b02fa05b483d81b50d5a10e425a81fa80fb09dc7a5817d0c2a0cea03bc09d0002000c06f809500ee1e6c6e08237010201f428540778006037c03b800104de3d9c05b807501fe159c5c68dc11a0a1fd445a40b78006037c000833b1f8a05142d986a91be902760018077075601d454185651b82008401283130ef209bc19e8168811312d43824081812a08040248dd280ef158427a8001138201dc03fc0df013a26da03bc0df00ee00044e084f50676013c00282d70092374c012868502720dec1ac83550b5a15ec1598ae302e501de03b8001138209bc4b98081011227b400089c11f8a037c00180ff012a246c543831300fd0226000833b0412037c76c8d05136d02061a5826f0fbe082406f8685136d01de2b0800300ed01f603e851d03f201fc23b81f680ff1fec6e1407d8ac201242a480df1ba501de00084bd00fd012e2ea81f0805300e4103400d801a00a4015804b026e063c00b804b058600a400681910056000436881d703461c241cb82d10192047431a404b831e00340c8802b002e0004022804b04e2075c19f81a3019208d40e28e9080970034014802b002e09dc2e08f750c1d00ae00b8638801b005c16180290fbe00ac00686d104e2075c19f85e10192059410685cc801b063c1e481c3005201dc09b800d009606d40d7802b00521f7c00b80010346034c116883080970034000802b00521f7c00b865d034600bc13b869f007e08b412d817e807f1264418400d8002073c015804b001a1bf43a986ff00ee00a43ef80170586124c09b892503a2052c090803f145a0b9c12c8276807f20c401c807c801b003401f8a9c801b01dc00680290c1d003600b82c302260032025c077002e0b0c0898a5700960034533404b8002295c03b84930cc629947f8804b017901de366802e8057063c2498029002e00ac366855520ae28344e2807713261afc10b89bd1856230a03bc0170056415c2dd9059135e00040eb81a301921a2a015c017000226bc01586d103ae26fc2f081a3019216ec345400d843e13cc00684ae805700040148275039e26bc249802b0097063c00b82c307920224033803902ea101a014c02901d60d240788493069200040e7802901d603042578b8306da00ae4c989c3044e1d4c3e682f9131100a60148349018203f45c180eb0f3500a601580c101fa2e0c0c783490002005c014812f0a16147413b81a3005e403c35c868b14ae24940d487530dfe07445164029805603ac1a48029020201dc01d818f002e000403380b70096101a03bca9b14ae12ec49240298692000407e802b039e03045c180eb00522a6c52b89250d8606c45164029831e03f41a481dd00ee147400b811301fa0d0c0068193171620c2006c6f3002e0ffc20380810072003401483f480ef03040c7802b008a005c16180fd07921bdc5c180eb0692000437983e3069e0d0c2078f830c1609cc3df88eb024201dc26d80bb140d01de0e7811f0d1a02f41028077127d02f60e7890d14ca06c450f402b80021bcc07e8493002e068c015803b017a3a9a015c0010de6063c07e8493034619740608b83069203ac3cd8017076a00ac03380bd8a6e014405e402b808e124c150816b005600e401e8bf913d220c40cb818b068623b43b3823b01ce1c64296829f1b4e31c47168d0c826324cc3f240fd802e03ac25784970586011406083490f360d0c148883d05c503ae00b85a0818303ac06040f1861e074a075c0e100020d24596818f034609dc12f843b041a005c1e485a10842120441889af080e100c34584d1085d03060c780c1165a03841a4843b002e0f2c224839f01a218d418740d1808a20c430440c1809e1b3416b40bd8586123a053c0170585017602e83bb0aa204c200fc32d003d024e00b905680ff02f400cc019012613d405381c7002e228c03f80eb00f1029e04984f50032005c3fa809309ea006400b82c311463704422807f20ae03ac000803901f90276077833a812702741388079002e02740dc827100320c3c6e0403f8d9200be000801705a9006600c8017013a3b0c35c84f5005e0234138803f000208744c9887701a20dc200cc4f5013a00bc049807f04b6096400c817f002e02740dc84f5005e09c401f86f3043208746ad80391639024e00c8093007e090400b809d037213d401782710432354412f821d02fe0afc40f4019802e02742e08f7509ea00bc1388001003206dc4ee8b2d0181006600b809d0b823dd427a802f04e200fc0898001043a006432c881e813b13d400b82770da21784106820a807f071c27a809d194e005c0008513031a020401f83fe813b) (ReplayFast.packedGroup 6 0x3d200cc05300ae003403580190076008400e82710da2038c2de82b9135e3dc41e4809918ee015462b8c7500c218dc631406b8076008413889d50da2014c00b88291536038c15c89af170628b417e82031d7a358c62b8061048a33a201dc021003a0ed402b8053002e295c1ae800d015622a4492806b1266022c4148a9b0d86089c545803b107e02c40a180cf024a048c047408b807601ac492800d1152005c02980570156008400e8a5706ba2a2c54a812901b2050c502822701d62a6a035c84901d61fa202bc057135d01a6028819e80af003c02b806907e214742854069803a008202bc021003a16642b08053002e20c42e682b90126038c368884880a7158400680f8804f014c02b80270429019e4e1894b132626e405288c2805300a41e5405581ba20c407782ac805b05c40168ff68083192c3764013848a2b74020874d015e055c0e586908023176c545400780d20af4302800700d61a1c30185fd00ce004c0ad80690c86036c02a81ef00220d043ef8f970116417c0448177013b0eb44be408b880e027404580ba80d301a42b0889a80d301a4339825680d3180c2fe80db0d0e0abc30285070c46059c7478e7b0fbe01a422e887f08ce1ed2034c06909ae3eac6ba8c9307d23dc206dc0f10d8e036a078c001010d03b600c805a81c7005c2f040e182c62c1206fc96901bb0014078801701be037409a81bd0a8e2ec407685a881bb037c078801701ba1fbc1ad40dd81be038424180f101ba005c371854701c6182a070c0f1002e008406f85e706b5037e0f78fc501e2005c37180f101be038207bc07f06923d42070c0f101c203742a3860b069213dc0958561002e341433d8e8f10fd03c60f780170696016a070c01700b603841a581ee81c30384010801700b23b2c68280051ee102161bd8261010903b6217805881c71b3c306403792c226cc048803681c3005c53f40df802e075206ec01700b5036e017805a81af0f247a5403f801a005c41480e1041a1784368807f041a186c13b8259007d03460bf808a80f7212c67d401d81ae034400b89bf0b7e41641e5800d02fa0074022807b061e011400b8abb01de1ed203dc07b1711007600b905901a2007424b40d7802e26fc03c40d1802e26fc82c81dd095d03361bb80d303b203442c587df067e0d34007807f019a13bc307875b121e021c11d81c501ea07b4232821d1349034e2b0800c81a315841a6800d03f903362c587df067e075c1a6800f00fe076441e8077140e2fd406880d3019a20c2069c34d09ba0bac183830905de06141d288f681a31f7c0eb833f069a0554066c75b0329000e00180ec80c3000c03040a9800602a2043c003010d02ee37980ba8197000c1d440c980060622062c0030375030600181ac8143000c05040bf800604b205ec003042502e60018640816f000c0cd40538006014a05ac0031065027600189488133000c512408b80062eda044c0030e29020e37988dc8103000c288407f8006197203ec003050901de379824880eb000c52740698de62082033c6f30a9d01960018a9080b7000c1404059800609ea02ac00304f9014600181da809b000c4364049800621ba01dc003110d00de001888a8063000c435402597060ac422a852d0a3e14d44ba402392ba07cc0fa4021800601a200ac0170225000627a827106ee0084364801700020d2c1a080110ce60054416877b034608d425780d10e1221a42e64015802e0b0c1bb834d0d9209c43398341069600843798017043e043c0b285bd002a0e5c418809880431b2400b8ec30d4203e2001c561004a00840018023192600c400386050bfa06643f481510e8605ea018c0251526008c0288067007605f40018031006e2e4417b80f70912020a01bc0210006008c4fc86450d9e09dc0128c93006e3eac0a98a2700a900de00189f90c8a1b3c5498c93006e03dc09a82f508b900de00182f70fde243c26680b480630094549802300a2019c01d817d01c6036c00181c9095a11fc17b8b910222053c10e8e86804b00dc01180030062037c2019023080e00844fc80db004a3b4402d847f07ba0602012c0230062037c203817d0676016401286871c92031201bc0df0062101c201802302fa000c07180db058a122419d803701ae0f043da40378006008c244802113f225fc018805100ce00ec0be80e900b21ed40058141011500c60108003004627e481680df0002001444d897f051a0194682822a8047008401187df0c0e142a011c03700ea012406e822301be025401883890ece1ba400180cd067601fc0df88bb1336025c08280228093000c81680211136083425684f517060cec06285c30b8e253c32a8058806f01dc03a80df0042000c0008049000a1a247e2889b0b5a341406e83f7012a045c01b833b071202e43b386e9009a27c44c64077800640b406f800100ee1a14032407780ea037c001840714d90086010800300ee29842854077800601f406d80df0042088403b8089010203144018a1b00b2037c00084731d1e20c431680ca8113000c4d08021000612d406b407d80060084110807704de0d2c1a087df0ef63d9c02c402180ee000c010807500fa28bc1378480804300841a5877880fb000c03a817d066e0f040444077800601dc06280bf01be003c649902d00fa09bc0e08f13013a2e0c05b80bd018222d442d85cd0786)) (q (ReplayFast.packedGroup 6 0x84000867b000e23f2006c00d0042000c01d830700090036004858f01ba0044009400b86120012004c015001600241bb800303d20012005c0171341002600a83770042000c007867b0dde0012001c561001200540108001000a13d400880dd0e0a03a400d80030b1e0034005400380a62e0c001400b802a030c00582108037005400386cf0aaa00fa004c00f002a230c00482fb0626262433d89c280170c54005401989ea15840088091055a05ac07c400380060c4c17e802a802f0ed4010401389ea03a2008cb2d01ba004c00884028027004c8348011002d004e0088013002f005c0638060802f037459684f5136d004e12c805f15aa006c13b807300ae0dec0138132802313d406e8b2d02f200440f180f5136e003c55d8141007601d40a3846b095215940f64011838a0052006c34b00170054006800f00160bac0f3862302c1003e0008020801b002c33288e680171584505800d000a002c51a8046801700144ff802f0202002c64985671f562942006c00501c9002e00284f501ba18845e3800b0d9e0b444c080fb0389002e4fb851700130084002c005001613d406e8b2d01d1001600583b5000a00240f184f501ba17ac3ae8e17001a056441880ef01d100361508023001a31fc00a801706f60de4126801f1b0a20c4114400d864a01fc7f3400b876a13d4005812f001200142f587670e32078c3b087b10eba385c2a2801518fa38b4050837b06f20a84428801f1b05002e002807b0baa002410c8009076a00142f587670dd21d7470b84f500020cec1e5804f20d235fc0098b270129002600084f5001200a4622400983c6011c06e84f51a4a0234007800b001205ac08186ab0d0e0074464400989ea00140f18047000203746928045001e348c150808d1692002400a80cd013e01a2005c4f5000a078c023800101ba349401a83b50a820e2c3b0875d1c2e1d9c3748045001e348c0068cfb054202345a4800b0012163c00a80cd00d1002601a83b50a820e2c3af877d0ece1ba437c80011ef602cc04b800900e201bc085813f0276028c02186eb0eee03542ea80f3079615bc1c784110859002e3318d23011a01fc02380350a820e2c3af86d90eba38640b581030d560074005801101de3474686806d19d217a42b281fe801b1ec42a080350ae61c7c0c1802d060a090c7ca80330b2e174c0b7800d0081003e00080dd09ea01fc0f18047006a00141da8d250a820e2c3ae87831c321cdc0228d23001e002c68e8ea3002234344e58289093e0b2c2c98d1b009633a2008c2b31fce0e4c192871f19f5002e3c2800b121d003e02380351a4a15041c587670dd2348401681b319f6039c1c98d0c801712dc33f8d18800b00040f181968007006417d803c800313d400b8001007202fc03f8b270ffe0342000c5610016001400880250792005c7a58001001e0cec02c805b0b9a08b40014025800a1b942fb840680172cb400b83c91e960054000837b0022003c00284c7080e100c2b083c909a2069a000c0050ac200441e4800f002e005405c8f4b00fa13d401280010676013c596820d098e0a52000c01500b200040058b2d01de03d2012c0f703b100060328001020e0d2402e40118022018406b8016802315840768329012a00441a68007069606641a5803706120302008c07f001e001419483c9002e3d2c012801100fa01340eb8077069205740ec8051151218bc024404d924a018c0868961020a3352008c09500aa24940358dc11b86019c03c8011009901ae1a489f4804b0f24194802480ab00dc4928961135e0c4c0358dc2804b17dc00b8f4b001e001404a84fb1722075c1a4819f00a201244db8201017a1ce40778f3d02a200945c04049802e01fc19d8085013900fe0c3858f00a9007601f8091115e163c00e403f8092163c01f40038102011c000c0010005020600080a880fb0004043407b80022ae203cc001035501d600080ca80e70004064406d80022702035c001018901a6000882480cf000405b4065800202d2030c00101110176000808080b7000403e4059800201d202bc00104cd0156000872a80a700047f0405180020192026c001153100fe000804c807b00044a0403b800224ea017c001142500ae00088f8803b00044554019800228fa00bc00100b10056000805a801b02bc0568ad8800300343648001005d003600a8377002a09c40068021002e014c20187b90da2038c15c80190b7616f4069801d001e01fc2b88f5100560f2401d84af01d607942e680d30136002a01dc00f0042029c029801710522d1404188b5007a1732015c271001a008400b805308061ee436880e3057216f400e83cb1ee200ac0be8e21022a22d200cc00d0042005436880e3057216ec069801d076a014c00b800f00fe15c47a8804702621d9c38c84f5008e09c4006801700a6100c3dc80d30e0e26e44a582ad14a229ac08480e0802b01e4069800d002e014c010840701be100c27b84c9002a12dc26d83b50b9e00640e6803f00fe018c0348277008e00f412689330fca03a4156875d029a1e0c033807b048a0e4c53580728033034c07581e0802b034c0288021002a014c2e782eb090203ac31886cd043600ac0f587df03b20f2408d806d028e002c02e901c801b158400c800d15360c4c492400d80a6005c0758093124a003c0ec8a930fbe20ec00689af0a42) (ReplayFast.packedGroup 1 0x2b08021000a00040018307006100060108003001600540048019001a0084001800505de0c1c0008943069a22b2000c015001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26206 : (runProg 6 (evenMask 217) (s26206,get4 s26206 0) p26206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h20 h34 h38 h48 h68 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s26206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4114 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5551 u38 38),Z917,Z917⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6620 u116 116),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,(R u122 Z2998 122)⟩,⟨⟨(R u65 Z227 65),(R Z4859 u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5783 u48 48) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2225,(R Z7002 u104 104),Z2225,Z2225⟩,(R u94 Z3219 94)⟩,⟨⟨Z459,(R (R Z4993 u38 38) u76 76),Z459,Z459⟩,⟨(R u20 Z1405 20),(R Z6075 u104 104),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7195 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3437⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6246,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z7429,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4442 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5605,Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z6668,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3050 127)⟩,⟨⟨Z288,(R Z4909 u76 76),Z288,Z288⟩,⟨Z1288,(R Z5816 u38 38),Z1288,Z1288⟩,⟨Z2256,Z7038,Z2256,Z2256⟩,(R u127 Z3251 127)⟩,⟨⟨Z512,(R (R Z5021 u38 38) u76 76),Z512,Z512⟩,⟨(R (R Z1445 u76 76) u84 84),Z6120,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),Z7234,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3524⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,Z6320,Z1797,Z1797⟩,⟨Z2790,(R Z7571 u104 104),Z2790,Z2790⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4606 u38 38) u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1083,Z5652,Z1083,Z1083⟩,⟨(R Z2104 u33 33),Z6902,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u122 Z3110 122)⟩,⟨⟨(R u79 Z340 79),(R (R Z4946 u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u122 Z1330 122),(R (R Z5857 u48 48) u112 112),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2326,Z7109,Z2326,Z2326⟩,(R u63 Z3269 63)⟩,⟨⟨Z581,(R Z5054 u76 76),Z581,Z581⟩,⟨(R u94 Z1530 94),Z6175,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z7280 u116 116),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3575⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 Z1829 34),Z6444,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u127 Z2841 127),(R (R Z7670 u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),(R (R Z4712 u48 48) u112 112),(R (R (R u68 Z188 68) u76 76) u84 84),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5743 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u34 Z2141 34),Z6930,(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3175⟩,⟨⟨(R u88 Z393 88),(R (R Z4970 u38 38) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1388,(R Z5942 u116 116),Z1388,Z1388⟩,⟨Z2358,Z7165,Z2358,Z2358⟩,Z3372⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5161 u38 38) u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6212,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),(R Z7340 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5509,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1901,Z6488,Z1901,Z1901⟩,⟨(R (R Z2906 u104 104) u116 116),Z7789,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4176 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,(R (R Z5562 u48 48) u112 112),Z960,Z960⟩,⟨Z1977,(R Z6632 u104 104),Z1977,Z1977⟩,(R u122 Z3009 122)⟩,⟨⟨(R u65 Z239 65),(R Z4873 u38 38),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,(R (R Z5789 u38 38) u106 106),Z1259,Z1259⟩,⟨Z2236,(R Z7013 u116 116),Z2236,Z2236⟩,(R u94 Z3223 94)⟩,⟨⟨Z478,(R Z5002 u76 76),Z478,Z478⟩,⟨(R u20 Z1409 20),Z6084,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7199 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3460⟩,⟨⟨(R u94 Z711 94),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R Z6268 u104 104),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2750,(R Z7461 u104 104),Z2750,Z2750⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5613 u48 48) u112 112),Z1044,Z1044⟩,⟨Z2040,(R Z6691 u116 116),Z2040,Z2040⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z297 u86 86),(R (R (R Z4917 u48 48) u76 76) u112 112),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1302,(R (R Z5824 u48 48) u112 112),Z1302,Z1302⟩,⟨(R Z2268 u48 48),Z7047,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5027 u38 38) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),Z6140,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2532 113),Z7260,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3533⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5383 u38 38) u86 86) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,Z6331,Z1809,Z1809⟩,⟨(R Z2801 u86 86),(R Z7613 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4616 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z5689 u48 48) u106 106) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2109 u33 33),(R Z6910 u104 104),(R Z2109 u33 33),(R Z2109 u33 33)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z4951 u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u122 Z1334 122),(R (R Z5864 u48 48) u112 112),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2330,Z7113,Z2330,Z2330⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z589 u4 4),(R (R Z5081 u86 86) u106 106),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u94 Z1538 94),Z6185,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2574 113),(R Z7287 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3594⟩,⟨⟨(R u15 Z759 15),(R Z5416 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u68 Z1853 68),Z6462,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u127 Z2850 127),(R Z7675 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),(R Z4733 u76 76),(R (R (R u68 Z192 68) u76 76) u84 84),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1171,Z5750,Z1171,Z1171⟩,⟨Z2149,(R Z6939 u104 104),Z2149,Z2149⟩,(R (R Z3200 u30 30) u58 58)⟩,⟨⟨(R u1 Z415 1),(R Z4976 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,Z6034,Z1393,Z1393⟩,⟨(R (R Z2372 u38 38) u48 48),Z7176,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3380⟩,⟨⟨Z669,(R (R Z5179 u48 48) u112 112),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6219,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2667 20),(R Z7374 u116 116),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z6583,Z1911,Z1911⟩,⟨(R u49 Z2932 49),(R Z7815 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z5577 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2003,(R (R Z6643 u104 104) u116 116),Z2003,Z2003⟩,(R u122 (R Z3015 u106 106) 122)⟩,⟨⟨Z261,(R (R (R Z4885 u48 48) u106 106) u112 112),Z261,Z261⟩,⟨Z1264,(R (R Z5797 u38 38) u106 106),Z1264,Z1264⟩,⟨Z2241,(R (R Z7019 u104 104) u116 116),Z2241,Z2241⟩,(R u63 Z3235 63)⟩,⟨⟨Z484,(R Z5010 u76 76),Z484,Z484⟩,⟨Z1413,Z6095,Z1413,Z1413⟩,⟨(R u49 Z2514 49),Z7223,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3467⟩,⟨⟨(R u94 Z716 94),(R (R Z5364 u38 38) u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1770,(R Z6282 u116 116),Z1770,Z1770⟩,⟨(R Z2774 u38 38),(R Z7470 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3726⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4520 u38 38),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1064,(R (R Z5628 u48 48) u112 112),Z1064,Z1064⟩,⟨(R Z2053 u38 38),(R Z6703 u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3071⟩,⟨⟨(R u15 Z309 15),(R (R Z4937 u76 76) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1320 94),(R (R Z5834 u48 48) u112 112),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z7051,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1480 94),Z6151,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2536 113),(R Z7269 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3539⟩,⟨⟨(R u79 Z744 79),(R (R Z5387 u38 38) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z6340 u116 116),Z1815,Z1815⟩,⟨(R Z2805 u86 86),Z7655,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3813⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1150 u24 24),(R (R Z5713 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),(R Z6914 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R (R Z4957 u38 38) u76 76),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1369,(R (R Z5871 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2342,Z7140,Z2342,Z2342⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z622 15),(R Z5108 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z6199,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2597 49),(R Z7300 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨(R u15 Z764 15),(R Z5464 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1886,(R Z6468 u104 104),Z1886,Z1886⟩,⟨Z2860,Z7680,Z2860,Z2860⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4757,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1217 88),(R Z5759 u38 38),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2191,Z6959,Z2191,Z2191⟩,(R u122 Z3208 122)⟩,⟨⟨(R u65 Z440 65),(R Z4981 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,Z6040,Z1397,Z1397⟩,⟨Z2384,Z7182,Z2384,Z2384⟩,Z3397⟩,⟨⟨Z689,Z5190,Z689,Z689⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6224 u116 116),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),(R Z7381 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3663⟩,⟨⟨(R u20 Z876 20),Z5532,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1920,(R Z6592 u116 116),Z1920,Z1920⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7825 u104 104),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R (R Z4036 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4400,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z974 20),(R (R Z5594 u48 48) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2022,Z6660,Z2022,Z2022⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z272 u38 38),(R (R Z4899 u48 48) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1283,(R (R (R Z5811 u38 38) u48 48) u112 112),Z1283,Z1283⟩,⟨Z2246,Z7029,Z2246,Z2246⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5017 u48 48) u76 76) u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1427,Z6104,Z1427,Z1427⟩,⟨(R u49 (R Z2524 u33 33) 49),Z7230,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3496⟩,⟨⟨(R u15 Z727 15),(R (R Z5373 u38 38) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u33 33),Z6302,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R Z2779 u38 38),Z7481,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4574 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1072 u86 86),(R (R Z5643 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2086,Z6889,Z2086,Z2086⟩,(R Z3094 u58 58)⟩,⟨⟨(R u79 Z328 79),(R (R Z4941 u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1325 94),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2300,(R Z7079 u116 116),Z2300,Z2300⟩,Z3264⟩,⟨⟨Z568,(R Z5049 u76 76),Z568,Z568⟩,⟨Z1492,Z6163,Z1492,Z1492⟩,⟨Z2541,(R (R Z7275 u104 104) u116 116),Z2541,Z2541⟩,Z3560⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u34 Z1820 34),Z6420,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u63 Z2826 63),Z7662,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4680 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z5723 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,Z6923,Z2135,Z2135⟩,(R u127 Z3163 127)⟩,⟨⟨(R u88 Z382 88),(R Z4966 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1381,Z5906,Z1381,Z1381⟩,⟨Z2347,Z7159,Z2347,Z2347⟩,Z3320⟩,⟨⟨(R u79 Z646 79),(R (R Z5144 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z6206 u104 104),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2633 113),Z7335,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6480,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2883 u24 24),(R (R Z7779 u104 104) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3868⟩⟩,⟨⟨⟨Z218,(R Z4817 u38 38),Z218,Z218⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5769 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2217,(R Z6975 u104 104),Z2217,Z2217⟩,(R u122 Z3214 122)⟩,⟨⟨(R u65 Z449 65),(R Z4988 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z6054,Z1401,Z1401⟩,⟨(R Z2398 u112 112),Z7186,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3420⟩,⟨⟨Z702,(R Z5329 u86 86),Z702,Z702⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6234,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2731 113),(R Z7395 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3688⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5539,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1959,Z6608,Z1959,Z1959⟩,⟨(R u113 Z2956 113),(R Z7837 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4080 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4116 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R (R Z5552 u38 38) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6623,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,(R u122 Z3002 122)⟩,⟨⟨(R u65 Z232 65),(R (R Z4864 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5784 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2229,Z7004,Z2229,Z2229⟩,(R u122 Z3220 122)⟩,⟨⟨Z471,(R (R Z4995 u76 76) u106 106),Z471,Z471⟩,⟨Z1406,Z6080,Z1406,Z1406⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7196,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨Z708,(R Z5337 u86 86),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6248,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z7431 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4444 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5606,Z1025,Z1025⟩,⟨Z2029,(R Z6679 u116 116),Z2029,Z2029⟩,(R u127 Z3051 127)⟩,⟨⟨Z291,(R Z4910 u76 76),Z291,Z291⟩,⟨Z1290,(R Z5818 u106 106),Z1290,Z1290⟩,⟨Z2257,Z7040,Z2257,Z2257⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6123,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2529 113),(R Z7235 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3527⟩,⟨⟨(R u15 Z734 15),(R Z5379 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1799,(R Z6322 u104 104),Z1799,Z1799⟩,⟨Z2791,Z7573,Z2791,Z2791⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4608 u38 38) u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,(R Z5663 u38 38),Z1086,Z1086⟩,⟨(R Z2105 u33 33),Z6904,(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u122 Z3113 122)⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1331 94),(R (R Z5858 u48 48) u112 112),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2327,Z7110,Z2327,Z2327⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z586 u4 4),(R Z5056 u76 76),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u94 Z1532 94),Z6176,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2548 49),Z7281,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3579⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z1830 34),Z6458,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u127 Z2846 127),(R Z7671 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R (R Z4716 u48 48) u112 112),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨(R u88 Z1165 88),(R (R Z5747 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2143,Z6934,Z2143,Z2143⟩,Z3177⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4971 u76 76),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1389,(R Z5943 u116 116),Z1389,Z1389⟩,⟨Z2367,(R Z7167 u116 116),Z2367,Z2367⟩,Z3373⟩,⟨⟨(R u79 Z658 79),(R (R Z5168 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6214,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2664,Z7341,Z2664,Z2664⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5510,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1905,(R Z6575 u104 104),Z1905,Z1905⟩,⟨Z2912,(R Z7794 u116 116),Z2912,Z2912⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4278 u38 38) u86 86),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z961,(R (R (R Z5568 u48 48) u106 106) u112 112),Z961,Z961⟩,⟨Z1978,(R Z6635 u104 104),Z1978,Z1978⟩,(R u122 (R Z3012 u106 106) 122)⟩,⟨⟨Z244,(R Z4874 u38 38),Z244,Z244⟩,⟨Z1260,(R (R (R Z5792 u38 38) u48 48) u112 112),Z1260,Z1260⟩,⟨Z2237,Z7014,Z2237,Z2237⟩,(R u63 Z3232 63)⟩,⟨⟨Z481,(R (R Z5003 u38 38) u76 76),Z481,Z481⟩,⟨Z1410,Z6086,Z1410,Z1410⟩,⟨(R u49 Z2509 49),Z7200,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3463⟩,⟨⟨(R u94 Z713 94),(R Z5349 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6272,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2753,(R Z7465 u116 116),Z2753,Z2753⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R (R Z4498 u48 48) u112 112),Z35,Z35⟩,⟨Z1046,Z5614,Z1046,Z1046⟩,⟨Z2049,(R Z6692 u116 116),Z2049,Z2049⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z299 u86 86),(R Z4918 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5828 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2276,Z7048,Z2276,Z2276⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),(R Z6143 u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2533 113),(R Z7262 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3534⟩,⟨⟨(R u15 Z741 15),(R (R Z5384 u38 38) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1812,Z6336,Z1812,Z1812⟩,⟨(R Z2802 u86 86),(R Z7624 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4634 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5698 u48 48) u112 112),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2121,Z6911,Z2121,Z2121⟩,(R u63 Z3128 63)⟩,⟨⟨Z349,(R Z4952 u76 76),Z349,Z349⟩,⟨Z1341,(R (R Z5865 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2338,Z7114,Z2338,Z2338⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z590 u4 4),(R (R (R Z5084 u48 48) u86 86) u112 112),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u94 Z1539 94),Z6186,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z7288,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3595⟩,⟨⟨(R u15 Z760 15),Z5418,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6464,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z7676,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R Z4747 u48 48) u76 76) u112 112),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1174,(R Z5755 u38 38),Z1174,Z1174⟩,⟨(R u34 Z2151 34),Z6941,(R u34 Z2151 34),(R u34 Z2151 34)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u1 Z426 1),(R Z4977 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z6035,Z1394,Z1394⟩,⟨(R (R Z2374 u38 38) u48 48),Z7179,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3392⟩,⟨⟨Z671,(R (R Z5183 u48 48) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6220,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2668,Z7375,Z2668,Z2668⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5517 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,Z6584,Z1913,Z1913⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7818 u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4354 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5581 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,(R Z6647 u104 104),Z2015,Z2015⟩,(R u122 (R Z3016 u106 106) 122)⟩,⟨⟨(R Z269 u38 38),(R Z4888 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1265,(R (R (R (R Z5798 u38 38) u48 48) u106 106) u112 112),Z1265,Z1265⟩,⟨Z2242,(R Z7020 u104 104),Z2242,Z2242⟩,(R u63 Z3239 63)⟩,⟨⟨Z485,(R Z5011 u76 76),Z485,Z485⟩,⟨(R u20 Z1414 20),Z6096,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2515 49),(R Z7224 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3488⟩,⟨⟨(R u94 Z717 94),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1782,(R Z6284 u116 116),Z1782,Z1782⟩,⟨(R Z2776 u38 38),(R (R Z7471 u104 104) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4538 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1065,Z1065⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6704 u116 116),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,Z3080⟩,⟨⟨(R u15 Z315 15),(R (R Z4938 u76 76) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u122 (R u94 Z1321 94) 122),Z5835,(R u122 (R u94 Z1321 94) 122),(R u122 (R u94 Z1321 94) 122)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7056,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5041 u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1481 94),Z6156,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2537 113),Z7270,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3540⟩,⟨⟨(R u79 Z746 79),(R (R Z5388 u38 38) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z6344,Z1817,Z1817⟩,⟨(R u63 Z2814 63),(R Z7657 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1151 u24 24),Z5715,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2131 u106 106),Z6915,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4962 u48 48) u76 76) u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1371,Z5872,Z1371,Z1371⟩,⟨Z2343,(R Z7153 u104 104),Z2343,Z2343⟩,(R Z3316 u112 112)⟩,⟨⟨(R u15 Z632 15),(R (R Z5111 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z6200,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2598 49),(R Z7304 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨(R u15 Z766 15),Z5470,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6472,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2870,(R Z7682 u116 116),Z2870,Z2870⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4764 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),(R Z5760 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2203,(R Z6968 u116 116),Z2203,Z2203⟩,(R u122 (R u94 Z3210 94) 122)⟩,⟨⟨(R u65 Z441 65),(R (R Z4982 u38 38) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,Z6044,Z1398,Z1398⟩,⟨Z2394,Z7183,Z2394,Z2394⟩,Z3399⟩,⟨⟨Z693,Z5192,Z693,Z693⟩,⟨(R Z1629 u30 30),Z6226,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2707 49),(R Z7385 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩,⟨⟨(R u20 Z877 20),(R Z5533 u38 38),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1922,Z6595,Z1922,Z1922⟩,⟨(R u113 Z2952 113),(R Z7828 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4406 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z979 20),(R Z5599 u38 38),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2024 u104 104),(R Z6663 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z273 u38 38),(R (R Z4900 u48 48) u112 112),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1285,(R (R (R Z5812 u38 38) u48 48) u112 112),Z1285,Z1285⟩,⟨Z2250,Z7032,Z2250,Z2250⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5018 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1433,Z6106,Z1433,Z1433⟩,⟨(R u113 Z2525 113),(R Z7231 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3498⟩,⟨⟨(R u15 Z728 15),(R (R Z5375 u86 86) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u33 33),Z6304,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2781,(R Z7483 u116 116),Z2781,Z2781⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4576 u48 48) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1074 u86 86),(R (R Z5647 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,(R Z6898 u116 116),Z2095,Z2095⟩,(R u122 Z3100 122)⟩,⟨⟨(R u79 Z331 79),(R (R Z4942 u76 76) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1326 94),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2303,Z7080,Z2303,Z2303⟩,(R u63 Z3265 63)⟩,⟨⟨Z569,(R (R (R Z5051 u48 48) u76 76) u112 112),Z569,Z569⟩,⟨Z1499,Z6164,Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z7276 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3561⟩,⟨⟨(R u79 Z750 79),(R (R Z5401 u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z1821 34),Z6431,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2834 127),(R Z7664 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4694 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R (R Z5728 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2137,Z6924,Z2137,Z2137⟩,(R u127 Z3164 127)⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4967 u76 76),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1382,Z5907,Z1382,Z1382⟩,⟨Z2348,(R Z7160 u116 116),Z2348,Z2348⟩,Z3324⟩,⟨⟨(R u79 Z647 79),(R Z5148 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1553,(R Z6207 u104 104),Z1553,Z1553⟩,⟨(R u113 Z2634 113),(R Z7336 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5492 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1897 u33 33),(R Z6482 u116 116),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2884 u24 24),(R Z7780 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4819 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2218,Z6977,Z2218,Z2218⟩,(R u122 Z3215 122)⟩,⟨⟨(R u65 Z450 65),(R Z4989 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1402 20),Z6056,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7190,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3432⟩,⟨⟨(R u94 Z703 94),(R Z5330 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6236,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2732 113),(R Z7420 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3689⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5540,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1960,Z6611,Z1960,Z1960⟩,⟨(R u113 Z2958 113),(R Z7843 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4088 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4138,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z924 20),(R (R (R Z5555 u38 38) u48 48) u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1975 u98 98),Z6624,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u122 Z3004 122)⟩,⟨⟨(R u65 Z237 65),(R Z4868 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R (R Z5785 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2230,(R Z7006 u116 116),Z2230,Z2230⟩,(R u122 (R u94 Z3221 94) 122)⟩,⟨⟨Z472,(R Z4999 u76 76),Z472,Z472⟩,⟨Z1407,Z6082,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7197,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3456⟩,⟨⟨(R u94 Z709 94),(R Z5341 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z6260,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u113 Z2744 113),Z7432,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4454 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z5607,Z1027,Z1027⟩,⟨Z2036,(R Z6680 u116 116),Z2036,Z2036⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z294 u86 86),(R Z4911 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1291,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1291,Z1291⟩,⟨Z2258,Z7041,Z2258,Z2258⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z517 15),(R (R (R (R Z5025 u38 38) u48 48) u76 76) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z6124,Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z7236,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3528⟩,⟨⟨(R u15 Z735 15),(R Z5380 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1800,(R Z6324 u104 104),Z1800,Z1800⟩,⟨Z2793,(R Z7575 u116 116),Z2793,Z2793⟩,Z3774⟩⟩,⟨⟨⟨Z88,(R Z4610 u38 38),Z88,Z88⟩,⟨Z1095,(R (R (R Z5676 u38 38) u48 48) u112 112),Z1095,Z1095⟩,⟨(R Z2107 u33 33),Z6905,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R Z3122 u116 116)⟩,⟨⟨(R u79 Z343 79),(R (R Z4949 u76 76) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u122 (R u94 Z1332 94) 122),(R (R Z5859 u48 48) u112 112),(R u122 (R u94 Z1332 94) 122),(R u122 (R u94 Z1332 94) 122)⟩,⟨Z2328,(R Z7111 u104 104),Z2328,Z2328⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z587 u4 4),(R Z5074 u86 86),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u94 Z1533 94),Z6182,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z7284 u116 116),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3589⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u34 Z1832 34),Z6459,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u127 Z2847 127),Z7673,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R Z4718 u48 48) u112 112),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1167,(R (R Z5748 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u34 Z2145 34),Z6937,(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R Z3198 u58 58)⟩,⟨⟨Z406,(R (R Z4972 u76 76) u106 106),Z406,Z406⟩,⟨Z1390,Z6030,Z1390,Z1390⟩,⟨(R (R Z2369 u38 38) u48 48),Z7173,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3375⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6216,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u20 Z2665 20),(R Z7367 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5511,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1906,(R Z6576 u104 104),Z1906,Z1906⟩,⟨(R u49 Z2926 49),(R Z7798 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4280 u38 38) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,(R Z5569 u106 106),Z962,Z962⟩,⟨Z1980,(R Z6636 u104 104),Z1980,Z1980⟩,(R u122 Z3013 122)⟩,⟨⟨Z247,(R Z4875 u38 38),Z247,Z247⟩,⟨Z1261,(R Z5793 u38 38),Z1261,Z1261⟩,⟨Z2238,(R Z7017 u104 104),Z2238,Z2238⟩,(R u63 Z3233 63)⟩,⟨⟨Z482,(R (R (R Z5008 u48 48) u76 76) u112 112),Z482,Z482⟩,⟨(R u20 Z1411 20),(R Z6091 u116 116),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2510 49),Z7215,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3464⟩,⟨⟨(R u94 Z714 94),(R Z5350 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6276,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2755,Z7466,Z2755,Z2755⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4500 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1048,(R (R (R Z5621 u38 38) u48 48) u112 112),Z1048,Z1048⟩,⟨(R (R Z2051 u38 38) u48 48),Z6695,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z302 15),(R Z4919 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 Z1315 94),(R (R Z5832 u48 48) u112 112),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z7049,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z550 79),(R Z5033 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1478 94),(R Z6144 u104 104),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2534 113),Z7263,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u79 Z742 79),(R (R Z5385 u38 38) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,(R Z6338 u116 116),Z1813,Z1813⟩,⟨(R Z2803 u86 86),Z7625,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4636 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,(R (R Z5703 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2122,Z6912,Z2122,Z2122⟩,(R u63 Z3140 63)⟩,⟨⟨Z353,(R Z4954 u76 76),Z353,Z353⟩,⟨Z1343,(R (R Z5869 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2339,(R Z7115 u116 116),Z2339,Z2339⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z591 u4 4),Z5100,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u94 Z1542 94),Z6188,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2594,(R Z7290 u116 116),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u15 Z761 15),(R Z5424 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R Z6466 u104 104),Z1871,Z1871⟩,⟨Z2855,Z7678,Z2855,Z2855⟩,Z3860⟩⟩,⟨⟨⟨Z194,(R Z4748 u76 76),Z194,Z194⟩,⟨Z1181,(R (R (R Z5757 u38 38) u48 48) u112 112),Z1181,Z1181⟩,⟨(R u34 Z2154 34),Z6942,(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R (R Z3202 u30 30) u58 58)⟩,⟨⟨(R u65 Z434 65),(R Z4978 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z6036,Z1395,Z1395⟩,⟨Z2382,Z7180,Z2382,Z2382⟩,Z3393⟩,⟨⟨Z676,(R (R Z5187 u48 48) u112 112),Z676,Z676⟩,⟨Z1606,(R Z6222 u116 116),Z1606,Z1606⟩,⟨Z2700,(R Z7378 u104 104),Z2700,Z2700⟩,Z3645⟩,⟨⟨Z864,Z5518,Z864,Z864⟩,⟨Z1918,Z6588,Z1918,Z1918⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7823 u104 104),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4356 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5582 u48 48) u112 112),Z969,Z969⟩,⟨Z2016,Z6655,Z2016,Z2016⟩,(R u122 (R Z3017 u106 106) 122)⟩,⟨⟨(R Z270 u38 38),(R (R Z4894 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1274,(R (R (R Z5803 u38 38) u48 48) u112 112),Z1274,Z1274⟩,⟨Z2244,(R Z7024 u116 116),Z2244,Z2244⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z506 u76 76),(R (R Z5012 u38 38) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1421,Z6102,Z1421,Z1421⟩,⟨(R u49 Z2517 49),Z7225,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3491⟩,⟨⟨Z719,(R Z5370 u86 86),Z719,Z719⟩,⟨Z1783,Z6286,Z1783,Z1783⟩,⟨(R Z2777 u38 38),(R Z7472 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3741⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4540 u48 48) u112 112),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1070 u86 86),(R Z5636 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,Z3091⟩,⟨⟨(R u15 Z318 15),(R (R Z4939 u76 76) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u122 Z1323 122),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z7065 u116 116),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1482 94),(R Z6159 u116 116),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2538 113),(R Z7273 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3543⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,Z6404,Z1818,Z1818⟩,⟨(R u63 Z2815 63),Z7658,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z5717 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),Z6917,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4963 u76 76),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1375,Z5883,Z1375,Z1375⟩,⟨Z2344,(R Z7154 u104 104),Z2344,Z2344⟩,Z3317⟩,⟨⟨(R u15 Z634 15),Z5112,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6203,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2610 49),Z7305,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3617⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5477 u38 38) u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6474,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2871,(R Z7685 u116 116),Z2871,Z2871⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4792 u86 86) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1228 88),(R (R Z5764 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2210,Z6973,Z2210,Z2210⟩,(R u94 Z3212 94)⟩,⟨⟨(R u65 Z446 65),(R (R Z4984 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),Z6050,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2395 u106 106) u112 112),Z7184,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3412⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6227,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),(R Z7389 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3668⟩,⟨⟨Z889,(R Z5535 u106 106),Z889,Z889⟩,⟨Z1923,Z6596,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R (R Z7830 u104 104) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4408 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z985 20),(R Z5601 u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2025 u104 104),(R Z6664 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3045 127)⟩,⟨⟨Z277,(R (R Z4905 u76 76) u86 86),Z277,Z277⟩,⟨Z1286,(R (R (R Z5813 u38 38) u48 48) u112 112),Z1286,Z1286⟩,⟨Z2251,(R Z7034 u116 116),Z2251,Z2251⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z510 u106 106),(R Z5019 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6108,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),Z7232,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3510⟩,⟨⟨(R u15 Z730 15),(R Z5376 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u33 33),Z6314,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2782,Z7484,Z2782,Z2782⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4593 u38 38) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1075,(R (R Z5649 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2096,Z6899,Z2096,Z2096⟩,(R u122 Z3101 122)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4943 u38 38) u76 76) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u122 (R u94 Z1327 94) 122),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u122 (R u94 Z1327 94) 122),(R u122 (R u94 Z1327 94) 122)⟩,⟨Z2318,(R Z7100 u104 104),Z2318,Z2318⟩,(R u63 Z3266 63)⟩,⟨⟨Z577,(R (R (R Z5052 u48 48) u76 76) u112 112),Z577,Z577⟩,⟨(R u94 Z1527 94),Z6170,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z7278,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3564⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1824,(R Z6439 u116 116),Z1824,Z1824⟩,⟨(R u127 Z2837 127),Z7665,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4696 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u88 Z1159 88),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u34 Z2138 34),(R Z6925 u104 104),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u68 Z390 68),(R Z4968 u76 76),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1383,Z5918,Z1383,Z1383⟩,⟨Z2354,Z7161,Z2354,Z2354⟩,Z3326⟩,⟨⟨(R u79 Z648 79),(R (R Z5153 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6208 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z7338,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5499 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,(R Z6483 u116 116),Z1899,Z1899⟩,⟨(R u88 Z2889 88),Z7787,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4822 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5775 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2223,(R Z6979 u116 116),Z2223,Z2223⟩,(R u122 (R u94 Z3216 94) 122)⟩,⟨⟨(R u65 Z452 65),(R Z4990 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1403 20),Z6068,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2401,Z7193,Z2401,Z2401⟩,Z3433⟩,⟨⟨Z704,(R (R Z5331 u38 38) u86 86),Z704,Z704⟩,⟨(R u88 Z1650 88),Z6242,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2733 113),Z7426,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3690⟩,⟨⟨(R Z914 u84 84),(R Z5542 u38 38),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1970,Z6616,Z1970,Z1970⟩,(R u122 Z2992 122),(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4174 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,(R Z5559 u106 106),Z943,Z943⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z6631 u104 104),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,(R u122 Z3006 122)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4872 u38 38) u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1256,Z5786,Z1256,Z1256⟩,⟨Z2235,Z7007,Z2235,Z2235⟩,(R u122 (R u94 Z3222 94) 122)⟩,⟨⟨Z475,(R Z5000 u76 76),Z475,Z475⟩,⟨(R u20 Z1408 20),Z6083,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7198,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3458⟩,⟨⟨Z710,(R (R Z5343 u38 38) u86 86),Z710,Z710⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6264,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u113 Z2745 113),Z7459,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4456 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,(R Z5608 u38 38),Z1037,Z1037⟩,⟨Z2037,Z6683,Z2037,Z2037⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z296 u86 86),(R (R Z4912 u38 38) u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1296,(R Z5821 u106 106),Z1296,Z1296⟩,⟨Z2262,(R Z7046 u104 104),Z2262,Z2262⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5026 u38 38) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1468 u30 30),Z6136,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2531 113),(R Z7258 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3531⟩,⟨⟨(R u15 Z737 15),(R (R Z5382 u38 38) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,Z6328,Z1808,Z1808⟩,⟨Z2796,Z7576,Z2796,Z2796⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4612 u38 38),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5683 u48 48) u112 112),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2108 u33 33),Z6908,(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3124⟩,⟨⟨(R u79 Z344 79),(R (R Z4950 u76 76) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u122 (R u94 Z1333 94) 122),(R (R Z5863 u48 48) u112 112),(R u122 (R u94 Z1333 94) 122),(R u122 (R u94 Z1333 94) 122)⟩,⟨Z2329,Z7112,Z2329,Z2329⟩,(R u127 Z3291 127)⟩,⟨⟨Z588,(R (R Z5079 u38 38) u86 86),Z588,Z588⟩,⟨(R u94 Z1536 94),Z6184,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7285,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3591⟩,⟨⟨(R u79 Z757 79),(R Z5415 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1835,Z6460,Z1835,Z1835⟩,⟨(R u127 Z2849 127),Z7674,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),(R (R Z4720 u48 48) u112 112),(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1168,(R (R Z5749 u48 48) u112 112),Z1168,Z1168⟩,⟨(R u34 Z2147 34),Z6938,(R u34 Z2147 34),(R u34 Z2147 34)⟩,(R (R Z3199 u30 30) u58 58)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,Z6032,Z1392,Z1392⟩,⟨(R (R Z2370 u38 38) u48 48),Z7175,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3378⟩,⟨⟨(R u79 Z660 79),(R Z5175 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6218,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2666 20),Z7368,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5512 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1907,Z6580,Z1907,Z1907⟩,⟨(R u49 Z2929 49),(R (R Z7800 u104 104) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R (R Z5573 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1984,(R Z6639 u104 104),Z1984,Z1984⟩,(R u122 (R Z3014 u106 106) 122)⟩,⟨⟨Z249,(R (R Z4879 u48 48) u112 112),Z249,Z249⟩,⟨Z1262,(R (R Z5796 u38 38) u106 106),Z1262,Z1262⟩,⟨Z2240,(R Z7018 u104 104),Z2240,Z2240⟩,(R u63 Z3234 63)⟩,⟨⟨Z483,(R Z5009 u76 76),Z483,Z483⟩,⟨(R u20 Z1412 20),(R Z6092 u116 116),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2511 49),(R Z7220 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩,⟨⟨Z715,(R (R (R Z5359 u48 48) u86 86) u112 112),Z715,Z715⟩,⟨Z1765,Z6280,Z1765,Z1765⟩,⟨Z2768,(R Z7469 u104 104),Z2768,Z2768⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1063,(R Z5623 u38 38),Z1063,Z1063⟩,⟨(R (R Z2052 u38 38) u48 48),Z6696,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3068⟩,⟨⟨(R u15 Z308 15),(R Z4920 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1319 94),(R (R Z5833 u48 48) u112 112),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7050 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z551 79),(R Z5034 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1479 94),Z6148,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2535 113),(R Z7265 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3538⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5386 u38 38) u48 48) u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,(R Z6339 u116 116),Z1814,Z1814⟩,⟨(R Z2804 u86 86),(R Z7653 u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3810⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4652 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1141,(R Z5708 u38 38),Z1141,Z1141⟩,⟨Z2125,Z6913,Z2125,Z2125⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4956 u76 76),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1366,(R (R Z5870 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2341,Z7116,Z2341,Z2341⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z621 15),(R Z5106 u38 38),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1545 94),Z6198,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2596 49),Z7295,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3614⟩,⟨⟨(R u15 Z763 15),(R (R Z5439 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,(R Z6467 u104 104),Z1885,Z1885⟩,⟨Z2859,(R Z7679 u116 116),Z2859,Z2859⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4750 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1216 88),(R Z5758 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2189,(R Z6943 u116 116),Z2189,Z2189⟩,(R (R Z3203 u30 30) u58 58)⟩,⟨⟨(R u65 Z437 65),(R Z4980 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1396 20),Z6038,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2383,(R Z7181 u104 104),Z2383,Z2383⟩,Z3395⟩,⟨⟨Z682,(R (R Z5189 u48 48) u112 112),Z682,Z682⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6223 u116 116),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2701 49),(R (R Z7380 u104 104) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3661⟩,⟨⟨(R u20 Z875 20),Z5519,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1919,(R Z6591 u116 116),Z1919,Z1919⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7824 u104 104) u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R Z4034 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4370,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z972 20),(R (R Z5583 u48 48) u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2019,Z6656,Z2019,Z2019⟩,(R u63 Z3024 63)⟩,⟨⟨(R Z271 u38 38),(R (R Z4898 u48 48) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1282,(R (R (R Z5807 u38 38) u48 48) u112 112),Z1282,Z1282⟩,⟨Z2245,(R Z7028 u116 116),Z2245,Z2245⟩,(R u63 Z3244 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5013 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1424,Z6103,Z1424,Z1424⟩,⟨(R u49 Z2518 49),Z7229,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨(R u15 Z726 15),(R Z5371 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u33 33),Z6288,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2778 u38 38),(R Z7476 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3745⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4548,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1071 u86 86),(R (R Z5639 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2084,Z6886,Z2084,Z2084⟩,(R Z3093 u58 58)⟩,⟨⟨(R u15 Z320 15),(R (R Z4940 u76 76) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u122 Z1324 122),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2295,Z7070,Z2295,Z2295⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5047 u48 48) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R Z6160 u116 116),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z7274 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553⟩,⟨⟨(R u79 Z748 79),(R (R Z5397 u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z1819 34),Z6416,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u63 Z2820 63),(R Z7660 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4678 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5721 u38 38) u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),Z6920,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4964 u76 76),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1377,Z5887,Z1377,Z1377⟩,⟨Z2345,(R (R Z7155 u104 104) u116 116),Z2345,Z2345⟩,Z3318⟩,⟨⟨(R u79 Z645 79),Z5136,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6204,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2632 113),Z7334,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u79 Z787 79),(R (R Z5484 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6476,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2881 u24 24),(R Z7777 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5768 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2214,Z6974,Z2214,Z2214⟩,(R u94 Z3213 94)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,Z6052,Z1400,Z1400⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7185 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3417⟩,⟨⟨(R Z695 u30 30),(R Z5327 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6228,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2727 113),(R Z7392 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5538 u48 48) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1958,(R Z6603 u104 104),Z1958,Z1958⟩,⟨(R u113 Z2955 113),Z7835,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R Z5604 u48 48) u112 112),(R (R u20 (R Z993 u4 4) 20) u24 24),(R (R u20 (R Z993 u4 4) 20) u24 24)⟩,⟨(R Z2027 u104 104),Z6667,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3049 127)⟩,⟨⟨Z282,(R Z4907 u76 76),Z282,Z282⟩,⟨Z1287,(R Z5814 u38 38),Z1287,Z1287⟩,⟨Z2252,Z7037,Z2252,Z2252⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5020 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1443 u76 76),Z6112,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2527 113),Z7233,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨(R u15 Z731 15),(R Z5377 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,Z6316,Z1796,Z1796⟩,⟨Z2787,(R Z7486 u116 116),Z2787,Z2787⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4605 u38 38) u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z5650,Z1082,Z1082⟩,⟨Z2099,Z6901,Z2099,Z2099⟩,(R u122 Z3109 122)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u122 Z1329 122),(R (R Z5853 u48 48) u112 112),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2319,Z7105,Z2319,Z2319⟩,(R u63 Z3268 63)⟩,⟨⟨Z578,(R (R (R Z5053 u48 48) u76 76) u112 112),Z578,Z578⟩,⟨(R u94 Z1529 94),Z6172,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2545 49),Z7279,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3572⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1826,(R Z6440 u116 116),Z1826,Z1826⟩,⟨(R u127 Z2840 127),(R Z7668 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z4710 u48 48) u112 112),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u88 Z1161 88),(R (R Z5739 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2140,(R Z6929 u116 116),Z2140,Z2140⟩,(R u127 Z3166 127)⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4969 u76 76),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1387,Z5939,Z1387,Z1387⟩,⟨Z2355,(R Z7164 u116 116),Z2355,Z2355⟩,Z3366⟩,⟨⟨(R u79 Z656 79),(R Z5157 u38 38),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6210,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z7339,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5506,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1900,(R Z6484 u116 116),Z1900,Z1900⟩,⟨(R u88 Z2900 88),(R Z7788 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4855 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5779 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2224,Z6980,Z2224,Z2224⟩,(R u94 Z3218 94)⟩,⟨⟨Z455,(R Z4992 u76 76),Z455,Z455⟩,⟨Z1404,Z6072,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7194,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3434⟩,⟨⟨(R u94 Z705 94),(R (R Z5333 u86 86) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6244,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7427 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3691⟩,⟨⟨(R Z915 u86 86),(R (R Z5547 u48 48) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6619 u116 116),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R u122 Z2995 122),(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26206 ok26206)
