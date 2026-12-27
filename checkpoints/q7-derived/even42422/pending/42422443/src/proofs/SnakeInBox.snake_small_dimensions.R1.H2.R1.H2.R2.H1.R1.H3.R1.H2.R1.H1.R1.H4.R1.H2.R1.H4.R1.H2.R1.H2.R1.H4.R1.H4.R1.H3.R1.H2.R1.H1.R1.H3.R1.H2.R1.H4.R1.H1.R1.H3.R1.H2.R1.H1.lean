import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s39155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 6567788562548890320904) (lf 57349)) (node (lf 1368227) (lf 6198808649475800924176) (lf 936839988938145830) (lf 1368227)) (node (lf 16443416787) (lf 774711500119310376) (lf 16443416787) (lf 16443416787)) (node (lf 8121131093) (lf 74773166325768) (lf 8121131093) (lf 8121131093))) (node (node (lf 92918464454789) (lf 117658683621400) (lf 76969035464716) (lf 92918464454789)) (node (lf 26941189349415) (lf 138548129792016) (lf 1098999263142838320) (lf 26941189349415)) (node (lf 51133398294557) (lf 1135001672419295276) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 936830092729516052) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 44533509398541) (lf 1134999476013858856) (lf 7748380189865518874644) (lf 44533509398541)) (node (lf 1126002723126591642) (lf 442392) (lf 1098993765584797778) (lf 1126002723126591642)) (node (lf 1876069) (lf 138550143057966) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 122608834625584) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 1116999922454822970) (lf 801734195516096548) (lf 3959660571)) (node (lf 1053962173196812426) (lf 8855211860285916020764) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788191944845590572) (lf 9298276008120105762874) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244363) (lf 1004418179583852624) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 3539327) (lf 936823494652854280) (lf 1335435)) (node (lf 1035923583015338118) (lf 92368640737296) (lf 7305793452179133595690) (lf 1035923583015338118)) (node (lf 9003002017000365523092) (lf 963862685005824040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982748884) (lf 1004423672310235144) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13624254603) (lf 878294296783290396) (lf 765688909446594572) (lf 13624254603)) (node (lf 26941189333009) (lf 9298275985030361579536) (lf 1062947375842918450) (lf 26941189333009)) (node (lf 139103322218709) (lf 138550008840236) (lf 139103322218709) (lf 139103322218709)) (node (lf 974959) (lf 122606955348004) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 981891932693938220) (lf 1062930883168043028) (lf 3422724115)) (node (lf 680003) (lf 639000) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 12482723894) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 1004418177570586674) (lf 3326247) (lf 3326247))) (node (node (lf 51129237069837) (lf 16644333688) (lf 891810587452260388) (lf 51129237069837)) (node (lf 7583965201) (lf 85767141900316) (lf 7583965201) (lf 7583965201)) (node (lf 7449731119) (lf 131955757547606) (lf 7449731119) (lf 7449731119)) (node (lf 3391829) (lf 120953259155548) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 878304191582781456) (lf 7453376393276635529224) (lf 9463472261)) (node (lf 32438747504683) (lf 9150359758868735950864) (lf 936846584397054000) (lf 32438747504683)) (node (lf 136354475983060) (lf 1080956277062484008) (lf 136354475983060) (lf 136354475983060)) (node (lf 1693419988264583272) (lf 882782499154460684) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9887652997285959254020) (lf 954870333855924252) (lf 882782499758440460) (lf 9887652997285959254020)) (node (lf 7718002739) (lf 783718697226534936) (lf 9002956971651933814852) (lf 7718002739)) (node (lf 1827035) (lf 9150548925446248644652) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 129749620613156) (lf 3187075) (lf 3187075))) (node (node (lf 1946361877) (lf 963877534318641198) (lf 7453376399873705295892) (lf 1946361877)) (node (lf 5302181895) (lf 1008922871206674456) (lf 5302181895) (lf 5302181895)) (node (lf 62129454227497) (lf 1080980466318344246) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424565) (lf 107759119622212) (lf 3424565) (lf 3424565))) (node (node (lf 14832345237) (lf 1135023667417153620) (lf 936859778536783908) (lf 14832345237)) (node (lf 102158438020456222141603906) (lf 117658213859356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184944) (lf 981902372551442510) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3440993) (lf 6567671468958578475016) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 1135014318145765392) (lf 1098953083654569992) (lf 11208351879)) (node (lf 26941055131661) (lf 1080943082922754064) (lf 1098987168514752560) (lf 26941055131661)) (node (lf 138003542139091) (lf 783720898397323308) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 1099000914021089292) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 878297596123529256) (lf 747678904554389524) (lf 5301739535)) (node (lf 11437512784544503578646) (lf 963864884028997656) (lf 1062958370959196230) (lf 11437512784544503578646)) (node (lf 1892581) (lf 1008901980485500974) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 1099000915765919782) (lf 3457297) (lf 3457297))) (node (node (lf 3691192343) (lf 131952334995510) (lf 8707854076080038838292) (lf 3691192343)) (node (lf 7046995977) (lf 6346436651858344083484) (lf 7046995977) (lf 7046995977)) (node (lf 15906726059) (lf 131953878499386) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 1062958370959122502) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 1135043456478969976) (lf 129749620686884) (lf 1269903)) (node (lf 8929206034056095482002) (lf 8043744272225569259548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 9298167937122211463254) (lf 16577896691) (lf 16577896691)) (node (lf 3375473) (lf 8707529810309797806088) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 8707610875103090622472) (lf 155659)) (node (lf 88255274378863047984037892) (lf 6862891436130552741904) (lf 1062940778773151782) (lf 88255274378863047984037892)) (node (lf 134704470319301) (lf 8264916056523206393896) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 74773166424072) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 92368171745412) (lf 123158389325848) (lf 936825693676011532) (lf 92368171745412)) (node (lf 91277957943849737030778894) (lf 8855391997673941401616) (lf 7674728338052042227762) (lf 91277957943849737030778894)) (node (lf 68725987057693) (lf 8043618180232095678508) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 990873288258060308) (lf 16980599005) (lf 16980599005))) (node (node (lf 82209907429036952849072136) (lf 94568939175980) (lf 7231889370199221420052) (lf 82209907429036952849072136)) (node (lf 16980074653) (lf 123151745204248) (lf 1099008059235991656) (lf 16980074653)) (node (lf 7047258149) (lf 1135002771931119662) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 115455096930352) (lf 3490079) (lf 3490079))) (node (node (lf 85232590957988797898440714) (lf 1597518) (lf 93465468026916) (lf 85232590957988797898440714)) (node (lf 43435743043599) (lf 6862972507520915324956) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091621) (lf 15033172046) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359055) (lf 122609505992784) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 102265520676922) (lf 1098953083654111240) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 9150341744470226436112) (lf 891806191687614506) (lf 57727112241189)) (node (lf 14430134471) (lf 8264979106917989695528) (lf 14430134471) (lf 14430134471)) (node (lf 7986667575) (lf 1062972116733624328) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 878296495806578716) (lf 882782497342357516) (lf 13624369291)) (node (lf 62125695672361) (lf 85765531074584) (lf 7748524331441874059332) (lf 62125695672361)) (node (lf 1135030266232520916) (lf 1008900880974069804) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056431) (lf 122608700391460) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 7674647256766074994708) (lf 10134659219)) (node (lf 1728707) (lf 15033171992) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 639030) (lf 7986798663) (lf 7986798663)) (node (lf 3309867) (lf 1062972119552196658) (lf 3309867) (lf 3309867))) (node (node (lf 10478164982626875818004) (lf 116561319460942) (lf 1098976173398310948) (lf 10478164982626875818004)) (node (lf 16107962577) (lf 1008892084880850972) (lf 16107962577) (lf 16107962577)) (node (lf 16040943791) (lf 131956025983066) (lf 16040943791) (lf 16040943791)) (node (lf 3473751) (lf 1098999263142838335) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221601413) (lf 107212048023568) (lf 9002902895471056437256) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 95667175669776) (lf 1098976173398310960) (lf 90068884532266470469812234)) (node (lf 16644833494) (lf 9298113868637915480104) (lf 16644833494) (lf 16644833494)) (node (lf 16712130805) (lf 909804096918732812) (lf 16712130805) (lf 16712130805))) (node (node (lf 95118293049483) (lf 981891931620196380) (lf 8707754992490189996044) (lf 95118293049483)) (node (lf 133052920774802) (lf 92364211552280) (lf 1098986069003403332) (lf 133052920774802)) (node (lf 12986944728738600452128) (lf 9298140892434703007788) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3285391) (lf 1004400584578973734) (lf 3285391) (lf 3285391))) (node (node (lf 1946329093) (lf 1135002774548742190) (lf 8707754996888236507156) (lf 1946329093)) (node (lf 126458200121538) (lf 1080981565829988376) (lf 126458200121538) (lf 126458200121538)) (node (lf 66528037642281) (lf 1080981565829988406) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 1098986069003329604) (lf 3424567) (lf 3424567))) (node (node (lf 270359) (lf 1080983770423492698) (lf 945870276460675108) (lf 270359)) (node (lf 102158438020456222074355730) (lf 136349911810076) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279994892218925104) (lf 1080987063388209230) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539297) (lf 630578721601978376) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 107213658325016) (lf 666609713886167052) (lf 13356032135)) (node (lf 59926403964941) (lf 7822257235954015617040) (lf 1098989367538040880) (lf 59926403964941)) (node (lf 138003407855819) (lf 8855220876281263800364) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 765693306889125908) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956875) (lf 11275624488) (lf 882786895388770324) (lf 9731956875)) (node (lf 1531963) (lf 1116987273641295896) (lf 9002947967751213940810) (lf 1531963)) (node (lf 1876131) (lf 102266258800686) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 1004411579963850794) (lf 3375385) (lf 3375385))) (node (node (lf 5838921751) (lf 138551552344118) (lf 9003074038853966594068) (lf 5838921751)) (node (lf 1477237857751433224) (lf 8264898035527627112476) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16846250155) (lf 1116994970222968890) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 936859779543466058) (lf 3293509) (lf 3293509))) (node (node (lf 122056126677134) (lf 774698303697911824) (lf 936839987327270950) (lf 122056126677134)) (node (lf 51132995624981) (lf 8265123215508996046876) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 9150666044325327929434) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 74770012209160) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 7674611221371986198536) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 8043483056850111528976) (lf 936842186350526506) (lf 88859811084653856798556166)) (node (lf 16443482325) (lf 95668786282536) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028053) (lf 1004411577682149384) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2885787659) (lf 131954482479128) (lf 1098955282677268492) (lf 2885787659)) (node (lf 131403384938639) (lf 9298122862643030704144) (lf 8117477217419641045042) (lf 131403384938639)) (node (lf 105181121531399715726983196) (lf 9297996777246626889772) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1139548161054703836) (lf 1062930883168428052) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 114908697043081) (lf 11543085091) (lf 801722100888240148) (lf 114908697043081)) (node (lf 138550948757660) (lf 12482723864) (lf 138550948757660) (lf 138550948757660)) (node (lf 7852564549) (lf 9298122879135705120814) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 6980100144) (lf 3227941) (lf 3227941))) (node (node (lf 14698127515) (lf 14362632278) (lf 107756703318052) (lf 14698127515)) (node (lf 6510223439) (lf 7895990175650529263644) (lf 6510223439) (lf 6510223439)) (node (lf 9298240007368016167084) (lf 117661971955796) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490127) (lf 990907373118521426) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483101701) (lf 878287698908119056) (lf 7305793433487435923464) (lf 2483101701)) (node (lf 26940786647049) (lf 6862963493724590800912) (lf 936842187961401386) (lf 26940786647049)) (node (lf 14430036119) (lf 116559507521576) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 1004384090159480844) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944059559947) (lf 837755296490479644) (lf 76972793659404) (lf 15944059559947)) (node (lf 11216124826914795126824) (lf 954848888546885656) (lf 9002902928456405270596) (lf 11216124826914795126824)) (node (lf 1135028616763703452) (lf 7896161321232462676012) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 137455464202462) (lf 122609103093796) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12013723795) (lf 1116987276527599660) (lf 9002812830075578630164) (lf 12013723795)) (node (lf 125358554259650) (lf 116553870327832) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911015) (lf 15033172022) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 1004411581708681284) (lf 3408175) (lf 3408175))) (node (node (lf 86322065875085) (lf 131954482479182) (lf 990899676335603748) (lf 86322065875085)) (node (lf 131956429430928) (lf 102265050841116) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856913457) (lf 136354475212896) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539291) (lf 134148204068959) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617319431) (lf 981891930814890000) (lf 936823496263729160) (lf 2617319431)) (node (lf 129205167055019) (lf 9297942718657935556624) (lf 990899676335603760) (lf 129205167055019)) (node (lf 67626206978131) (lf 8855446054063609479208) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615707) (lf 945832893937762316) (lf 8389615707) (lf 8389615707))) (node (node (lf 6346382602072256233604) (lf 1008913529384468508) (lf 936825695286984716) (lf 6346382602072256233604)) (node (lf 7852154901) (lf 1116985074618007576) (lf 9002920943954426413126) (lf 7852154901)) (node (lf 15101305041) (lf 9150666019036560490540) (lf 15101305041) (lf 15101305041)) (node (lf 3178765) (lf 1004411579695415334) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 1335350) (lf 8117504222524730900500) (lf 117108525670533)) (node (lf 5436399685) (lf 1080983764853276696) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 1117015860944044086) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 936857580520210502) (lf 3359035) (lf 3359035))) (node (node (lf 221207) (lf 1080987068958376032) (lf 1098992666072973348) (lf 221207)) (node (lf 133605361361107) (lf 1008892084881047580) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990160) (lf 1135043453861691470) (lf 132507124990160) (lf 132507124990160)) (node (lf 3309923) (lf 6124985639985762959368) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1677795335) (lf 10939187224) (lf 7453151215494289850380) (lf 1677795335)) (node (lf 59926403915789) (lf 9150422809263519252496) (lf 1062963868517138480) (lf 59926403915789)) (node (lf 9224371956933029675162) (lf 11543167020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 801722103908155412) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11745222791) (lf 954870334661230632) (lf 990873288056274964) (lf 11745222791)) (node (lf 11585104751532957909018) (lf 11677319192) (lf 9003074068540780544074) (lf 11585104751532957909018)) (node (lf 1892515) (lf 9297996778346138517550) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 122606955855914) (lf 3490073) (lf 3490073))) (node (node (lf 10330320810210796666888) (lf 954865386523361338) (lf 882796790993436708) (lf 10330320810210796666888)) (node (lf 12175328519692063694914) (lf 774704901438930972) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68726792478765) (lf 8855401027962940342330) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227975) (lf 990902975072010314) (lf 3227975) (lf 3227975))) (node (node (lf 2214797329) (lf 9663873040) (lf 7305793449980110340134) (lf 2214797329)) (node (lf 64327672045637) (lf 9298167905236374257692) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 9298276037806919712880) (lf 16309182643) (lf 16309182643)) (node (lf 3252619) (lf 909801896485879816) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 801715503818473480) (lf 1204359)) (node (lf 783718705347707014) (lf 9297861653864642740240) (lf 7674647268860702900266) (lf 783718705347707014)) (node (lf 16443416725) (lf 8855220874082240544808) (lf 16443416725) (lf 16443416725)) (node (lf 1135043461982863588) (lf 1004417075240370184) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033517067) (lf 138549404860440) (lf 765688905688498188) (lf 5033517067)) (node (lf 130853629116558) (lf 9150593946049359642640) (lf 9002947954557074407474) (lf 130853629116558)) (node (lf 123709890977949) (lf 119858310889516) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 1099000914557960212) (lf 1056863) (lf 1056863))) (node (node (lf 114358941237384) (lf 94568939372588) (lf 936830091722620948) (lf 114358941237384)) (node (lf 1597507) (lf 1008908577555300376) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 9298167915131978907694) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 1004410480989077554) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 15033720928) (lf 6979715108) (lf 14698111115)) (node (lf 53331750412305) (lf 9150368772665060474908) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399366828) (lf 136353669906516) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3227987) (lf 1062964968028889170) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630618117) (lf 878296495001272336) (lf 8117450172732132589576) (lf 4630618117)) (node (lf 10920940892388331913224) (lf 7895981161854204739600) (lf 1062942977796407338) (lf 10920940892388331913224)) (node (lf 15101255893) (lf 131952670539816) (lf 15101255893) (lf 15101255893)) (node (lf 66528440393833) (lf 1004396184787566604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 80999653353768227677749252) (lf 10940022812) (lf 8707664920497642422284) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 1080949679992307736) (lf 936856481612562500) (lf 1466419)) (node (lf 778331) (lf 9150539918246993887276) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 120952655151140) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 11678277678) (lf 8117450179329202356244) (lf 14161436819)) (node (lf 1026937276495052932) (lf 131948912164888) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 123151745400886) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211569) (lf 945863680263340100) (lf 3211569) (lf 3211569))) (node (node (lf 121506572230797) (lf 963886881576763476) (lf 936857579513495588) (lf 121506572230797)) (node (lf 63228026200147) (lf 9150422815860589019164) (lf 63228026200147) (lf 63228026200147)) (node (lf 70926084153393) (lf 138555109113976) (lf 70926084153393) (lf 70926084153393)) (node (lf 3342685) (lf 5460866824533992112136) (lf 3342685) (lf 3342685)))) (node (node (node (lf 9597689991) (lf 1080971122617221136) (lf 9002956938666584981512) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 954842291477331984) (lf 936857579513495600) (lf 8633913990596238000266)) (node (lf 67626072629275) (lf 9298239969427482083368) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 76972794044428) (lf 16980599027) (lf 16980599027))) (node (node (lf 774704907278172292) (lf 1134996726765027356) (lf 9003001976861882023948) (lf 774704907278172292)) (node (lf 169332575715348) (lf 837764092583575576) (lf 8117513257211776352326) (lf 169332575715348)) (node (lf 876647) (lf 11677384750) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 1004423674323501094) (lf 3326221) (lf 3326221))) (node (node (lf 116558232961156) (lf 117660831105078) (lf 8117513229723985657876) (lf 116558232961156)) (node (lf 5436399625) (lf 1135030259721961496) (lf 5436399625) (lf 5436399625)) (node (lf 7181262891) (lf 1135043453861691446) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 990900776048754758) (lf 3506491) (lf 3506491))) (node (node (lf 778263) (lf 1135030264486920288) (lf 1098993765584617508) (lf 778263)) (node (lf 8929206034056162730178) (lf 8265096193911231774748) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 9298239993616737894484) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 7305577260705321746440) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1677860873) (lf 1335320) (lf 8707529812508821061644) (lf 1677860873)) (node (lf 130303739125901) (lf 117657408552976) (lf 1062964968028782640) (lf 130303739125901)) (node (lf 53332555817045) (lf 981879282806997036) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227619420) (lf 891794096455729172) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 44531361898509) (lf 1008898686447255592) (lf 747678905225494548) (lf 44531361898509)) (node (lf 16845856947) (lf 1080959575597105176) (lf 1062963868517335120) (lf 16845856947)) (node (lf 1990851) (lf 119858445107246) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 97862910623792) (lf 3391773) (lf 3391773))) (node (node (lf 1261025489527685128) (lf 981891933633462330) (lf 91266444738596) (lf 1261025489527685128)) (node (lf 99740291233317385788735498) (lf 7822194192156302082076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 9150593969139103825978) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457353) (lf 1062960569982378058) (lf 3457353) (lf 3457353))) (node (node (lf 303139) (lf 1008885487810838544) (lf 7674737338654227218470) (lf 303139)) (node (lf 12544308438262509879316) (lf 6420241649148895789096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566579) (lf 630578720997998600) (lf 8389566579) (lf 8389566579)) (node (lf 3449251) (lf 74773770305544) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 7231871349203642138632) (lf 90117)) (node (lf 1400995) (lf 6346382602065745772560) (lf 9002947947960004640806) (lf 1400995)) (node (lf 14295916693) (lf 7822194198753371848744) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 122604673597448) (lf 8389566565) (lf 8389566565))) (node (node (lf 756683911430455428) (lf 117660831105048) (lf 801717702841630732) (lf 756683911430455428)) (node (lf 26941189316623) (lf 1008885487811280912) (lf 129749620686896) (lf 26941189316623)) (node (lf 68725718605853) (lf 102266124582956) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 1004417076045676564) (lf 16980599029) (lf 16980599029))) (node (node (lf 44533509398537) (lf 1135014319756378152) (lf 747678908983590932) (lf 44533509398537)) (node (lf 1532077) (lf 5234933784) (lf 1062970465587101788) (lf 1532077)) (node (lf 7315726437) (lf 954858784151945262) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 111057050353712) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 1135009371618508858) (lf 882798990016725028) (lf 6107144219)) (node (lf 44535523139655) (lf 9150359765465805717532) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314358828) (lf 14227767374) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260747) (lf 990906273606893648) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597579) (lf 89619861889040) (lf 990866690986606600) (lf 1597579)) (node (lf 1384489) (lf 756683907470262288) (lf 7674728333653995716650) (lf 1384489)) (node (lf 1761367) (lf 1008898681950617640) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 74773770788872) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476787339) (lf 774704900767768604) (lf 8707628891700623392780) (lf 11476787339)) (node (lf 62125695688745) (lf 756690501989793816) (lf 1098976173398753330) (lf 62125695688745)) (node (lf 123709890928797) (lf 954857684640317484) (lf 123709890928797) (lf 123709890928797)) (node (lf 974943) (lf 6375735332) (lf 974943) (lf 974943))) (node (node (lf 5570207763) (lf 1008900880973791267) (lf 1098959680723877908) (lf 5570207763)) (node (lf 1614019) (lf 14227767320) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 963872580610506806) (lf 7986815079) (lf 7986815079)) (node (lf 3424553) (lf 990889780932476978) (lf 3424553) (lf 3424553))) (node (node (lf 51129505521685) (lf 16644595832) (lf 936846584397053988) (lf 51129505521685)) (node (lf 62128917192721) (lf 954848888547098652) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 136353804124246) (lf 16175194347) (lf 16175194347)) (node (lf 3424597) (lf 122610311299164) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 7674737322161552801800) (lf 10000343173)) (node (lf 58827831894059) (lf 9297933711458680799248) (lf 990889780730806320) (lf 58827831894059)) (node (lf 15034138836) (lf 1134999473396236328) (lf 15034138836) (lf 15034138836)) (node (lf 1693423836756623464) (lf 1004410478438940684) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 9887652997286160605188) (lf 963859940924637212) (lf 8707745985290935238668) (lf 9887652997286160605188)) (node (lf 133603213598867) (lf 92362600939544) (lf 990899677141106756) (lf 133603213598867)) (node (lf 1827031) (lf 9298122878036193493036) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 129757338239012) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 981891932828155950) (lf 7674737328758622568468) (lf 46731190542357)) (node (lf 5839052807) (lf 1080980466318344216) (lf 5839052807) (lf 5839052807)) (node (lf 8121032805) (lf 1117009263874179126) (lf 8121032805) (lf 8121032805)) (node (lf 3506485) (lf 122608700686404) (lf 3506485) (lf 3506485))) (node (node (lf 14832345229) (lf 981902379597906006) (lf 111057654333476) (lf 14832345229)) (node (lf 102157552558725185994768402) (lf 119857237147676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225344864161882050265136) (lf 1135024762163740750) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3473761) (lf 7231754255613330292744) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 89620666875928) (lf 9003074032256896827400) (lf 13355835527)) (node (lf 59926672416811) (lf 1116971880478588944) (lf 936859778536783920) (lf 59926672416811)) (node (lf 121510733439131) (lf 7822203208151649861676) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 81370236092436) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723147) (lf 92369915920424) (lf 765693303332306964) (lf 5301723147)) (node (lf 11437512784544503480342) (lf 981879282806915096) (lf 1098987168515031110) (lf 11437512784544503480342)) (node (lf 1925349) (lf 1080959575597170734) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 122606955397162) (lf 3490065) (lf 3490065))) (node (node (lf 5838675991) (lf 131954482479158) (lf 9003001981259928535060) (lf 5838675991)) (node (lf 7047094281) (lf 6420223628153316507676) (lf 7047094281) (lf 7047094281)) (node (lf 16040943819) (lf 136351925076026) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 1062972120894373958) (lf 3195205) (lf 3195205))) (node (node (lf 1826971) (lf 1135043458626453624) (lf 134148204068900) (lf 1826971)) (node (lf 1744981) (lf 8265105201110486532124) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 9150666042126304673878) (lf 16846332147) (lf 16846332147)) (node (lf 3408241) (lf 9002677715489687502856) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 765686706665242632) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 85771570872336) (lf 1098969576328986662) (lf 1368103)) (node (lf 117112149942421) (lf 8855211866882985787432) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 1004400582565707784) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 92368641532038) (lf 131948911812632) (lf 990868890009763852) (lf 92368641532038)) (node (lf 96218744414351) (lf 9150539902853831098384) (lf 9002893911361545863218) (lf 96218744414351)) (node (lf 68725718556701) (lf 8264979109117012951084) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549869) (lf 1004423673115541524) (lf 16980549869) (lf 16980549869))) (node (node (lf 79724190736521) (lf 107213926875180) (lf 7674611227969055965204) (lf 79724190736521)) (node (lf 1417373) (lf 131948911968280) (lf 1417373) (lf 1417373)) (node (lf 7852630117) (lf 7896161322331974303790) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 122609640030256) (lf 3522847) (lf 3522847))) (node (node (lf 10537361555) (lf 14227767331) (lf 1062942977795899428) (lf 10537361555)) (node (lf 100949364644900102929465358) (lf 95667980976156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 16107044942) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408207) (lf 1062963868517261392) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1089541) (lf 89619861536784) (lf 7305712368694143107080) (lf 1089541)) (node (lf 26940786663433) (lf 9297915697060171284496) (lf 8707755008982864412714) (lf 26940786663433)) (node (lf 16577650899) (lf 8855274917277769089064) (lf 16577650899) (lf 16577650899)) (node (lf 16712130803) (lf 1098953083654496264) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 878297595318222876) (lf 891789696731316236) (lf 13624500363)) (node (lf 62125695672337) (lf 837755296490422296) (lf 8117459212916736180292) (lf 62125695672337)) (node (lf 1008927827197329564) (lf 1080958476085739564) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056415) (lf 108858027065380) (lf 2056415) (lf 2056415))) (node (node (lf 10403094675) (lf 1080958479508570156) (lf 7748434233061047418900) (lf 10403094675)) (node (lf 1613893) (lf 16107044888) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 14227767350) (lf 7986798631) (lf 7986798631)) (node (lf 3326251) (lf 1098976173398679602) (lf 3326251) (lf 3326251))) (node (node (lf 10478164982626875817996) (lf 123156241842254) (lf 891820483057057828) (lf 10478164982626875817996)) (node (lf 15034097808) (lf 1080949679992520732) (lf 15034097808) (lf 15034097808)) (node (lf 16040911023) (lf 136354072559706) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 1099000919389798492) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 954870333050617872) (lf 909801898499457032) (lf 13221666949)) (node (lf 102816082665643) (lf 8264925050528321617936) (lf 891820483057057840) (lf 102816082665643)) (node (lf 16644833492) (lf 8265105207707556298792) (lf 16644833492) (lf 16644833492)) (node (lf 2040055) (lf 1004413776973873164) (lf 2040055) (lf 2040055))) (node (node (lf 86321394720901) (lf 1008892084880695324) (lf 9002902897670079692812) (lf 86321394720901)) (node (lf 1089973376418857106) (lf 954855485616750616) (lf 9003074065242245660740) (lf 1089973376418857106)) (node (lf 12987084341976450695200) (lf 8855446056262632734764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 882796792805621798) (lf 3293443) (lf 3293443))) (node (node (lf 5704491029) (lf 1135014320159031342) (lf 9002902902068126203924) (lf 5704491029)) (node (lf 117661100425350) (lf 1117010363385823256) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584161833) (lf 1135024762163740726) (lf 7584161833) (lf 7584161833)) (node (lf 3473719) (lf 1099000917779185732) (lf 3473719) (lf 3473719))) (node (node (lf 270351) (lf 1135026963804553306) (lf 990906273405468708) (lf 270351)) (node (lf 120410953392339) (lf 138548935098396) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107217) (lf 1135030259721961550) (lf 132507192107217) (lf 132507192107217)) (node (lf 3162467) (lf 8707493781512778776584) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1122313) (lf 94568939094040) (lf 6567707499954620760076) (lf 1122313)) (node (lf 26941055082509) (lf 8043618164838932889616) (lf 945870276460675120) (lf 26941055082509)) (node (lf 138003407855771) (lf 9150368781461153497132) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 1004396185324437524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956871) (lf 13087604776) (lf 891794094777729044) (lf 9731956871)) (node (lf 67623924883483) (lf 1135001672419213336) (lf 9003002010946742485066) (lf 67623924883483)) (node (lf 1925351) (lf 8264979110216524578862) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 936842187357421610) (lf 3408153) (lf 3408153))) (node (node (lf 14429642899) (lf 12483584058) (lf 765703198936973348) (lf 14429642899)) (node (lf 1663051) (lf 8855193845887406506012) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1135009369000886330) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 1004417079669555274) (lf 3342661) (lf 3342661))) (node (node (lf 2214830105) (lf 783705503086870544) (lf 91266444820518) (lf 2214830105)) (node (lf 64327135158341) (lf 8855419025868775440412) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 9150666047623862812768) (lf 16577880243) (lf 16577880243)) (node (lf 3506545) (lf 801715503818375176) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 765686710423339016) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 8264843985735028801552) (lf 93465468076074) (lf 88859811120682653817520134)) (node (lf 14832803989) (lf 783718699374067752) (lf 14832803989) (lf 14832803989)) (node (lf 136905641205973) (lf 909801897895477256) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5033271307) (lf 136350381572120) (lf 7231871351402665394188) (lf 5033271307)) (node (lf 96218677297294) (lf 9150566924451595370512) (lf 9002920932959310135346) (lf 96218677297294)) (node (lf 12839492372788973043740) (lf 11543363628) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 1062972117538930708) (lf 1056891) (lf 1056891))) (node (node (lf 79724123619464) (lf 11544059948) (lf 882786895388868628) (lf 79724123619464)) (node (lf 516155) (lf 102259816349720) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 9298140893534214635566) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 14966128688) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 14362894422) (lf 108856349163556) (lf 12550627475)) (node (lf 7583965263) (lf 8043564128240474112028) (lf 7583965263) (lf 7583965263)) (node (lf 1080994218402152620) (lf 119860995244116) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539279) (lf 1004423677276291154) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630585349) (lf 756694357259911184) (lf 7453367386077380771848) (lf 4630585349)) (node (lf 57727649128485) (lf 94567664025616) (lf 8707800044979138199594) (lf 57727649128485)) (node (lf 16577650839) (lf 117659019165736) (lf 16577650839) (lf 16577650839)) (node (lf 16577781975) (lf 76972189581324) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944059559941) (lf 837759151358033948) (lf 1062926485121531916) (lf 15944059559941)) (node (lf 11216124826914795126800) (lf 963856087935844376) (lf 909834883848290372) (lf 11216124826914795126800)) (node (lf 1135030266232471708) (lf 8043735273822407524396) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067577) (lf 114355585286180) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161207443) (lf 1116999921515298860) (lf 7305793440084505690132) (lf 14161207443)) (node (lf 116561454579844) (lf 117653516173336) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577781959) (lf 16107044918) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 909834883244310596) (lf 3457327) (lf 3457327))) (node (node (lf 10537361557) (lf 136352529055822) (lf 107759119400996) (lf 10537361557)) (node (lf 131956429430928) (lf 837755297832845340) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129722695761) (lf 138553498501216) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178845) (lf 134155384815720) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4764803079) (lf 1008895936393117712) (lf 8707800026287440527368) (lf 4764803079)) (node (lf 6862972516324592599178) (lf 837748699420868624) (lf 107759119401008) (lf 6862972516324592599178)) (node (lf 67626206978123) (lf 9150593959243499175976) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 1004418175020449804) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 1080953531236483100) (lf 8707800028486463782924) (lf 702640716170477700)) (node (lf 7852040213) (lf 1134999473395925016) (lf 8117504250012521594950) (lf 7852040213)) (node (lf 123709958095056) (lf 9298239971626505338924) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195149) (lf 1004413778718703654) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1597494) (lf 936830093333495828) (lf 85771907383428)) (node (lf 7047012421) (lf 1135026961187029016) (lf 7047012421) (lf 7047012421)) (node (lf 7315742795) (lf 1135030259721961526) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 1004417079401119814) (lf 3391803) (lf 3391803))) (node (node (lf 221199) (lf 1117015863829921888) (lf 990907372917112868) (lf 221199)) (node (lf 120410819158163) (lf 1080949679992717340) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175186128) (lf 8265123246295321624660) (lf 16175186128) (lf 16175186128)) (node (lf 3342691) (lf 666607514862911496) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1140924421) (lf 13086670872) (lf 7674512144379207122956) (lf 1140924421)) (node (lf 11068532857727317475340) (lf 9297996761853464100880) (lf 1098992666072973360) (lf 11068532857727317475340)) (node (lf 9224371956933029609626) (lf 94563234922540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558109) (lf 1004400583371014164) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 783705509597364358) (lf 963862690173468712) (lf 81370840072212) (lf 783705509597364358)) (node (lf 11585104751532957843482) (lf 95662746484760) (lf 945870277937086544) (lf 11585104751532957843482)) (node (lf 1990891) (lf 11677581358) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 1062972119015325738) (lf 3522841) (lf 3522841))) (node (node (lf 10330320810210796666888) (lf 954870335869190202) (lf 891803990382395428) (lf 10330320810210796666888)) (node (lf 12175256455500754599946) (lf 6862963500321660567580) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 8265123232001670463546) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293511) (lf 1004423676739420234) (lf 3293511) (lf 3293511))) (node (node (lf 6509830169) (lf 79170071887888) (lf 7748515307749944885286) (lf 6509830169)) (node (lf 51132995510293) (lf 9150666010240467468316) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 14965792804) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375481) (lf 936823494652755976) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 882780298319101960) (lf 1335431)) (node (lf 1035923583082487970) (lf 6346436645261274316816) (lf 801734199140040746) (lf 1035923583082487970)) (node (lf 121510330671253) (lf 9150368779262130241576) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982863572) (lf 945830694914506760) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9597722763) (lf 138546787147800) (lf 7231889365801174908940) (lf 9597722763)) (node (lf 26941189365801) (lf 9298167898639304491024) (lf 9002956961756329164850) (lf 26941189365801)) (node (lf 139103053766869) (lf 123156845821996) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 91265840758820) (lf 1007735) (lf 1007735))) (node (node (lf 114358941221000) (lf 107213927071788) (lf 945837291111579668) (lf 114358941221000)) (node (lf 565315) (lf 1080966172666970136) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 9150666020136072118318) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 1004411580500721714) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 15033983072) (lf 129749620228132) (lf 14698373275)) (node (lf 62127843434513) (lf 9297942725255005323292) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 138552693194836) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 1062972121699680338) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483200005) (lf 89619861782544) (lf 882780300735184904) (lf 2483200005)) (node (lf 11342766217) (lf 8043555114444149587984) (lf 1098971775352242218) (lf 11342766217)) (node (lf 16711868629) (lf 136350717116456) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515496) (lf 76972189679628) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887580933094851559428) (lf 13087506460) (lf 9002812825677532119052) (lf 9887580933094851559428)) (node (lf 3959873587) (lf 1116978477548142616) (lf 9002947964452679057476) (lf 3959873587)) (node (lf 778327) (lf 9298113870836938735660) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 122610311200804) (lf 8658034785) (lf 8658034785))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 882786897804951572) (lf 7748434236364146507923)) (node (lf 1630279) (lf 136347495546904) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 131948912164918) (lf 7584161895) (lf 7584161895)) (node (lf 3244337) (lf 1004418178778546244) (lf 3244337) (lf 3244337))) (node (node (lf 14832345243) (lf 981901280086278228) (lf 108858631045156) (lf 14832345243)) (node (lf 63228026216531) (lf 9297996768450533867548) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129454063665) (lf 963886874261880910) (lf 62129454063665) (lf 62129454063665)) (node (lf 3318163) (lf 630578717038575624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 1116982327450206224) (lf 990866691792273416) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 963849490866290704) (lf 990900775847247920) (lf 8633913991695749628042)) (node (lf 104576584825608357357961242) (lf 783720896786710572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 122604942589964) (lf 16980599019) (lf 16980599019))) (node (node (lf 774704907479523460) (lf 1135014318951071772) (lf 1062926485121990668) (lf 774704907479523460)) (node (lf 169332575600660) (lf 11543085080) (lf 9002956972751445442630) (lf 169332575600660)) (node (lf 942183) (lf 95662746550318) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 91266445205542) (lf 3375377) (lf 3375377))) (node (node (lf 954848892909928580) (lf 119859854393398) (lf 8707809040083765051412) (lf 954848892909928580)) (node (lf 7047012361) (lf 1117024657037197336) (lf 7047012361) (lf 7047012361)) (node (lf 16040960235) (lf 12482887738) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 1004423676470984774) (lf 3522875) (lf 3522875))) (node (node (lf 778255) (lf 1117024659922944112) (lf 120953259130916) (lf 778255)) (node (lf 8043744303020015894674) (lf 8855392004271011168284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 9298276022413756923988) (lf 7852679219) (lf 7852679219)) (node (lf 3260781) (lf 7748299118475156291592) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2751602697) (lf 1597464) (lf 9002677717688710758412) (lf 2751602697)) (node (lf 15906218125) (lf 123154966773776) (lf 1098993765584617520) (lf 15906218125)) (node (lf 68725987057755) (lf 1008900880973873196) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227553884) (lf 1004411578487455764) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 26939175854089) (lf 1008913530189774888) (lf 6567788569145960087572) (lf 26939175854089)) (node (lf 12550758555) (lf 1116988373152940056) (lf 1098992666073170000) (lf 12550758555)) (node (lf 1990819) (lf 123156980039726) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 107758515421232) (lf 3440925) (lf 3440925))) (node (node (lf 1261025489527668744) (lf 1008908582051905594) (lf 1062940778772611108) (lf 1261025489527668744)) (node (lf 128657491845314) (lf 7895981168451274506268) (lf 128657491845314) (lf 128657491845314)) (node (lf 110016824881924623630630956) (lf 9298167921729048674362) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490121) (lf 1062972121162809418) (lf 3490121) (lf 3490121))) (node (node (lf 319523) (lf 1080943082922508304) (lf 891803992664358950) (lf 319523)) (node (lf 12544308438262509764628) (lf 774711498508697640) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867093) (lf 1004379691844468744) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473785) (lf 1062924286098178056) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90119) (lf 3244411) (lf 7305658325498614562824) (lf 90119)) (node (lf 1466531) (lf 6420169578360718196752) (lf 945847188192903206) (lf 1466531)) (node (lf 121510330785989) (lf 7895981175048344272936) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 1004393985495842824) (lf 8389566549) (lf 8389566549))) (node (node (lf 79174032212100) (lf 119859854393368) (lf 882782497342259212) (lf 79174032212100)) (node (lf 91277957943850287122169870) (lf 1116971880478785552) (lf 134148204068912) (lf 91277957943850287122169870)) (node (lf 68725987057749) (lf 7822257251347178405932) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 945837291984273428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 82209907356971112272592904) (lf 783720896249823267) (lf 9002758786880050085908) (lf 82209907356971112272592904)) (node (lf 1532061) (lf 116553870131224) (lf 1098999263142936668) (lf 1532061)) (node (lf 7852597349) (lf 1008901980485697582) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 122609103093808) (lf 3408159) (lf 3408159))) (node (node (lf 3959644179) (lf 1135014320964337722) (lf 891806189405683748) (lf 3959644179)) (node (lf 61028331806795) (lf 9297933718055750565916) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091627) (lf 14362001486) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293515) (lf 1004423677142073424) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 92369916026920) (lf 74773770403848) (lf 1335443)) (node (lf 26940786663461) (lf 8264898028930557345808) (lf 882798992432857130) (lf 26940786663461)) (node (lf 12618104422856248672278) (lf 1134999473396039720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 122604674154504) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 774708756574732316) (lf 9002776796880513089548) (lf 13624270987)) (node (lf 62125695688721) (lf 774704900767711256) (lf 9003074055346641010738) (lf 62125695688721)) (node (lf 139103322218653) (lf 963864884029276204) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 122607492284452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570256915) (lf 1008900885470511148) (lf 7231925398996240449556) (lf 5570256915)) (node (lf 1630403) (lf 14362001432) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1008908577555300406) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 1004423675128807474) (lf 3162411) (lf 3162411))) (node (node (lf 51129237020685) (lf 16912769148) (lf 97863514603556) (lf 51129237020685)) (node (lf 12396716473473078771728) (lf 963856087936057372) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194343) (lf 138552827412566) (lf 16175194343) (lf 16175194343)) (node (lf 3359063) (lf 1062970465587028060) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 891787499989942280) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 783705503623921680) (lf 97863514603568) (lf 90067113590792198824411146)) (node (lf 136354475983060) (lf 8265096200508301541416) (lf 136354475983060) (lf 136354475983060)) (node (lf 1693423836756607080) (lf 891789698409218060) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 86321394720907) (lf 981870486713819164) (lf 9002893890470824935436) (lf 86321394720907)) (node (lf 102266595197074) (lf 837761893560287256) (lf 9003002007648207601732) (lf 102266595197074)) (node (lf 1843297) (lf 8265123224305089069100) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 134148203995172) (lf 3227907) (lf 3227907))) (node (node (lf 1677893637) (lf 1008913530592428078) (lf 7748524305053594992660) (lf 1677893637)) (node (lf 47834057990151) (lf 1117009263874179096) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258153) (lf 1135023662652096566) (lf 7047258153) (lf 7047258153)) (node (lf 3359031) (lf 1062957271447494724) (lf 3359031) (lf 3359031))) (node (node (lf 990878240020267148) (lf 1008926174237950042) (lf 1062960569982205988) (lf 990878240020267148)) (node (lf 102158438002440724053245970) (lf 123155772080156) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991998988336) (lf 1008926169741606990) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490145) (lf 7305541231908302716936) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 107212852920344) (lf 666609713080860684) (lf 11208417415)) (node (lf 24741897609229) (lf 1134986279256506384) (lf 111057654333488) (lf 24741897609229)) (node (lf 138003542139083) (lf 7895990184446622285868) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 122605478903828) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723143) (lf 107213658439720) (lf 81367081975828) (lf 5301723143)) (node (lf 2039977) (lf 1008900880973791256) (lf 9003074066341757288518) (lf 2039977)) (node (lf 1990885) (lf 1116988373153005614) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 882798991828877354) (lf 3522833) (lf 3522833))) (node (node (lf 3691175955) (lf 136352529055798) (lf 1062930883168501780) (lf 3691175955)) (node (lf 1477224662940811272) (lf 92369446043676) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040943787) (lf 138550948364346) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 1098987168514957382) (lf 3227973) (lf 3227973))) (node (node (lf 1237135) (lf 702640708586242064) (lf 1099008059235991588) (lf 1237135)) (node (lf 51132995625029) (lf 8855401011470265925660) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 9298239994716249522262) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 747672307484622856) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 7231889363602151653384) (lf 1106053)) (node (lf 30239724216359) (lf 702640711941718032) (lf 882798990016774186) (lf 30239724216359)) (node (lf 134704470319253) (lf 9150359772062875484200) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 882780300131205128) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 92368641532036) (lf 131952334995480) (lf 76972793561100) (lf 92368641532036)) (node (lf 131403384971431) (lf 9298113855443775946768) (lf 8117459203021131530290) (lf 131403384971431)) (node (lf 12839492374438441861204) (lf 8855274919476792344620) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549853) (lf 81370840555540) (lf 16980549853) (lf 16980549853))) (node (node (lf 114908697059469) (lf 837764099630121004) (lf 8707628896098669903892) (lf 114908697059469)) (node (lf 2072749) (lf 136347495350296) (lf 2072749) (lf 2072749)) (node (lf 7315693637) (lf 9150539919346505515054) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 120952655151152) (lf 3178789) (lf 3178789))) (node (node (lf 10537361547) (lf 14228414548) (lf 1098971775351734308) (lf 10537361547)) (node (lf 100949364644900102929432590) (lf 783712102304301084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091565) (lf 16643981390) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440975) (lf 1062972121565462608) (lf 3440975) (lf 3440975)))) (node (node (node (lf 872488965) (lf 107212047581200) (lf 801715507442368520) (lf 872488965)) (node (lf 57727649128487) (lf 6420241635954756255760) (lf 909820590197129258) (lf 57727649128487)) (node (lf 14430134423) (lf 9297996775047603634216) (lf 14430134423) (lf 14430134423)) (node (lf 16712130791) (lf 1099000913752653832) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 89620667088924) (lf 936825693676109836) (lf 7453250302387237781643)) (node (lf 62125695639569) (lf 10469212184) (lf 891820485338775620) (lf 62125695639569)) (node (lf 9298167940976811344028) (lf 1116987273641574444) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023663) (lf 122608834625572) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 1080958476085649452) (lf 801722104512135188) (lf 12013707411)) (node (lf 11953940565910645915652) (lf 16643981336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 14362001462) (lf 6912794663) (lf 6912794663)) (node (lf 3440941) (lf 1099000916571226162) (lf 3440941) (lf 3440941))) (node (node (lf 10478164980977407000588) (lf 123158389325902) (lf 936856480001851428) (lf 10478164980977407000588)) (node (lf 16107839632) (lf 1116978477548355612) (lf 16107839632) (lf 16107839632)) (node (lf 1080995317913796782) (lf 138553095848026) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3539287) (lf 129749620686943) (lf 3539287) (lf 3539287)))) (node (node (node (lf 882786900221427845) (lf 963877532305375248) (lf 9002920909869565952008) (lf 882786900221427845)) (node (lf 102815948431499) (lf 8855220860888101011472) (lf 936856480001851440) (lf 102815948431499)) (node (lf 1794139) (lf 8855401018067335692328) (lf 1794139) (lf 1794139)) (node (lf 2040053) (lf 936825694683004940) (lf 2040053) (lf 2040053))) (node (node (lf 95117487743109) (lf 1008895937198424092) (lf 9002920912068589207564) (lf 95117487743109)) (node (lf 3422855189) (lf 1008898681950502936) (lf 909835983359918150) (lf 3422855189)) (node (lf 106390194929471084095471648) (lf 9150593961442522431532) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3318163) (lf 1004410480183771174) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 102265520603190) (lf 909808495569223700) (lf 83418980732527781374738436)) (node (lf 126457193447558) (lf 1135024762163740696) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121032745) (lf 1008926169741606966) (lf 8121032745) (lf 8121032745)) (node (lf 3506487) (lf 909835982755938374) (lf 3506487) (lf 3506487))) (node (node (lf 516129) (lf 1135026965952036954) (lf 114356189265956) (lf 516129)) (node (lf 133605092925651) (lf 954848888547295260) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124990160) (lf 1117024657037197390) (lf 132507124990160) (lf 132507124990160)) (node (lf 3195235) (lf 9002641686692668473352) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13745036271623) (lf 107213926793240) (lf 7231790286609372577804) (lf 13745036271623)) (node (lf 59926672416805) (lf 8264979093723850162192) (lf 990906273405468720) (lf 59926672416805)) (node (lf 9224371956933029675210) (lf 9297942734051098345516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 81370236190740) (lf 2072701) (lf 2072701))) (node (node (lf 11745239183) (lf 92369916117032) (lf 936830091722522644) (lf 11745239183)) (node (lf 11584834533905444192282) (lf 95661135872024) (lf 1062960569982451786) (lf 11584834533905444192282)) (node (lf 1990887) (lf 8855274920576303972398) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 990885382885965866) (lf 3424537) (lf 3424537))) (node (node (lf 14429642887) (lf 13087752250) (lf 91262686642212) (lf 14429642887)) (node (lf 58829979639883) (lf 9297915703657241051164) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 8855392020763685584954) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 945866978798223434) (lf 3162439) (lf 3162439))) (node (node (lf 2214830097) (lf 79168461275152) (lf 801732000116785190) (lf 2214830097)) (node (lf 46734814781461) (lf 8855446047466539712540) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 9298240000213807661152) (lf 16846315731) (lf 16846315731)) (node (lf 3539313) (lf 882780298319003656) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 8707628889501600137224) (lf 1597573)) (node (lf 96218610196615) (lf 8855139796094808195088) (lf 1062942977795948586) (lf 96218610196615)) (node (lf 16443416773) (lf 7822203205952626606120) (lf 16443416773) (lf 16443416773)) (node (lf 139104664461525) (lf 1004413776705437704) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2885902347) (lf 136352529055768) (lf 747674510937079820) (lf 2885902347)) (node (lf 130853629149350) (lf 9298140877041540218896) (lf 8117504239017405317170) (lf 130853629149350)) (node (lf 123709890978005) (lf 116559775957036) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056887) (lf 1098959680724000788) (lf 1056887) (lf 1056887))) (node (node (lf 936828446616682632) (lf 11543273516) (lf 891794094777827348) (lf 936828446616682632)) (node (lf 516151) (lf 954865381221548056) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 8855446057362144362542) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 129749620613168) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 14631067738) (lf 114354578391076) (lf 14698111123)) (node (lf 5436465169) (lf 8264925057125391384604) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399415980) (lf 123159530176596) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260753) (lf 115455701016658) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409392645) (lf 878294295977984016) (lf 7674728314962298044424) (lf 1409392645)) (node (lf 57727112224777) (lf 774698305979777040) (lf 9002947950159027896362) (lf 57727112224777)) (node (lf 135804116164807) (lf 119858042454056) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516142806) (lf 122604942032908) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 24740152582149) (lf 837755297094647836) (lf 1098955282677366796) (lf 24740152582149)) (node (lf 11216124826914795094032) (lf 981870486713761816) (lf 9002920942854914785348) (lf 11216124826914795094032)) (node (lf 1826911) (lf 8265096202707324796972) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 115455096930340) (lf 8658067569) (lf 8658067569))) (node (node (lf 12013756563) (lf 1135001675037114412) (lf 7674728321559367811092) (lf 12013756563)) (node (lf 125357547602052) (lf 119852807864344) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 16643981366) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 1004413780731969604) (lf 3506479) (lf 3506479))) (node (node (lf 121506572230805) (lf 138549404860494) (lf 1062957271447273508) (lf 121506572230805)) (node (lf 1728595) (lf 8264979100320919928860) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 136355548954736) (lf 62129722695729) (lf 62129722695729)) (node (lf 3244381) (lf 1099008059235991647) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2617368583) (lf 1008913528579162128) (lf 9002947931467330224136) (lf 2617368583)) (node (lf 8633913991695816810658) (lf 9664118800) (lf 1062957271447273520) (lf 8633913991695816810658)) (node (lf 51133398212635) (lf 9298167911833444024360) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 990868890211549196) (lf 8255135803) (lf 8255135803))) (node (node (lf 774698310208405636) (lf 1116982328255512604) (lf 9002947933666353479692) (lf 774698310208405636)) (node (lf 169328146415636) (lf 783720896249823256) (lf 936857581124190278) (lf 169328146415636)) (node (lf 843877) (lf 9298276000423524368428) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 936839988334166054) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 13086867510) (lf 8707800032884510294036) (lf 954848892909928580)) (node (lf 4765294601) (lf 1080987063388209176) (lf 4765294601) (lf 4765294601)) (node (lf 7315742763) (lf 1117024657037197366) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 945864779774967878) (lf 3440955) (lf 3440955))) (node (node (lf 778267) (lf 1117015865977405536) (lf 115455700910116) (lf 778267)) (node (lf 133605361377491) (lf 1116978477548552220) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175169744) (lf 9298167936022699835476) (lf 16175169744) (lf 16175169744)) (node (lf 3211625) (lf 6567707497755597504520) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1677795333) (lf 102265520603160) (lf 8117234002149041668108) (lf 1677795333)) (node (lf 11611234445) (lf 9664315408) (lf 990907372917112880) (lf 11611234445)) (node (lf 9224371956382669815962) (lf 954857684640120876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 882786897200971796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 963877533915988008) (lf 1062930883167944724) (lf 1187857)) (node (lf 12550824107) (lf 954858784151683096) (lf 990906274210873424) (lf 12550824107)) (node (lf 1925315) (lf 116559910174766) (lf 1925315) (lf 1925315)) (node (lf 3244315) (lf 1098971775352168490) (lf 3244315) (lf 3244315))) (node (node (lf 1261025489527685140) (lf 963872585778118714) (lf 909818389160312868) (lf 1261025489527685140)) (node (lf 12175328513094792527882) (lf 94568469331996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 9150566947541339553850) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375433) (lf 111057654505546) (lf 3375433) (lf 3375433))) (node (node (lf 6509830161) (lf 954842291477086224) (lf 882796793409601574) (lf 6509830161)) (node (lf 64327672045589) (lf 9298239962830412316700) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 122608700391487) (lf 2007157) (lf 2007157)) (node (lf 3408249) (lf 945830694041714696) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 891787497708060680) (lf 1597575)) (node (lf 8486285992611741450374) (lf 6420223621556246741008) (lf 8707664936990316838954) (lf 8486285992611741450374)) (node (lf 134705007206549) (lf 9297942731852075089960) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 1004418174752014344) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403029131) (lf 138551552344088) (lf 7305676342096147333132) (lf 10403029131)) (node (lf 26941189365777) (lf 9150666003643397701648) (lf 990889781536456754) (lf 26941189365777)) (node (lf 121510733455517) (lf 131952938975276) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 122606686879780) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 954870334929666092) (lf 990873288056373268) (lf 1204243)) (node (lf 581699) (lf 1116994970222805016) (lf 581699) (lf 581699)) (node (lf 134156258156740) (lf 9298239972726016966702) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227943) (lf 1004413779524010034) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 16107462768) (lf 134148203610148) (lf 8043618171440365453450)) (node (lf 7584096337) (lf 837755296490635292) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 119861129461846) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 1098993765584724050) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630683653) (lf 107212047826960) (lf 8707745983091911983112) (lf 4630683653)) (node (lf 11342758024) (lf 8264916043329066860560) (lf 9003074050948594499626) (lf 11342758024)) (node (lf 16711950551) (lf 138549740404776) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515496) (lf 122604942131212) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887652990688889487364) (lf 89620667285532) (lf 7305793435686459179020) (lf 9887652990688889487364)) (node (lf 3691405331) (lf 1134992876326060056) (lf 8117513256112264724548) (lf 3691405331)) (node (lf 778319) (lf 8265105209906579554348) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 6980100132) (lf 8657969249) (lf 8657969249))) (node (node (lf 1220629) (lf 107214061289518) (lf 8707745989688981749780) (lf 1220629)) (node (lf 5839118407) (lf 138546787237912) (lf 5839118407) (lf 5839118407)) (node (lf 8121032807) (lf 136347495546934) (lf 8121032807) (lf 8121032807)) (node (lf 3375413) (lf 990899676537126980) (lf 3375413) (lf 3375413))) (node (node (lf 10537312397) (lf 1080980471888609364) (lf 1062958370958917668) (lf 10537312397)) (node (lf 50033618214931) (lf 10469621788) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926083956785) (lf 981901273039798350) (lf 70926083956785) (lf 70926083956785)) (node (lf 3375457) (lf 6272523563778688778248) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 1116999919636250640) (lf 9003001974662858768392) (lf 11208302727)) (node (lf 1417261) (lf 981863889644208144) (lf 108858631045168) (lf 1417261)) (node (lf 104576584825608357357895706) (lf 6862972516317008347180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 1062926485121916940) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 774711505823563816) (lf 1098955282677825548) (lf 1171471)) (node (lf 65424633258023) (lf 94563234840600) (lf 990900776652734534) (lf 65424633258023)) (node (lf 942187) (lf 954858784151748654) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 122606687420454) (lf 3408145) (lf 3408145))) (node (node (lf 116558702747780) (lf 123156241842230) (lf 9002956945263654748180) (lf 116558702747780)) (node (lf 7047094341) (lf 1135039055815114776) (lf 7047094341) (lf 7047094341)) (node (lf 16846266603) (lf 119859250413626) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 108858631249990) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 1117024662070427760) (lf 1062970465587003428) (lf 86441664369572614215221262)) (node (lf 8929188018558074372242) (lf 9150539909450900865052) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896947) (lf 8855446079352376918102) (lf 7986896947) (lf 7986896947)) (node (lf 3342701) (lf 8117233999950018412552) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2751668233) (lf 13086867480) (lf 747674506507878412) (lf 2751668233)) (node (lf 129753983303820) (lf 131951059927056) (lf 120953259130928) (lf 129753983303820)) (node (lf 53332555816989) (lf 1080958476085542956) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020088513050675347548) (lf 909808494965243924) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26939175837705) (lf 1080956280485314600) (lf 7231871355800711905300) (lf 26939175837705)) (node (lf 16845856939) (lf 1135002771930857496) (lf 990907373722501202) (lf 16845856939)) (node (lf 1597603) (lf 131953073193006) (lf 1597603) (lf 1597603)) (node (lf 3473693) (lf 122608700391472) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1098969576328445988) (lf 1269787)) (node (lf 119860392116362) (lf 8043555121041219354652) (lf 119860392116362) (lf 119860392116362)) (node (lf 13429734148749317144620) (lf 9150666026733141884986) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162443) (lf 1099000918181838922) (lf 3162443) (lf 3162443))) (node (node (lf 352291) (lf 1116971880478343184) (lf 9002902911963730853926) (lf 352291)) (node (lf 14832804051) (lf 6862963506918730334248) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 666607518017028104) (lf 8389599349) (lf 8389599349)) (node (lf 3506553) (lf 1098953083654012936) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 747672311913824264) (lf 155655)) (node (lf 3020234789) (lf 702640710331105296) (lf 9002956955159259398182) (lf 3020234789)) (node (lf 121510330785941) (lf 8043555127638289121320) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 1004396184519131144) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 756683911430455428) (lf 123156241842200) (lf 891789696731217932) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 1134986279256702992) (lf 1099008059235991600) (lf 91277957943850287122137102)) (node (lf 53332555767837) (lf 7896044227642150830124) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599021) (lf 1004418175557320724) (lf 16980599021) (lf 16980599021))) (node (node (lf 82209907429036952849072140) (lf 783720897659125804) (lf 6567806583544469602324) (lf 82209907429036952849072140)) (node (lf 2072763) (lf 117653515976728) (lf 9003074078436385194076) (lf 2072763)) (node (lf 7047258181) (lf 1116988373153202222) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 114355585286192) (lf 3440927) (lf 3440927))) (node (node (lf 6107389979) (lf 1335374) (lf 936842186350477348) (lf 6107389979)) (node (lf 61028197556295) (lf 783712100693688348) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 14630469710) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342667) (lf 114356189388880) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 94568939282476) (lf 1062924286098276360) (lf 1597587)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 7674737340853250474026) (lf 22542605918217)) (node (lf 12618104422856248573974) (lf 102265856147496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 1062924286098661384) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 774704902311346204) (lf 801717702841729036) (lf 11476885643)) (node (lf 26941055115281) (lf 783712100156669976) (lf 7674737355146901635140) (lf 26941055115281)) (node (lf 139103053717661) (lf 981879282807193644) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 107758515421220) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 1008900880973979692) (lf 7305712375291212873748) (lf 5570453523)) (node (lf 1663171) (lf 14630469656) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1080966172666970166) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 122607492726834) (lf 3195179) (lf 3195179))) (node (node (lf 10477894764999764770828) (lf 16913031292) (lf 1062947375842476068) (lf 10477894764999764770828)) (node (lf 132506252353681) (lf 981870486713974812) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 123159932829786) (lf 16175194287) (lf 16175194287)) (node (lf 3424599) (lf 1062972122370768988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 89619861979152) (lf 8707754990291166740488) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 6862972500923845558288) (lf 1062947375842476080) (lf 90068884478223274941366282)) (node (lf 16644751572) (lf 8855392010868080934952) (lf 16644751572) (lf 16644751572)) (node (lf 16712130805) (lf 1004411577950584844) (lf 16712130805) (lf 16712130805))) (node (node (lf 95117487743115) (lf 981874339434151964) (lf 891789699013197836) (lf 95117487743115)) (node (lf 133053390676130) (lf 11274616856) (lf 1062957271447568452) (lf 133053390676130)) (node (lf 12987084341976450695248) (lf 9150566939844758159404) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3260675) (lf 134155384815652) (lf 3260675) (lf 3260675))) (node (node (lf 5704458261) (lf 1116999921649516590) (lf 891794097059708948) (lf 5704458261)) (node (lf 98531217821735768159698950) (lf 1135023662652096536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 1008923970718318646) (lf 8121098345) (lf 8121098345)) (node (lf 3408183) (lf 1062972120760156228) (lf 3408183) (lf 3408183))) (node (node (lf 270363) (lf 1008926176385433690) (lf 1098989367538040868) (lf 270363)) (node (lf 102158438020455122562727954) (lf 131951865233436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991730552880) (lf 1135026961187029070) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3514795) (lf 7674476113383164837896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 92369915805720) (lf 6272559594774731063308) (lf 13355901063)) (node (lf 59926403964965) (lf 102264245534736) (lf 1062960569982206000) (lf 59926403964965)) (node (lf 138003542139035) (lf 8264925065921484406828) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 1004393986301149204) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 837761900606865448) (lf 801722100888141844) (lf 5301985295)) (node (lf 2031784) (lf 1080958476085461016) (lf 936859780147445834) (lf 2031784)) (node (lf 1876163) (lf 1135002771930923054) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 1004410480452206634) (lf 3326229) (lf 3326229))) (node (node (lf 5838659603) (lf 138549404860470) (lf 1098959680724336660) (lf 5838659603)) (node (lf 1477237857751449608) (lf 7822176177757792567324) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16846250187) (lf 1008908577555464250) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 1099000917913403462) (lf 3260741) (lf 3260741))) (node (node (lf 1826959) (lf 756683904919994384) (lf 765703203097755686) (lf 1826959)) (node (lf 64327672045651) (lf 9150548916650155622428) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 9298167939321234718810) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 765686706262540296) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 7305676339897124077576) (lf 1138821)) (node (lf 30239724199943) (lf 7822122127965194256400) (lf 891806189405732906) (lf 30239724199943)) (node (lf 14832804037) (lf 9297933724652820332584) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028069) (lf 1004410478170505224) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1138699) (lf 131948912074776) (lf 1062926485121433612) (lf 1138699)) (node (lf 131403384971407) (lf 9150548910053085855760) (lf 9002902918560800620594) (lf 131403384971407)) (node (lf 12839366271999406669852) (lf 9150422824656682041388) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980484317) (lf 122605479460884) (lf 16980484317) (lf 16980484317))) (node (node (lf 114908697059465) (lf 878304193461829676) (lf 9002776801278559600660) (lf 114908697059465)) (node (lf 2072733) (lf 138546787041304) (lf 2072733) (lf 2072733)) (node (lf 7315693605) (lf 9298113871936450363438) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 122610311200816) (lf 3195173) (lf 3195173))) (node (node (lf 12550643867) (lf 14228676692) (lf 97859890708516) (lf 12550643867)) (node (lf 1712209) (lf 7822203199355556839452) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 16912449614) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457359) (lf 1098992666072973375) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409359877) (lf 734172510832263184) (lf 9002812823478508863496) (lf 1409359877)) (node (lf 57727112241161) (lf 774698304369164304) (lf 8117504234619358806058) (lf 57727112241161)) (node (lf 16577650887) (lf 11274928168) (lf 16577650887) (lf 16577650887)) (node (lf 16712130775) (lf 666609717040283660) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 107212853133340) (lf 990868890009862156) (lf 1155085)) (node (lf 11215841098488869093392) (lf 85767141687320) (lf 8707755023276515573828) (lf 11215841098488869093392)) (node (lf 1135030266232520860) (lf 1135001672419491884) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 111057050353700) (lf 1958111) (lf 1958111))) (node (node (lf 14161191059) (lf 1080971124496269356) (lf 8707664924895688933396) (lf 14161191059)) (node (lf 125908377182341) (lf 16912449560) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 14630469686) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 891820484734795844) (lf 3359023) (lf 3359023))) (node (node (lf 10478164982626875768844) (lf 131952334995534) (lf 945863679390810148) (lf 10478164982626875768844)) (node (lf 131956429430928) (lf 1134992876326273052) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 131956428636256) (lf 1974385) (lf 1974385)) (node (lf 3391835) (lf 129757338239080) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 981874338628845584) (lf 8117504215927661133832) (lf 1105927)) (node (lf 102816082649227) (lf 9150368766067990708240) (lf 945863679390810160) (lf 102816082649227)) (node (lf 51133398278219) (lf 8855419032465845207080) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1004417075508805644) (lf 2056315) (lf 2056315))) (node (node (lf 95118293082253) (lf 1008892084880957468) (lf 8117504218126684389388) (lf 95118293082253)) (node (lf 7852154917) (lf 1080956277062172696) (lf 8707773038774536716358) (lf 7852154917)) (node (lf 12987084341976450596896) (lf 9298167914032467279916) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3350935) (lf 891803992060379174) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 107214866432054) (lf 9002920916466635718676) (lf 117108525670547)) (node (lf 1035945575395639430) (lf 1008926169741606936) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 1080987063388209206) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522871) (lf 1004413780866187334) (lf 3522871) (lf 3522871))) (node (node (lf 778273) (lf 1080987066810892384) (lf 1062963868517138468) (lf 778273)) (node (lf 118211795902611) (lf 981870486714171420) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175186156) (lf 1135039055815114830) (lf 16175186156) (lf 16175186156)) (node (lf 3228003) (lf 666607514057605128) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1140924423) (lf 107214061027352) (lf 7305577262904345001996) (lf 1140924423)) (node (lf 59926672416781) (lf 8855274904083629555728) (lf 114356189265968) (lf 59926672416781)) (node (lf 8191345281055680184474) (lf 837764092583657516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 122605479002132) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11745222795) (lf 107213658636328) (lf 945837291111481364) (lf 11745222795)) (node (lf 11585104751532957909034) (lf 837765192095219736) (lf 1098989367538286666) (lf 11585104751532957909034)) (node (lf 1892547) (lf 9150422825756193669166) (lf 1892547) (lf 1892547)) (node (lf 3473689) (lf 1004423674591936554) (lf 3473689) (lf 3473689))) (node (node (lf 117657878806662) (lf 102265520767034) (lf 801731996492808228) (lf 117657878806662)) (node (lf 50033081278475) (lf 6420241642551826022428) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 9150539925943575281722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211591) (lf 1004418179181199434) (lf 3211591) (lf 3211591))) (node (node (lf 6509830173) (lf 837748699420622864) (lf 9002812839971183280166) (lf 6509830173)) (node (lf 64327135158293) (lf 9150593952646429409308) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 9298276029010826690656) (lf 16846315699) (lf 16846315699)) (node (lf 3277173) (lf 891787497707962376) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 9002776794681489833992) (lf 1138823)) (node (lf 127005338443943) (lf 9150287701274697891856) (lf 1098971775351783466) (lf 127005338443943)) (node (lf 14295802005) (lf 8264925063722461151272) (lf 14295802005) (lf 14295802005)) (node (lf 9298276040563618513108) (lf 936823495659749384) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5033385995) (lf 138546786885656) (lf 8707610877302113878028) (lf 5033385995)) (node (lf 130853629149326) (lf 8855446040869469945872) (lf 8707800049377184710706) (lf 130853629149326)) (node (lf 139103322218715) (lf 117659287601196) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 1098959680724262932) (lf 1056879) (lf 1056879))) (node (node (lf 114358941237388) (lf 13087637548) (lf 909808493555744788) (lf 114358941237388)) (node (lf 516143) (lf 963872580610506776) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 9150593962542034059310) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 134148203995184) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 14631329882) (lf 120952453464100) (lf 12550627467)) (node (lf 62128917192783) (lf 8855220867485170778140) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135037413930598572) (lf 131955623329876) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162451) (lf 122609640210514) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 7748515291257270468616) (lf 2483134469)) (node (lf 57727649128457) (lf 7822194185559232315408) (lf 990885383489945642) (lf 57727649128457)) (node (lf 9076798001593970114710) (lf 123156577386536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1004393985764278284) (lf 2039929) (lf 2039929))) (node (node (lf 24740957921293) (lf 878304192388087836) (lf 7231925394598193938444) (lf 24740957921293)) (node (lf 11216124826914660876304) (lf 1008892084880637976) (lf 8117504248913009967172) (lf 11216124826914660876304)) (node (lf 794719) (lf 8855392013067104190508) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 122609640030244) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161240211) (lf 1135014320024813612) (lf 7748515297854340235284) (lf 14161240211)) (node (lf 1026937276495052932) (lf 123151745400856) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 16912449590) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 936856481008582724) (lf 3178801) (lf 3178801))) (node (node (lf 10537361549) (lf 138551552344142) (lf 1098986069003108388) (lf 10537361549)) (node (lf 50033618231379) (lf 8855274910680699322396) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722499121) (lf 138554572243056) (lf 62129722499121) (lf 62129722499121)) (node (lf 3277149) (lf 1099008066416705644) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4765048839) (lf 1080953530431176720) (lf 8117513223126915891208) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 79170072133648) (lf 1098986069003108400) (lf 8633859947400709554314)) (node (lf 67626072694859) (lf 9150666016837537234984) (lf 67626072694859) (lf 67626072694859)) (node (lf 114248065300118170422165562) (lf 1004423672578670604) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 774704907479523466) (lf 1116999920441557020) (lf 9002956940865608237068) (lf 774704907479523466)) (node (lf 169332575715364) (lf 94561624227864) (lf 9002947965552190685254) (lf 169332575715364)) (node (lf 876645) (lf 837765192095285294) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 1004418176765280294) (lf 3293453) (lf 3293453))) (node (node (lf 116558702747794) (lf 116561319460918) (lf 9002947938064399990804) (lf 116558702747794)) (node (lf 7047094343) (lf 1117015860944044056) (lf 7047094343) (lf 7047094343)) (node (lf 8255266891) (lf 1135039055815114806) (lf 8255266891) (lf 8255266891)) (node (lf 3473723) (lf 1004418178912763974) (lf 3473723) (lf 3473723))) (node (node (lf 188431) (lf 1135030262339436640) (lf 1062964968028782628) (lf 188431)) (node (lf 133605092909203) (lf 1134992876326469660) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 9150666041026793046100) (lf 1990771) (lf 1990771)) (node (lf 3178861) (lf 7231790284410349322248) (lf 3178861) (lf 3178861)))) (node (node (node (lf 22541666230281) (lf 107214866432024) (lf 666609717644263436) (lf 22541666230281)) (node (lf 15906218155) (lf 116557896908816) (lf 115455700910128) (lf 15906218155)) (node (lf 1810525) (lf 963864884029079596) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619436) (lf 1004410478975811604) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 26939175854093) (lf 981891932425502760) (lf 1098959680723779604) (lf 26939175854093)) (node (lf 12550824091) (lf 1008901980485435416) (lf 9003002014245277368400) (lf 12550824091)) (node (lf 1925283) (lf 117659421818926) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 1099000916034355242) (lf 3375389) (lf 3375389))) (node (node (lf 1261021641035644936) (lf 981886984287633466) (lf 936839987327189028) (lf 1261021641035644936)) (node (lf 12175328519691862294538) (lf 774704903049543708) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68726792429613) (lf 8855446063959214129210) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424585) (lf 122609103339594) (lf 3424585) (lf 3424585))) (node (node (lf 1335331) (lf 981863889643962384) (lf 9002893904764476096550) (lf 1335331)) (node (lf 64327135043605) (lf 9298275991627431346204) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131123) (lf 14966128703) (lf 8121131123) (lf 8121131123)) (node (lf 3424633) (lf 990866690986508296) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 909801896485978120) (lf 1204363)) (node (lf 1035920284480454790) (lf 6862945479326081286160) (lf 9002812842170206535722) (lf 1035920284480454790)) (node (lf 134704470204565) (lf 11274731560) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 990866691188293640) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11476770955) (lf 756694358065217564) (lf 7674611223571009454092) (lf 11476770955)) (node (lf 62125695688749) (lf 9298239956233342550032) (lf 9003001997752602951730) (lf 62125695688749)) (node (lf 139103053766813) (lf 136350985551916) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 93464864047140) (lf 1007711) (lf 1007711))) (node (node (lf 1812111379) (lf 981879287706239020) (lf 81370840170516) (lf 1812111379)) (node (lf 614467) (lf 1135009369000722456) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 9298276001523035996206) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 936846585403932722) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 16107724912) (lf 882803388063301668) (lf 1286173)) (node (lf 6510223377) (lf 10469425180) (lf 6510223377) (lf 6510223377)) (node (lf 7584210991) (lf 123159664394326) (lf 7584210991) (lf 7584210991)) (node (lf 3342675) (lf 1099000918718709842) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630814725) (lf 837759150552727568) (lf 9002893888271801679880) (lf 4630814725)) (node (lf 1400875) (lf 8855211853688846254096) (lf 882803388063301680) (lf 1400875)) (node (lf 16711950549) (lf 1008898681950814248) (lf 16711950549) (lf 16711950549)) (node (lf 1693423836756623476) (lf 1004400582834143244) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 9887652997286160605194) (lf 107212853329948) (lf 7674728317161321299980) (lf 9887652997286160605194)) (node (lf 7717969971) (lf 774711497837576216) (lf 945863680867319876) (lf 7717969971)) (node (lf 1843423) (lf 8855401020266358947884) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 14966128676) (lf 3162371) (lf 3162371))) (node (node (lf 1946329107) (lf 954870335063883822) (lf 9002893894868871446548) (lf 1946329107)) (node (lf 6912860231) (lf 981901273039798296) (lf 6912860231) (lf 6912860231)) (node (lf 7047274537) (lf 138546787237942) (lf 7047274537) (lf 7047274537)) (node (lf 3391797) (lf 1004423676336767044) (lf 3391797) (lf 3391797))) (node (node (lf 121506572181645) (lf 1117009268907638868) (lf 1098987168514752548) (lf 121506572181645)) (node (lf 63228026183699) (lf 116558702215196) (lf 63228026183699) (lf 63228026183699)) (node (lf 111225898279995991999184976) (lf 1080980466318344270) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3408225) (lf 630578717843881992) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 1134996725959720976) (lf 1062924286098735112) (lf 13355786375)) (node (lf 26941055131685) (lf 1008885487811084304) (lf 1062958370958917680) (lf 26941055131685)) (node (lf 121510733439179) (lf 95669054717996) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 1062972117002059788) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 878296496611885096) (lf 9003074034455920082956) (lf 3154255887)) (node (lf 11437260579116744491030) (lf 954857684640038936) (lf 9003002008747719229510) (lf 11437260579116744491030)) (node (lf 106994141370981130044981282) (lf 963865983540707374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 1062972118746890278) (lf 3440913) (lf 3440913))) (node (node (lf 1237015) (lf 123158389325878) (lf 990873288862040084) (lf 1237015)) (node (lf 5436383241) (lf 1135043453861691416) (lf 5436383241) (lf 5436383241)) (node (lf 15906726091) (lf 123157785346106) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 122608834904134) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 1135039058432458864) (lf 1098999263142838308) (lf 1269911)) (node (lf 8929206032956583854226) (lf 9298113862040845713436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 9150593984532266614870) (lf 7718199347) (lf 7718199347)) (node (lf 3285391) (lf 666607518621007880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454791) (lf 116561319460888) (lf 765688905285795852) (lf 92918464454791)) (node (lf 1433647) (lf 136349106503696) (lf 1062970465587003440) (lf 1433647)) (node (lf 68725718605909) (lf 1116987273641377836) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824900700) (lf 1004413777510744084) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 44531361882121) (lf 1080971124227833896) (lf 7305658332095684329492) (lf 44531361882121)) (node (lf 16845856923) (lf 102258474139672) (lf 9003002015344788996178) (lf 16845856923)) (node (lf 8929278100447367282850) (lf 136351119769646) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 108858027065392) (lf 3490077) (lf 3490077))) (node (node (lf 1946378259) (lf 1116994973108994106) (lf 93461709930532) (lf 1946378259)) (node (lf 128656485138570) (lf 8264916049926136627228) (lf 128656485138570) (lf 128656485138570)) (node (lf 13429788193594314407980) (lf 9298239979323086733370) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195211) (lf 945870277333106768) (lf 3195211) (lf 3195211))) (node (node (lf 417827) (lf 1134986279256260624) (lf 909818391173873702) (lf 417827)) (node (lf 14295916741) (lf 94569274638376) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 1004384089891045384) (lf 8121131109) (lf 8121131109)) (node (lf 3539321) (lf 747672308155727880) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p39155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d49d653cb8ab24f2a9d0c32727414e8e2f893a2a71b0c9c9c6535986364d62a16c05f26d54e1e1899386a72b0c9c9ca433586460cd29c5c4c127154fce024932ea653127c994533b80964cea129c20304a5095e101825684ab080c12a446d898211b2199c32306650cc6191833086fb0c9c1be437b864e0dea991c20526450f6619483d8843f080410f421b8402086a110c201044109661018258a643028c99042c5840a0b12164c20505910f8619483e087b70ca41ed42198402086221bc4c3086d0b1e10282c685970814165425b8406096a1a7c325069d0d36192834c86930c941a4434b864a0d2a1bfc32706fd0e06193838087bf0ca41ef4475898211d2238c4c108e111be260846e88e7130423944d3897e134a8f9c32523e54f9e19493e689fb13f49f95383840a4e0a3c2c04b0f0950ae2d385d2a8530464030821ca84f02bc089542582ea508e3e086ed8ff21bb2a10c219043e14c414b541f825e056aa0ec5a7052d506e14980f101da020aa0cc46303d11c1638281dca82f13b430c47238ff21c8aa0ac74d0f571f1c3d547498ff21d22a09c06103d147de2d385cea1fb43f48fb54118826055a19cc5190671503e2c2858909fd50360cc815ca8171ac414881e8a3e701a429b834ea20313bc00e821c87bb0ca41ee50fda1fa44041fb91f2a1fb0fbc1f590fca81303b49a35407830206a295ec3ef257950161fb83ef257d500e07481e8a8031aec24393f727ff07bc9fec7c903521c063af870088b7061c32a83b708b543be87791af21d20fa48d844cf896e133a19bc045066d4fee2d285a309fd4fe63e087f78ff21fda9fbc4b703de121c26552ff80ba010c04152c5a2c64b141f692fea40f1a9c34843dd8be20f728fbd105240e0fb48fb53f5a4ae448c1f6927a87bb04e41ee53f389de007410f53f18aaa024426f82470fa61cae3ae872aa7df04bc1ef53ed802a007404153eba7ca4fa2222c4c3097e11129f4c05d043d4f9e26084c307b14f9629a85310d614f8e194812f07b943be9f190ef07ca43c29f1c3f307da474a9f0c32907b91b3e02180888bbb037c14342dd8a56177416e84df04261b3c3e953df8d6617f433c53dd8122155405c93d5a7aa4f5a122c1fd012209129edc29527b316ac2d484fea7af07f404882488e4b09a439253d58f361b429e9cda91b6e11ec6d753d1a012409c116905ea79f1ad433c53cd80724f229e5c1fd013209229e4c50d06591c962868555063607f4048803904921c9419647698f761da29e3c64d0832055c187861aa78b145c3458618a7871a349e0c4110c354efe3b586e78eba1b9a9ded05720ba0fac81c53bb89d613b433553b989c6139433553278a6e4c9a9dbc14b03514ed62cf8317054a037c14253b39012202c3f153b181da045a9d7c59f0aea17129d6c4b70d7a0e8c26653ab8cb61ac29d4c32509860d3a9d3c099048d4e9664d85751b654e8e09c83e085c30c541705393864a4e4a9d0c0a106f94e7e261816d0052062c0f4539d87460e5c53a472f902e1cba9cdc7bf2733202c37c465b8cb6196427f539788fa326206dc0ed0231035e06b800f01b50876100821ca72b02841bf532784024c9a9c9c063069d4e462cf82a30b8d4e3e2cf820d050d4e360508380a71719841e884708f8b1f1c3e25389808e4cf401453878caa061c1785385898219a4358433580960cd29c1c5f102720b229c0c0ed02254dfe05384f109de13ac12d819300514df62d385d0a6f7044406953798fb21c429bbc7a5102e1ba29bac23526314dce33a8580a6e300b407f80bca6df1a3c2ca536d8466097c98c536b89ce13841a653698aa615f29b3c05b00b24d9617d81e8a6c71c643eb53618b024d7e3b287d98fe21f62392d35f0e491df63be935f90021d829aec5af07594d6e011800f0669082601c81fd04ca145410453598a2200f41fb832ca6af07bc0ee84cb0e06205c3de535581824d4e3be88010da14d460d280c2a69f058c3128179269b190c9a5c6f10f8e1ff29a4c41902ad4d1e2d38298a68b0c540b0862705c6190c99fc745102e1fca0aec65d08e1055e0ae801102ad160e2c1826d04d63f2a2c1cfbb04de3fea046c09f01a1022e046800d011515fe193933e89af160c26b857ea6874cf40a953418aa6160299fc56b01560dfa99ec12b025207a2390c16d03d11b3e36787208fab1c7c3b9c7bb0ee51db6400877c8d831b043b6478586461e123cdc8010e491b26364879a8d871b0c3ea476f8d861dba99dc323082e0cca99cc6cd0e514cde2c093358efa20043eb471b90061c6a3c2c51b083e0cda366c6cd0f094cce20b933186460cda38cc8010e314cbe1918334a65b1f0c370c7e90dc1166606581c482db05ac0b680288b2b16642718594a6571304075802907a611c4237856706fd4ca632e819108e14c9e034821ea64b1d4440b8806a64704b4164462180fe0204014461b8c42139430d5215a14642641389214a14709b4135825f214545fe840919b04d245fa990c2010516094a98fd1e5233a09bc848531d84e209b485a531b840200742778220a63307e41045317889e265a98ad315248e16ec95053158b6e16cc9225311a6224c4e1ce83931b114c466d7839f14f94c3e030930d80ca07a2985c04906713ee69858fb9005a00c48324fb9a6163f3c01b8fb8a61700bc01a803b1f75) (ReplayFast.packedGroup 6 0x60417894f1035154b61679028aa5736c42448bc8aa531adc37c55278bde11c2a92c0430109548e9f58084aa430e2ca8fc78f0f8554760c5814f0389546e15d9386aa330aec1785517890a07cca86550b82d2542aa8ac2d92a271cfc3755511825a0b12a87c2ad05563032a86d42f286f50dc33c550b89760c4c31482bb2a130b84a83c74f100954161f08420a8db1adca36550385320854173550186520c9c23754ef84824ed4a7782f2a9ff18a417054a5873e5292a7ec6e103420412a7dc01902a553e6302814b22c5512ea2581a6a75f1ad40f68575016e4ebaa7bd4a90f1953d60ca81e8a9e7194c3288d74a9e31bfc3ac54ef8ea61cc2409c1810ca6204c0d554ed82f6527408254398dda1bd29a8c57505560e8c35b93ad28721f0c34e9350a9d71c0433c46f989121be2a74c38d07161494a5cd4b906ed539e36c876a82ff04fc0bf54e58156095aa71c04327d600a2a70c04327d6020aa6fc1e1023153760228332a9b7019c2188533069d53260f7814329924fda3d7c7af0f7d53660708106a9af062c0c68620a9ab032c9cf54d380d605e2a68c18b031a00a2a67c16102f11fb62a5807b0fd95336a4e8108a997133ca64d42302f552ee2cf80df0f7a1f0c39786e10fce4ed4a5d8106a98f1604a62c6d90fb9530e30d85f2a98318c435854bf8b420e2a2f5c5eb0d6152f62d08284a97709a42e254b98d9a1c1aa5bc039018152d624486b709994e463e187e70dc21ef439782ad01be167c9c885dd045e0422a59c1810ca60bcaa58c56104a9427e135909ea95f090417954ad89a6070c9d854ab8f9e52a63d38426a94f01e408454a583ea01e4a51c4cf284605e2a1cc6bd28724eb2a4ac0b7292952860248332a93f0a4c14c85a904b1527637686dea9374e643df84c8a9331c5c3b55497a65a133aa4ac2ab01be090408393b529271cbc36d54918102033408d548f81ce0e32a46c66908e905fe0bf81a8a917175413d811aa913162c27f5487819a031c014548588ea11cc1e584b2a9070cf4314948182d2109aa2dc59d28b551fe844909f04be42b2a3ec4e5059151ee02380d28497092c14b54798df61bb40ba48138cf61c063808812a8ef09c484f547583561bf4083547382be07a2a38c25b04f951be02e821ca8db50e4266546b8a320cc2a34c4a509a5519e0c88472a8cb4de42c05449a8921712a22c6530ff2167c12087e10e5e1d44a228284a8c71fac2e34697833619a423945c9828606a22e1c5c90d2e170aa30c0ed052d517e9cd81aaa8bb03b4a0e545b81c20e2aa2cc6e10211515e3f385c6a8ab010405080d8a8a7197423954518b3a0cf41c6544f82f651360d4944ba7321baaa24d443099d511e19e8366a88b074c17954438f8a1faaa20c0ed04965072a1fc5a1050d1fb608487ed0b8d1bf637086fca87b1b243b353b3a76619eaa1dd42f287319eca1bc7ef0f7d50d69d69433a65a0422a18c22f233150863958708a7e31f343de53eb80b2016c0f453dd80161c1a9e4c1dd0fa14ebe08385c50fdb1b943f653a781c204229c7c6b7091250ba9b9c3eb22254db67e783ef1ff94d5e2ba80b721654d463f385c4a657169c14a48218eb61f2240fc75105e1207609c85f10595206e813850d203520661c780af0235205e074932a902b07f49f8480b896e4d5a404c20128410b760fd82dc900708049f5480184d24f72265c6bb09951fe635a93ae8fe300d49a847e98a164dca3e3c2a3271d116e25c845a8bbb0c5c2ee47bb86364f223c8c559274d1d7e284936c850b0c5c142424983fa0922123c1fd048d0de618f8378899b12dc26642e3862a0b8a109c1fb042508460fd8210850f0c5c1434375863e0dd216fc31505bd0bbe18982ee85130c5c144432d86360cb21e2c32107890d1e18e834687830c841e043c986420f221e1c3210785117625c845c871712f41c547038ebe1c0a3adc75f0eb51d3e3af874e8de71d7c37946e58ebe1b920eec7c703b91bfe3e386fe8ef71f1c3c846e38f8e1b8a3aec7c70ef51bc63e386f08e2f1d7438b46d98eba1b62005c7bb00151b5e3dd86d68f3b1eec3ce47e78fd21f9a3c7c7e90f1d1de63f487788e671fa439947a38ff21e8a3a0c7f90e811e9e3fc87a68eef1fe43bb47ef901620223d7c80b0f5d1e8640587a08ea7202c3a9473f90161cfa3e6c8170f991b2e40b86ca8f4b205c3d24789902e1e223a8c8170ea11d1640b87448fbf1f7c3f747b78fbe1eda32bc7f10cad06263f881888f6b1fc43da47818fe21e0239dc7f10e751b563f886d48e73200c39c470b90021c2a35fc8010d7d1e5e40087968d4b2074352480590421a923e9c8190d491f4640f86a48f9f206c35247cd902a1a9232bc8050cad137e3e784de8f971f3426f470b8f96137a384c7d309bd1c1e3e884de83bb1c240ee47038e16077237ac70703b91b2e38181dc83131bd40c4400b8d96002a363c6c700151b16362800a8d7f1afc00546f983de12dc26687bf10161be40c081a91012194c33c87bd102e1d4416882f085db0c4c17642f186260bc2179c31305e5109625d8424884f12ec213438d897a0e321b9c31f06e50dde18f837686e30c7c1b843c786420f1aa17c4b70995131e25b84c6899312dc264433986460ce2a06c4c128190cde191833682bb13040ae53e984024fa2985c32326154fbe19493eea75b)) (q (ReplayFast.packedGroup 6 0x1c2c292834d20dd41ae11a84e50a020b3c98c906b04ce14ec833406f89c201bc1a6835b229159d698c8265221a14ee17a82ca80df138c28084e128fa59d4037837f229d01be11a827126321c443ec87150dae1c343b681f90642024c2a9806f0a760efc1bb5675846a09c498c87110fb21c340fc83210bb20dfc29d835b2ce914ee2a9870b0a7615f2b3ac5d9046a09c498c87150dae1c343cb9141069e108c1e280092ce959de25484ab06120b2ab3ac0bd01fa445ab35c675091951f61ad834d21d5262e7e78fe309ca0b3c1648fd486871394271850109c200ac008800f001a048cb3585d928fa0b4c7fd8fbb06861e7c39582d11fd60b2c17482f52ce23f9a1a1c321078a0f1c211844d069e0e047f78ff10a4a024c2a9898b06864f72a3ed47d05a60b44270835b069a46821bac0930aa60dd2b39c2d1234d59c62aa826927ad59ae27280112cd64244164966f859a42eab35c4e5002259ac8f282cd05924a92b35c4e5002259ac7fe966d859a0b24817406f81261afc03780bcacd71394271850109c20034b35835b069a46fab35c1230056004400681f904e208d498c870d059a59ac029834d05924a3ab35c02b00220c8435f80930592003c1bf9292acd3139400896672cd259968f180112cc959a600884e505a60b4416491a4accf459c87982cf059244b2b32c2cd05924a8ab31c4e309c20d34b30c01706fd4cde0498553266e0dd2b2fc03700623f0ab2ec73b0e39596e00f80d8acb350f41965657844a4c62b2ac45f27dd594e3f98642aca3007c06a564f8c9a4f0ab26c04101b1592e09385df078d5926afe87d0ac8f145c30f56458c9a186ab21c7f70c89590638c8210ac7f005c06a55f7808257dab1ec011003e034ab1dc68f0b2d58e602f8084ac6f13cc163563584e24c623f4c5550fd158ce2278376ac634de42be53418182120c9a0562f818253149a0562d80ba5492b15c7290dae5772b14c2a50af9589e2f293e0ac4b105499856238cea4d02b10c1bd01b1587e20093e0ac3b13ac2cb561b8e921bd2b0cc4eb0b1d585e0b195812c2b4d2c0ba56138abe4e52b08c4f30c31583e006801902b1583616382c509da0064110560b812202f2b04c56b0156096ab03c7ab0fa158162aa870aac070034997560180224cc2affc4eb06fd57f625e80e703b94d7607a935cabf71e7438a55f98a6e01a411055f7810a57d600b80d28837012c20d8332abe7024c38a86d7018157c621495ef80be0d3aaf6c0990ab20ddaaf5c093018157a628d83308af716d42bd55e78de205d2af2c40f0671578e28195e18b6a15f2aefc5e7058d577604880c0abb7134425946d58daa1c42aecc09f04a5575e21493e2abab177c09383c4aba704bc0ac55d18a36105419b55cf808a4cbaae6d32d2b51572e02e8218aa77167ca9d55c98626194c3e65499a9324c62ae3d18306a646121ebc4ed069a0f5aae2c20304020a521ebc3d7086d17ae2f785ea8cf7194c33d55c389a20eaaae0c51b27e556fe1d384d2ab7b183430a93d8ab774fe432254bf81ce52faadcc6ad0b9d56de3128163084d56d623d86510d6e07bca1b94b4aa4307d40709521099d56ce0cd866908e1543635b950cab6307cc03c839f299556be07480eb005156b60c0865305e156ae35b847b099953660fa839929b156a60fa839f099d569e314816905c55696182949eab47058c3128424ab431d243aa559f8ea61f4aacec7170e11566e92e835524a5566623d8daaab2f133cac8874f0f9156562008436a713027c1019388ab270e741c88bd2a8bf07bc0c1847d28be50baac8c1610c4e0b8aac7d58f04e209bc8cc558fa16209b4846558da3c24a0c13590daa74b4e946d7558b95ca332c63d85472689562631295810ffa1f143d584cf039210925bec47b09122df2ac3c47b15795616328946cab0707cc0bc55818c4a18faabfc16102c631daabec1612add04ce09b813303d155ee1e58448aaf30114044557784de4772abacb2f09122ab2ab9c1631a5955c60078017011155be35d94a383e6528aab6c00d002e0362ab5c18f03d155a624c84d2aacf559c1ca83a11b99559e54e83931509533e03c94ceaacb1af42ba865108f619eaa7fc16929fd558e04f95618ac2095aaafc2570146027c08b555d9b62556e1ce8db4aab329fc6d883a31b69555e2f3861caaab0a9c05b9080aaa7060c24093b6a9df1954a77555181c207b41cc94b52a9f4cb4083554d82d218a40ee874d05c1525e0fa94970211533602080d081f707b40a08079299a05ea07bc181062607b407d81a701ee03f4a93c6f50dda05c207dc6fb0dee1bb436580fb02e14d5ea9381950589062e9ab818b1b69552e28b8618aa9309dc2ca554780f205e2a93d3832a4e0b1a0c5c3050315550e2b48258831719b46b1954308ee0c2c2ca8c9f055615d469a82bb248e0b14008801f031604b406a81c4aa8b081c8cd55438cda550c6d8830b0b2a327c155857524fe128c30d8d990c0a4a1aaa1d3510616327aaa0c3ad09a54d5e9ab8a7eaa7f06a40e88170aa6b05040f581a8a6af36d433695350606035c2ca93570556327aa9ec6510cf54d5e5e49357193d54ee15285c4aa73122c6cc5535aa6a2f22a9bc6f10e9954d60f68b2d1a6a358c0a081610576194c0c0817505e254ce3a986eaa8f351e40d75531828254be15d94f18ca6) (q (ReplayFast.packedGroup 6 0x1ba4249848f0ce607cca5186cb037a396c07c80baad833894288832d0ec21e5c2ec83c7024604742e683c102c61d9c3db96c10ce63a3c2e684c32d86123c0cf835502a63d7c006834aad8707cc0ba86ed0f820d7c26756c18fbe144425f84c32d46181ab5fc77d0f755af617a82c6ad77100cb3f56b980be4ea29aad35506ed3b761fb83eb1dba3a3ab5bc4bf0982070c25556b58aa6113c1b8560187fe130426183db27ce1394b0056b3882a5ac63268444ad5f130cb34561d89c25872b56c51927e55aae22783e51b255aa628c96a7881e0cc29dfc3ff066d1fa613487e8a6b3130c260837d06f6007c27983e09f5f130407fc0ab01fd12b634684ac9e27179c1654ef1acf23eba76ed67f1f2d2ac61688e8e8b9b17343368ab1097e130425484af033e0f8c209840f07fa10447478f431f2e3ecc01e935902464efa2e6c4bf16522ac476e8b2f094e2ab40f784c1164e060c1f18f130b9a3ebc23b868d1f66104c20784c91d1e3d0c3de87bf007a1eec3a8939905a21d840d58f27270e1e6c588967105ea3bc276ecedd098613045938b23076e3e5c9f383dd2cfe17947938e8f05a23ecab4fc4c106fa0dec00784e32661173635784bf071e1734072cb2116520e5c59540e381c6039435f4f13965e1a3c558cab11e262cbab4bc0392cb13c4e7d184bf09822ac459f8f1306165a7a789cfa3097e13045588b3f2d2e3afc789826b04be396c77881bd05ea3a3c1668f26ad2f3c4cb538faf2d2e3bc412f8ebead4f09b475f569784ba158412c809f2d2d5a7e25f84c115c611ec572569185a63afa558cebf2d223a3cb4f82cd1e4e2ac418495dead4b12fc26196a38c6e1122b4fd6912d3e3a3a558d6911d1e2ac4b4fc2d31f652ac6b488e8f1f460b3479396a11f2e0fa4b4f84bf09822ac2b50c4c30982391ab4fc6112d295a7626184c106920d2c275801707015a461879349061e3afc7d996911cb6011c0a9812d059e3c9ab48c30d061e3afc7d184bf2d3a5a7c23e969115c95a7e260969115c55a76b488aa4ad3711f45935499807e526419656998096105c0ac5695897e130c224569184d63c4aac3cb590bfa2d5a59fd587167e2d3c2448b52967f11f42418b5895632cfc5a0847d15614d8626093a106f615fc1be96791cb615442758ef1002e3ebc9d482691ebe0c742869361279952f607394bcad1f130c2608d9d08f63692b46c4c1097e070425553bfa77e053276ed68d0d5e5a3c2e996951e8613042618d9d097e367cb488edd0b1a369423d8fa3061612ba76ecf1309861abc0f38c972d32044471283551ebe47cc1a58edd0532005c67b956105023bc2b4ccf132d2f396c1358ebead275a4c2e75695ad225a4e0f385192b9e4fcc08956918d5e173ab47c4bf2d1e0eac7c4568f898629e4261968f07323612b47c4bf0986367ab46c4bf0986367cb47839d097e5a32b47c4c31b415a361d48f88ad171af41d193ad2d13510c2e3559f8caa567ca8d5687813e15842ca830704b15a161a58349001a1384997568385020842b40c2cd1c7d37ee6fd8e5aacff130c260967aacfb17949f3567b825e0f6a723c329274538de72391f31c6d59e626096778abe0deab37c4bf09821a3c2544dfb89860d841a98dfb1c8e59a602f834aaccf328464d847b1931599635b867eac6709ec06b561f896e12142fd84cb2b874fe431f5587956a561c55b55098266587a9b8c05704214db63139508a6bb024cb194fd58ea60bc27e7cfd5059e0b447e74fd59faa0b4c7f552e589ba0f1a865c2f505891cae2ac809104ca0ddc3c3872b0db21c5c12380bd05424c62837c2f504b101be0378330a0d7197423647dd8ac209dc2cb457d8ac2164a29dc70d26310cbe2af837e81ff15ac1c0406f80920114025802b0022003c00684e50a361464197806f0a760fbc07f966d26d903fe006800f002200ac29d83ef20de03fc86f83ef0a020fa484884e309c213942be85df059242ea2bed0d9046a15f498c870d06b6432c1a784230e221f643cb81230792113416690bb070259dc86684d120d643522bec25d04ce429412c82f52cdd03fe006800f002200ac29d83e907de41bc07f91e523be4c7c27185010afa0dfc8e3457d8aa64b9436c87dd20d615f48e885af25e313441d452e58126262c9b880f52b86474207fc00d001e0044015853b07de41bc271850109c203fc972837f25e14b961f792e504d64a1a972c09307de08d40fc81230056003419093190e1a1afc029834d25c903fe006800f002200ac29d83ef20de08d4280827126321c5436b80fea283154c4c5935d0af903fe1f783e909c613841bf80ff22824bac94080fd131503fe07f898b06c64ba207fc0fd01fe49ca8a0c35b2cd2262c1a692d0a0df1394b32498b812602f229dc4e52cce262c272850109c241bc29d84e309c20dfc1ad834d228159d60c88474acd303d4ae15071889618bc221453ba0e245a487a96690ab2443429d947cacd359a438681f90bb20c843858525069a4522b34c2352cea51f6167912ea0e351f42a98093046a09c498c870d0e2a1c443b686d70fb20ddc9b880bd018215f42c0844d08fe03d40cf85af0cda0eb42589150a0df13841a6835b20dd41ae2a983438b6615f2037c4e30a0213840158011001e003419096690686262c037907920ca41ec0fc85d920d61c341bf90710aa6) (ReplayFast.packedGroup 6 0x9ac28484c126b20df41bd80170aa213ac9d495e107c61c543b48717006e14240fc8f9b1ec60cb419085251e8e1c2420f85d91f6d15ee35785cf01f2104c70e87110fb21c5436b826b006e142425f84c106fa12ac254837b011e067c3368551017203d408083af0af63e32733c12d02a5387601b850904d608cc98c43bf87523daa092ce1d077e5a340924e1d824a104c1df4e198a124dd270ac509263112b67b191f31dbd10760e084bf098210742564e0b8ac20962703c36106a60d747a996af1c311f7e293852508133a748f98eac877f0efc2048e7706a603e2204c8c501f20d5c74143bf9cfe049407c8e7b08121f7c73b83bf1d2614646f9c4c32c060d2a1dfc4c323e6399cb578dff00a208bc0168edd1d0e07ec049831f0ec6140c2a983bf0e1a58d473243bf8d7e0efc38547df8fbe39ea204ce7b081239dc3efc0f90a430d84b578dfe8813130c8f98e6703f6024c18f80f90ec612fc2608edd1d0e103c254966f0d1a3a4c74c85030aa61764a5c4125881204947458e7f0a423a647458df30fbe3a647458e7707e213041da84211b251f7e26184c10fbd37ce26184c1089e1f7e74383292746181e3038e728ec7130c29385251cce47cc73d4607859e3992290c4c309825804743844f070639ec6ce833d1b0d0e0e2619684824b04940b3c4171bed04963b1840901f25aec290831b0a0e00e409281671ede3df41f285d9065a1d841c1870b03f23ac21c1c4c30a4e149476991f31e9d059e07c850707060d840b3438380720f949ae877d0659059e07c96bb02cd04963b184090a4203e4b5d812506c2059e70e96af06a63d5a092c7630812148407c812502ce0d8470a4167881204943b1852101f25abc1a98f4e824b1d8c2048521007203e428383e5065a1d843cb84dd0ab2113c7bb83c7023a049477b90cb1e59049626e84090ec614841f2803901f2141c19687610f2e113c1e383c102ce04743b6809306e63ddc2ac85530ece1edc3ef876b0db2154409283832d4a0d847058e071c52181c17a82770c73003c12c4383812612fc260806b0086181c31c8da7164e55bc0bb83830dd21e9421346078c0e19cc0a9819f018202ec247826b07320384a4b412589ba10243b1852107ca00e407c8507065a1d843cb844f078e04941e08167023a1db404983730ece1edc3ef876b0db212d47d180432d4a181c3398153033e02ec247839901c207d426787bd1be61b2a7d1c4090ec6148407c83611c053cc6af387428a4312fc2618f352d4614826fac4c30a4e1494337cecd23e63cc2290cf4b2d763cec07c8df5096a3e8c78c812d1d5207e4290855921963b9a291c2331df914861f3844f0bb2141418f935d0f061b343ef86c90e0e181c1e083c70a42148c292866f0ce6059ca554fa3859e3aa27cbc23b1db301740444ebf89863b848f98f6696fb5aec7c94763881237dc07c8fab1d7e105c79f850507c60cb43b186c30ed61b64b4a86371ee63cfc0498b7d097e0d747c283ab075203d42d780bd0a9e081c75d4ebf8072105c79f433980960ce25bec4c30a4e14943ebced923e63d6a204c4092d611cae25f84c109021caa3afd4430b891cae2438da6881302bc07c81e307c610647458e7f038a1f5c7498f970e56102473b850700720cb43b0876b0e2e3afc13b8e6b1cde1d7c732472b9d1602bc0f181c51d0e113c5be8e650a1200dc13b8e6b0e5639ba5bec4bf098233145be868b19913e5e20c8e6504d639ba7bbc44f2c953afe34587970eda0f8c18884011d0e113c9ae964b0ab239cc17a8e6a8faf024c1f180f90a06154c3eb8e87081239dc01c832d0ec21dac3b2876d0db21f641bb8f891d7d1f5e2a980f926ba1db43eb8f771f1309c47324f778aa6140caf08e6e9ebf179c7a1c12d05953afe04993409d1f145c34587dc81f303e472dc4bf098619342244e2589824e82363c7f70f9d173608883aa81f303e47a185cd17c23e8c6fb83ff1f2e23147c484c127423ddc22786c697c3103cb5b48c58d5e12fc1d5969307511b1e2608d87097e0e446d345cd81f23d0c2e696af1ebe396c25f84c303c61304221840f07fe105c7d18f971d1e07140d286c71eee113c5e7833d17c11b1e260837b09c6573a2e6c0f91e8617347bb969f081e3e8c72d81e3082e3a3c0e281a509862ef45e0969d067a3d7a2e6ce5b1c4a00b407c8f431d7e3ecc2e681e309820c7c04993611f4637dc1ff84171f2e3a3c0e285d9089e048c0d288c5078e01c436486c6a6c303e47a184bf09863c9e20784429dbb130c260840507b64f9c00c84ed27513afe1f18df7897e130c22140f99f6603e41f18edc81f303e401f8ebe81f33eccb4880f895634fe432144a79b66129c5e240f99bee3a3c7d98ab101f217f47788fa3089e4d847bb4ef1838250426fbcfb31562176407c8511065a1d9c3ef86071bee3a3c3368fa3097e130420984a89bef113c33a8ef11eed2ac67d984c309822ac207ccfb30986130407c8ab19f2e0ca49d18f272d762ac26e9c7a70de903e67d98511065a1d9c3ef87610f2e17641e083c702463a3c07c8fa31ba6181c31b84130889374e7d18e8f0b9a12fc2608df70826374a6fbc16303e61adc249d425285d03e62e68fb30a220cb43b385d90ec21e5c1e083c702463a3c092811d0012058c3db876b0db237dc25a96c100d6010c0a98177033e)))) (q (q (ReplayFast.packedGroup 6 0xc6c9e641fd83fa1e42972c2792ac54ae62609328a55b48c41409200a54f078408b51f98a4a149c8fc51cb86ae0d748d5515185420a7446e512990660a6c41b4d5b94ce357c1cc8d5aa0df30bc1cc8c36a06b02442aa8246a063117c1c04fb7813e09d402c805d26ce527c1294fb3808605627bbc49d1eed3e8e31382e09f2f027c04d82969f031334a8f838c9eef0f2c7b5c19108e13d8e03e95829ebf1ab435485f327f50f5e033834a82d700640b583d69eaf14bc1a64f5380c607a27a7cf4f14f60e546c44f4f873e0e4453a4f47873e0e7453e4ef781d607a2779c3f107ee457a774cf471dd23bdc1ad8ef29dd33d1c774903506ae40ea7a3cf4f1dee3d1c7794f4f9dd240c27a3cef706c64a9a779cef325713bde1af8ef69e6b0d4c1ae91b89e533ca41a9835125f53ca6971835d25ad3c6e29382109e333c6416682d325313c668ab82cf22513c0678082cf059a452a780d12705a64a3a77ecefd25460b4c8964efd859e0b348b34ef786c20d5496a4ef386c60d649564ee99dd241441a990429dd30d741a890449dcf0d841aa91fa910717ac16548819102220c27f4ee38f6a1e62770cabb028e2f7276fc3b70902456276ec2bb05b13b5e2e9823d0b4a0882769c26d04be4554ab1910a9da345448e582d325ed3b3615280df0746553c9d64ec981c20e6c2ce838c9d7f027c12c4e9d8d521a42735c4c129e9390e1d381169c7b1674b454e37830638da71cc1ef035138de0f781aa9c4b1aecac04e0f85a60b447524e058986130423e8d9c989f130c5e0466f88f62cba291c27901a9111626184c10bca0f82204c5e70591059e22296b3189e059c7a385171d521a2c1668f190c9a179c30c4167989e5acc754850903f2030479d852308120c740b38445024600ec70293190e1a38dc7738e0f1c86389479a80990cdd383e62796b302ce102418e85231d5214242228e371dce00ec0608f3b1c0a4c64386812303f20244337c6bf00a619bc7074e378076030479d8e0526321c340fc8faf1e6a154c38585d70bbe5af478c4e0584da3bf2291cc4f2d66148c7544df78f4a1fca6fac3a91f01313e1a984088ec7113c972935c8cdf079c16982cd0cde3b84796805d0476087c2768ec88cdf5744766823b08831934173441d8ee61c52204c41d0986102220ecdf708823afc20e8e0506c219bc20b82d3068911062228441059a1d8a220c41d1c0a179c32684c3088247cc6fa84e106c2187420a866e888310742208e048cdf130c33745798a364c2a290c34b001a4cc2220c4bf09860d8422084151d991076b578ead083a3d4c74e8e3d09c215e407a81111c6e3c0405c826b006a387438a86d70a421a2c3ee960b1dd115e6b57841d1ea612fc1d5441dad5e3c042dd838f0d5e174c7688e9d1c7a13ac2608ead04663b4c05c83451c6e15e420e8e6b1c723d6c7a7844f0476313a769d6af1da23ab402e8e3d09da079c166876304763b2616382f510113a76b578ead1d7e0b4c71e84ed068a0b3c99187629d07010404f937a9cdf31441c88c4082cf147c293852502ce381471ed6b91cdd37d635781e71da20b24163801905ea0a5c1104763898638f20b3c16706c237d20b3c1670a3e384429285271d063afc20a864d0a3618742f38f1b059a1d8a741c2d30ec5059e0b383449ce701147cb4e6f9c523b4271ecf1b23e63b2271cc4c31dae47cc7ab4e1189860d22702c4c31c2247cc7024e37898638da714c23b27d12f861a2812d17c237ee02381bd02a52f861a280b91bf65a6472148c589e613942cb47df813e41ba3b1c4c30fbd1c9604f8256888b0d143268419088915e6206967e868b02e407c8e310af23a4c1a296ad1ced15e605c8e31098238a471c8e990e4a38f407c8e650a1207e43b180b91c620c7c26f87d9068a39dc5f088c51d163a0c33a85b30af138e605c8e3101f20d1471c851b1ced39ae260938c9c7b154c2aa8e7f1f5e39aa71cc3451cee0124b124e29a74239fa6ecc26d1cdd1c9626184c10bb2176c7438e471ce5148635784bf0b9e0ea2256c5b51c79107e71c8faf1c950ef60fe85032c090d0e164830086435a8478541259ef6113c7cd40c1880259f205cc1252cf2030405c8e6481830d0c05c812501f23ebc750841f1d7603041908ea88183155413480910a060c6c01c83bd1d8e5aec75b83e5279a1c943b0876b0eca0ba43cb86d90fb23d7c06085811d4a120cb25441f882637da1dec31b07e21fa49af93cc877718046ec434381723b0a190c4172d3d02e609280f9083e3a741a18e93064202e49ac8f9a8643130c2938525095902e605c8faf0e1214240fc84c1064215441bd40b981223ebc38480370a121304368870d2632386411182291c523b7c02192ff01ea02e40cf837d003e054a190c3210f361c2c9eb85df0bb20ba47948f5f1f6d0d1629083531cf50d0e74e8555012204947d7841f0e120d0c01b80f90a1207e4057827d09824d641be837b1e16005c27593a91e02149419084c3098232646498c97077a0d141dd93dc9d3b04947d783431dc51c2613882651de5107eb3c812486870494b3c80f91c3a1c443ec826b0a1204947d786af097e173c20f8e6b1d2615541a1857b87523a0a20fc0f90af6107cb3f8e1d0e221f6438a876904d600dc28484c12d3e0dec2a895e11f4e3e6c7a383e50659107e70e87110fb2) (q (ReplayFast.packedGroup 6 0x293260cc29d054e3062b9dd73b14f92be64fd829d15f15cee14e8cfcae73019c218834eae6f0bdc1655735adde2eaab99c16d08915cc63a086faaddf07ccb77572b94c207cc98896ef8c4e058435d972aa7275bbc9c9572f87620d34774572d829644c2b95c4cf0f825c9637687490fee5c92b7ac6532a154e4e357834f2726005cb7a57259f4605d4168863eae475c94b91572985763e8ab77c6af08623d5c00b80f12ddd5c9e89d8ef322cd5c962dd85b722c95c8e8aa85b522a55c86076971f87520462b8ec1470c025c6e8b385b522d15c660a3860105b520561d68ee88a7f15d42fe930885af205416b806b0a7e5c5e1728ae7283731f466881610b364f0c0bc81772b0607ac0a38ccb170232dc187830519a6323421c86b30ca6542c65f53c38c4e1ba437887450ffa0b8415d8c8d060e334c7dbc6b30bfa18fa29fc81505ae14fc6688c0b0d521abc0458c7d100615347db9179041a31a27dbd1e101ea03b4b7d96df008a01049e1908c81071abc02080831f6e506a9e4c62702c24f2229fc08b0a7e5c5627195c789c216b229fc6a90d5e200c07696df008a5bca16bc8150a7e088c172823d15ce0b5c668492d8d760ef60f984ce85af31f410595910e8a1fcc3a3873f0e9a1bc427284e309c24d8451f82b7018659e439b810d2dc65b14b6e85ad09c25b8c313892d051a5c542fa851b05ae190415f853d077a571ab8ac6a90a3a0124b7083a906025a7464682bb235114fe29f8ae719a25c44605453f9816138463e8ae70a7e31a410d820d22f208dc7f2453f98fa302c49684e504fe5c5407a80ed05665b1439b807d1ff63fe47f5822d0a7e0afc7f283bd29563f9ab8acc0b147e01dc7fc822d1fca4c9c6558a3f00f20e547f78ff3067a0ec4b89c43d197d5c4603e854d1ff15c3e8f091bd06a646d2b86ca3d055a3022b85d17d21c245be168916eae13300c1568a368e4f1ce439357078ef61ff2b82c1b701a15bc6b7882a3055a28b2b0fc0472c3d5c0e56a82a3157d5c060b094a2adfb57243f956f580ce5bbea4f936505255bae00696e0902b138c270881504465bac11d942d2dfa16d48dd917900ae14b4b7a96eeadff09fc2d656fdadb62054b75942d0476088c8f091bd22f6149402b84e309c20eb4b7ac0f50b5a09fcb73d6e704215bae270823d2dc65bac2da8ff923760d548d9851b23c65bbc06180490666103c8ed8e9d0cea3282b75c4e1047a5b8cb6e4815adb6138c27096eb2dea16d404580f5021e0444846881527860114b7d85ad2dbf022435780172dbe4faab7dc6a90d5e200a9e1c51d23664f0c9e391db21e60fcc3f894e706352056088908d021e50b48dd831d09ca138c28086a90d5e200cb629179234a14b4b79851b2af2478c00b93eb0bb65b7c12b918905022052b6fd6df2a415bd68f0854b17fd5baeb6d96eb0b6a5bbc061810d2dea0b9ab7cc28117f15bde08684e309c21abc1aa91bb2dc60d242d6952108624d9475f56f589ca5b148d296f30a3601248f1968d05a243cab79c64d0a395bc650d82a517f15bbe1d696daaddb01e403e8a1aadd7138c27091e11ff608dcb6e854706c25b8c1a4834d181a46d42d684290876005c078851b2b4a475c601815723ca0fbc87a56dbadd616dcb6d56eba3c216ec8e756e989a21a42b73c71d0e760abab72c40f29415b8e034834cadc302740db80d8adbf0beca4f56dda3c25b347fd56db8b6a4732b6cc9e9054a2b52b6bcc5b054a28baa7cc00f29f1511e07e8a328eeb0cf4a2384270f4a1dd2b67d6cf180159e627184e12cf15b561b486430ef21feab69c2fb014e527ab68c2fb04b15b3e19e8c04ad9b0d6c8de56cb8d762ac2b64d0dd01fa4182b4ec6a92d395b1e4f482ad157d5b1635782c9058e0bdc09881e8ad8707040ab56c1813e0a4ab5ec1412d77509426756b98c525ade19e8426ad67133c0a39424ad630c1c16556a3aa1e2902b4fc17503a2069ab4ec6010bfa32dcb258cd2ad2b16d464e56938f3607f2b48c1bd02ad5a3635781bd268559fe0f28112acf3036c2d6566f86b60d84957565f99a60c3c5c0564b89421a4232bca41054a31aa26fc65709bd57f65208ae918fe32b4b258161097a0c3c1838b832bfa323a829d0d301fa414ab25ccd503162902b1ac4e32a423afc04f830501b1589665d85fd1971587e0de8153003e0342b02c14128f307aca3c56038386035ab00c13307c157f60a080f695632ac426755e7828e2de2af0c2ad1405030e27184e1022603b42d640bf8c4e190a001c0c3000602faaebc6272a0d56369fc84ceab0b482c1159060aac7303c1568a42aa9f1ae4313954d8b7e190c3fb87e4aa4303b414955178f861f9c2df55099816151c6065503813e0352a7cc017010953d60f08112a99f044402080d4a997181460154bb80be0d32a55c4e309c252aaa5cc7cd296b1fcc31f54ab851a0874a4bc01704ad205e0f08816a8a30304a845443897655329f3c1f329954f360789502a7530aaca5d481584d220529d1c6b32c3d4e3623d9584a6f70e64a905375ab1e56329b3c6b72a2d4d860f894cea2a3122ca7c5129a2a244a2766c1f51d9938de23e8e36a6bf00dcb1a535d80720cb29a0c3172bf94ca61c99450899712dc26547f9853e1fe23e3c3170f8d40d613490349c3300c470c52ff807e597a97bc4032bad1e460f794b48637) (ReplayFast.packedGroup 6 0x71c0d746fb8bfa1ad437d86ff0fee20449ef867f0d36462a51dc03b2631287e21e8c048107049c0419083044a287c13690a304d652ac84b4a1f9476420c11882250466287c5c08a3f19564f3c6658ae702825454668953f2ac61a540bd934b0c81558eae3953f8bea5a72a8ac14103da31f40b081710dd21d14ad39712a79f038425e839915ce05049e78c7ca9c31aec9f353cf83da0c540b081710dd21bbc37687450d961b843e082e3020a1a540d084cc943f31a4118822504660c141878cd315ce32343298cab147e07c49e78ccb143e0e6435b85f526ce32dc309953f19a14f3e9e78cd10bfa1acc9a78cbf087232dc0a395c6a79f10fc63e8cb702c20aec30281472a2a05c250fca3f1956332c1cc8c8d09ca13843578a1f18fa0b1ca704a3ba106578415682a9044a280411896c7145e07ac0a0816102e21ba437587450fde0b7cad382e3059e0aec51c869b14620c1cab193cf08ee120c2458a3b146e0f2cad955e1a1060aa41568231044a08cc272830514621aa43578a2f058e0aec8f688032059571e32287fd0de205ee0bd81c902ed56ee2fe953fab76133aa70c1b329c20aec6159000a107420c28d8bff04da09ac9ba90c306c2160ca16950f86a6432283bd0770b6a41e2a05c1ed09121e4484787c10f7e03f437693992a7d47760e881a8a1072ffc13690a304d6420c17a90df059e42e28ebc43f02ad420e27284e304da428c135825921be007c16782cb2171287e27282c707623c62041c12718d2587c50f8233044a08c4841820723ba2e0404191d715cd477627284e1060a06dc6159103059a0b1c8f6508384620894119961f0552420c50080832d8e475e0a08fdea10713840db8c2b0106401a615c6a90d5e1ab4ba5940a943f587c8418a1f181609b412f8c2b01ad471615d921c985717d4271830f060a316475f8c2b221a194cba782cd05de315c3a886b3180f201c33b4a1fa10617d4b0f84e3180e09b412f82ab01ae0c3c1828a2b1d7e287c35a910d0ca60b3433b932505dd301e84180d7180212f450d86a90b360c3c182956317fa1ad418986530c9a543c30d8bfb0c4e542c4028c050eb63ddca8d8c06a107587c2719083181609b412f91bda37a0b4c166923d0fbe4a928ded169221a0b3c75f82f5225d420e84180d6a11f12243c8939b035d420e2718305037a3afc841826d04be4434169923ca10706f41829083211d462e2da863ca11f139416383ad1e31420e50d839b1801280650082a92bc1280650082ab16c131a650e96f1181628fc1508c68a0ff306427184e10b5a31061a680f1052530660348f568f97112c22483fd086d1e760c986208ee7151c29f471b9a360a7454e46cd94520aac62b45df940a05044f5431da3c23fec1b091b485af41fc8c5412798820b5c27284e309c2571c111823b2e8603d403f80812c6a4dd460c82e52eda50b408791bd2d8a015c09396ff06390db683282d121050c7678d965d0569049e16b8c1900ae4dd429381fb09c6138414f97470b6a3c6c8d3871f0e361dcc3ce86cd0b5a423c357818903d20c74273850123ba108c0b6842d068e02ac8eb91c5024e177c1e4836d0f9547763578449088e05bc26883e3023a04cc2bf91dd23ae1d8c8e2576d89c613849d885acaed7015c78d5635ab8e3104ba180810476138c27096350b595da6b27851d2ecf103c19951bf85a2438a8d0d1bf21d60b448d05743875a5d0abb2cd1d053a2a7abb1c09715395d86357818927d55c1604e9704ae873104ba182d6aebf028406a574389c65d0ca91937506ae0d748de805f010a0114ba2d6fb2369548ea7c80412e0a1abc0209522ab8f310416b95c72ebe5d120c6c18d032e0c42bafc4e309c216b4088942d2eb20114b87d1bd26ea0d4cb8796fb84de42128ded08704de46f260cd17b04de41f2041d6fb0105287660c82ab053e0aa450e55c789c63104ba295c72ebb4ec4badc0412eb303b4b7d96deae8b022c6205743ae325d0cb88809f060a5332b88d1cf04de4222620c2d71882138c27097110b595cfe1ad9086ae23138411e96e3051a5d22b6ec19b0601310616b8c412dba030c27197592e7e3afc04f83052eaa14743268db52e222caab9fd73f046e5d148f05759adba30e2babc06904393f967f2822d1ff15d2e032821eadbb138c27085ad18820b5c061974b09c61384a9093931d7e0c1cb6e575580920362b6ec2a92dba5d4e2ba8c3caea310fc1734c4198820b5aba7c613159e051c623574da1e616d487a534d8c4e4d349b0574b89c252acb719749ae7e5b74131918906b64612620c3ad18815d1e9ba85b52317462c130908eae8b098c8c45743a39e5c641378ebf21115d0639f8746ad8303bcb60573f9ff65b4e1318fe69883138c2708c412da616b283fc26f04c641fa8dccfcf1ff93106b6d8c19237229f41538395188146e62708ff3239a5c641ad94ab272646e2b8cd1cf04c6461ab69c23d042a0a347ab96dd04c646248c383631fcd592e354964a9e635c640a38f30ab87058c0b08d488d8b17f4ae184ce831707cc0c543bb8bfa0eea0c5c627274506260f096d3052505163d296b6823f41248308353207d025e0c58df080db17f435980e1097a07c431f87fd0fe61bc43bd81dd2b921f340ba81790716047c04b86510282051403681890d895cf60cd81910621306660c8a270536))) (q (ReplayFast.packedGroup 6 0x327c84b8c70828b560ca5186e90d2a0512a7bd4f707195d6e79a91ccae9f058cb6a934ba6ee05e23d6c1f326951ea60b0833d0c52109c3d487ad0f1e1bcc99481cb02f15d1e9d894692d820362ba1c5bf239a4bec3f282d30dda05da913cf3504be489c1a99222ae673ca495d4f359e6a46b2b6ac1632da940ee8d9823120753fceb99823704663fcab9bc1611f455cce8e6823120a1517e55c945f16a1565e35d9596ae2f0584b7b56ff97a60cf45f256f78282512ab78c33d1e015b7e3008bdaaa9b35545d5954d1a815b5619e8625084d5a3612f826b0a75565e0f99596accf1af4267564382c205d2b11c6bd098d55ee77e90f2a3434c8c7e7835b06aa44ea780cf012341512e0f5944b02e95536300814b2647443c12f90f6a3571ae4aa650c983ae0e3284bc547264540261b0835b235540067f991ad06c247322decff92dee46ca108c5472695049e0c481e8810713a409385bd04d6097c136821101ea020c11184e120125c5413f82b50e6e1c64800823b297655ec84b9371219155ee11d808101da558eb6095a501b14be601f832ca01313a404182e50b7a13a4093826b04be09b4108808309ca1abcb8a80ed200208ec0c481e920124be428d96dea59f4cf40b750098476020427484e702225b049679732a003138411e820b051a5b8c8009008aa2f011cb465439859a0b7a9a5c6bd2a2e133a82fd43902e916f6274808320be01ac2de9716a5db04d40f45093a69605e22dec4e901060b942de50778d7a0e74a5145bda0be13a4041823b0422020407a8223024e138c28084e10b7a4b3c088942d0b5a09fc15787370e721c643879319007e00ec01b9093267641da967d76909a516f6274821120be020c03580f50446049c27285012e2a09fc07682af2d8a1ce42de870f15ca2ba456b93190d7a0e742a38627007e5b522ded2b30b7616f41ce9315199a0b3416795c6a5674acc63f8ccd259b058435e94a2a5671ae42a392b318f6189c0b086430ffa1fcc378874502ee0b3417052b383e6133c9f387c105a6590a82fd05f256613a4b8b8082a567417c274821101ea020c11181270a0200c498c87110e760ada82fc4e904225c54076905f022548deabd844aa127424c9b890bca45b100c21b514d8a5a0d1a831c28103f9417e093808309c61384b7f823d0446317c271939509c25b8c280828d20be16d4831803126321c34388879b0fb24534914922d06aa489428d8049066648ec2079623246d45360fe92cd06aa4acc28d933b25de0b4c8a65063a026412c0fe879b0e1a4c6401f803b20764cec7ef505f89c64e5428092cf208e417c1a9903d0a364cec83182d31fc14b3e01893190e1a1e6c96781fd20014b3e976835b259d506eab19318a5ab1aec8aac179269618fa108c1270106455427184e10b5a084413690a304d60a3427184e10b5a08f4a5d950f008a5d8404250dba5fe3ef682993188a773ef484e835b21410846093808322aa084429d8a3ea0a71c4439d82b08a77506c0414211842209ac851826d09ca138c27086af0b5a0a34147823d03125b149f590b92de20212108c2230a02414c86d821126be1c343cd8719075a16d42db84e309c216b4a5d827f25aa40d4918828d26e24802108c5b5285a431c11184e30a02138435785ad04fe08ec84a818900ae14b49f58211010a1c64015853aa1b7414c11185012cce436c01b93190e1a1c64a1692e10446138c27085ad04fe08ec9b89208accf151c17295fca0a7088c271850109c208f482985b70b6a599c38687110f361cecb9b85ad04fe0a34157903501fa404a829cfd120a54c8e35c9344a0a70b941d69052a5f3437c16782d321724c8c83b5053a0a64be42a38a40ae6f0eb48685641ac821c32b89c01901095b7ea16950fa1b6543c8615667a6324d7c0188fc8a95305a419e94a8a9575b141804fcba1b63f2c1ad90c8a2ab020c09384e309c24554136825f0b5a0eb4a9184e329564c44269961f2c9e46f28aad155147e506e573929780f20b94a0d5009a02a0a348045155a2aa09b42db85b501ae0c3c0db960309c61aa41d6939509a611ccb3392f4a43b189c0b0806ca2ab1394271915504be035c18281bd1d7e4434163921ca2ab0eb406b830509ca0b1c0de8fd122aa0b3494b5693a0be4b1c1aa92e0aac75a4c38654aba4660a3411e549782d21dd2996c1f5099e4cb408253718a5a4dc27e8c3a1072628d2041c12701063f44ab1826b04da428cbb680c3021e52ac27284e32d8a42e4b7880892dbe525ab78c043059a41e2b4ecf632946597637486952c6b1d141715563aac6089411984e3018613842d69759001e5db4021810f0d521abc4019521293e0bd488182cd23d9558e06184e30a021384ab185acabc304d4b9b556381ea09fcbac82af005654fe39c870f2631545601b86d52c15000e01b80030dab1b5498c4fd18106049c7e8825f04da138c27095150b5a30ac02384e3088246f290ec2cd243906be06281b7035d4006915835b24713f46041812709c613845ff8225046216b4a8a84e309c23f441838ebf18565484006821e9fa3545427083112eb630ac0068047043e54847e882f5059a4002615c0d92dc2027c6159520aa2b138c27080c5036e06bc2d654c9875259e29e7cfcf1fc60b34817518b872e2b74a648ca2a1075cf423941af81da30acad241ad835a) (q (ReplayFast.packedGroup 6 0x5e5c51085a7053a3042bccc5cb1fe55e5e0418bff1466169c1508c5ea9c30e44a705793846243caa4dd49b1c715e36116917caf17307414e8a2aa46b48d41409202947b28f41508c66ae0727a41508ad496df280c1508b6ead8f4bec11991d0a357290c1508c6c811b0c1c2ca4083811a020c5954ac1ae060aa414f8ac098575e2cb634083811a30ac17280831659434677e8f0106b646e2041d0d101065e4c27184e10b5a03b42ca868f09a60e3c18784e52d8a023428b856d0b3628042a391ab1dfa18940ab8439160d4346615979321a25e32bc9d7930556020c61582e5011a15b42cd89fd13e65e544f65793810630ac172808d0ada166c5748ad72f2a2b72615c08d0106138c270979305520aac61589e6af2b0e4c5005793811a020c27184e118565b1abc8c68f09a55e3e1ce8a00af1b1654041578b85520aac4f357898282051c5ed5787a1ee09ac83d5785a2ae040483d50eda0e609ac87655e78282579abb6c627062a166c182830f1aee37b4bb1c2bb0ca61acca83d5071f455cbe1879762ae531aec0f996ef099e349c6ab97290f7d5cae35d96ef2dfe2eaa603c59b060a0c3c5368a9b0ca657242fe8c06ae531fbc2fe86530ced5bfe0f984cf0f7e4e640a096bb27ce0744acfc0fd034d55ee18a959ea7ff4ffc2664c2182c2058c610518da31a0984848556794460aac60046cdad460aa436647ad846e08c43d64bd997b25bbc5d1554f98ea5bbc65a53cf9e3216ec77ecefd0f5b55ec3d691e29e333c648e890ed05a2468a8dcd3cf237153260b196f6a52f468414e8ce320fe33b28d0ca6114de41fe0b09728a0db17f435986eb0de21fbc3fe80c38cee1a6c31f408d811a030c83680829f8f315c1538a9c8b7b30649c9408d81065dc404685bd01860b947e391a120fe1c6c5cb86bb028256c4b9551a1811a020c2de80c305ca14641d89311299201ac11e82151eae3ba283fca97053a34525cbca15053a2e5a7e3d297147d023606185bd010614642708c6901160ec49888ff31816289cb978ee9200201e4006801701e241fc60c826b2b4a02347e340c38b7a020c28b956705ca553c27184e10b5a03b42ca830f27860c1c07a822304fe0ad439b871909ca5b1428c976d047a030c14696e32a2e3c048d08141028e5bfc21c8bdaaedb139427184e10b5a03b4b62827f04461abc03f8081047652ec0c4949f03d24d0c00f8f0102de4dc421c842d21fa365a9e1ccd118fa2e040b093c303d64692aa7d0d10b2953266d78db50d7655f49f381411755434618384e309c216b4a6483a901da08ecbb68ebf052542fe13090848b7b020cbc285bd20db41b42ca4a018a8e553a2ded7850b7a31a404580830a3213841d893111dd240047f9833b20fe30641a6828f001a005cad28a01011a07ac85f826b1812300450d86bd099e547c76450bf9f8e43441b090beaf0b16f4ab3c08309c61384615c5ad09c613840768595061e0c1c96680c318563afc00688092a414b3607686a90d5e5d64401800f293d46960a081748f5b0b4416991a48eef17f466745bd8106146428b84e509c21abc2de806b0f5a1ddc172865729764b3411d818920da57f49f582ab010a298c5428aa10022010c3d482c91e022a3c21c8a8b0c0a051cabd8353227d4b36ab3976105562a649668a628caf195cbbcc29f0556293a836c68f2a811dde27080830ada14642de87ad20da08ec035851709ca1abc2cd85472ef24e4c0c493eb010a004402182c90eee3c0477e978386a246ca3bbc5470d7216fc8d587e50c4e189437687770fee05ec1b4864507ee5e041558a5b08722962bc0cc752eff10e463b57798a8e020c2b6859b2dae189c8d5838f2e8f4dbc26956d7adae548e14f82ab148941b631b952300d6151ca5d83b126225d6c868826b256508461ce82109a2f345c15582a518cd345e525829f14791eb62de806b0106146428b856d09ca138c27086af0b3601fc04082e504761eb42d694bb01da54840c496c503d216540af830f060e5d1c9a18ebf04b20e3c00f816f087210b468b8f012ee655ec64f835321d209ac8364d178a8e345aab1c6012589345e35c91ab0b7e189c3f286ed0fee05dc0bc8645280a07ac5d147ad85ca1eb42de823b00d65de414f977b02c241dcab18d16aefb5b041d493b0aac708ec0409562aef71abc6728d5101da0624a399076aef33334b3c8c7eaac70ea407695632ed95dde0b086b92afa560c2dd97438de220563fe80be8f5b205435c85bd047601ac04185170ada166c2a387ad2e86058431380bf23561ff41c986f102f207ac5e89771861e1652ba1c59b0a8e1eb414f86b900d61abc67080ed031234e40f4839302be0ea4ba14815810615b42cd854719361eb61ce87ac8b7b020c28c823d05ca16f4bb895fd053e0aac40a8a4eaeeb1284aa057718b7a020c11e820b0a32145c27290970a8e5dc414f82ab148a205610a8f5710295dc611e96d7145e0a4410a80791eae5b1408f902d9ff20b3c81657619482333463f80792cf3058483b45bd810608f410582e50a32145c27284e12e2a030cb3c828d05225b8c2ca96c52a2e0ea418797612ee210e42de8f01234205045ea833d17cd5dc60418595061e146428b97711e024684bb9c1411dc15dc604196790a32145c2de5769828e5da2bb7c1432ed3180499145bd8a8e3bf42de80c2aec3) (ReplayFast.packedGroup 6 0x1aa42cd8cfb1b6234c46c483170d6617f431384bd0c7e112422587fd0fe61dec3e694bf0ca20dac6d3973d079611d290dc0830b4e16641c7953f05ca112422594b503e61adc26787bd0f12020c2d384e509c61aa42cd80c304de098c847979d1b1a34d45e480e702c20c141c693d104aa0b1c6b1835b0576486abcec1f30d6e133c3e087f70bfa5bbc31f8b9f0d363ddca86847b1a5d030e35b84cf0f7e1fbc3de87890f821fdc336938d018636346d594bf2e7a0f2c1b58474818717f406154b5a96a33faa9fd53f01061664addc5a7158e0a6c578553f8b320b9c041838f0b4e54fc14d807d19f64f440b08cd8aa7f020c2d38c112a7e30daa7bc33d0c5253daa9fc38f07f5532e1fe847487f71adc0f984cf0f7a1e243e087a70b3630bc60f80e7071a520c1fd8c33087630c2a05c74905c11666add940b0106188c2cc95bf2c9e13841d380f52f3a10fc21e85d506921464a6597c10c0a3252a65c0830baa5e64a65953eaf3b56ec64f4599ab761664bdd979caf3317542d384e1240251bcbcc459989c2020c2d386230b3250a4bdd920117fd1666add838f0b325e761728ae92f3a3332bdfc2570146044abb1cee723e95bc69e8816118e116662cc8adaad8b05849e855858466089480345998c461384357859929760d34b9c800d00c607a4b7081128b33020c1c786230b961394bb1851b26760b9c5ff807d0b32043ca6e96c5087655fc9e88ca92de232f29e8c6b72945166604185a717fe138410d851b0b3201f4ac282331ff9166604185a709c2086c99d851b0b960e3c27284e30b36166421d840f27a25efc03e8ff79fee08cc82d57bf97f2300460496cf01ce1adc0f98f80a7a319d45ff807d27a1166633686a90b360ccc00780110092095c16494f502260c0406e83110b3211dcbe297bf18015f1603e91b8af7f302460186b703e60fec7c05763ade60b9a794c5171e525d8abdbd6e3297608f2b63c3ff086d56ee04195bb0c6e19b431180f509c25b1cadf83a72782175428c97c501065edc2ea56c7ab76020c27096c70baa145c28c97bf2f8b5ecca5d97c38bfa5f0679492c906ae4ac2bdfc0832d8e175431180f52f6f17f4a9f56c7ab7618dc225844915b6020c1c785a709c21ab4b6383ff2f6e5ef635696e30442019421b56c7871e020c2e585a709c21ab4b63851d08025ede11e806b297610dc0af956f19355b1e27086ad2dc6088428e80652b2956eeadd80832d8e1752addc62301060e9cadd56c78106172c28b856d0d66188c2d384e12b76134ca1484770bfa19fc40687f70c8a5b1c5ff578d83d65d3a900d7b724015b1e119978cab775b1c04195bb0ba95eee64d839119255ee61c88c00ab770e3c3598bff19362b6c0f9854d2b755b1e04185cb0a2e5b1a900d1cd044a4802a14d46f28515b1e3598bff1926326c56d854d072201f48e693e705a65b1aa9fc5cb0a2e16bc28096c72ec6474415b803f2a7d5ede119822d22ed08ae11b822b046245e2bdac25f20295ece77496e304795d8e28b85190b964aea9d1c6152c951e8e0f993a30bf61a6c9b343fb83e61adc26787c10f46051c242860527ce0d541fd449f893e519a918c0792e9d428e12082bb243d188e91882e50c4629fc31189f10c46166c8518305061e245653a8a551502299c25e8914a147020c31197630b4e138c06b97b30b120c1c12a82d7a1460b5abd9ca812f631acc2fe8a5502c2189c50597af83d60504bd6d6150c7d5eae17a8254af3f5bbc52a57638c4628caa76c6272b91471625e81610c4e5d8a311c623053a020c91885a7238a0e3c08185d50ada16241728cff15e20e3c2d394ed0b365e7c182956919e634046748cd919f212f435997a98c4e55eabcfcb8b1a020504836817aa9db33ec1cc8cf2a38b188c14e80830b4e2bc4a76862300f207c414e80830b4e139427197a5060a095467d82c72f3e172c8e297a70dde1b8408280e119e55e9e03c81f102f605e49b0814702c6337c21c8cdca38b0a74137826119d2471466c57a580f207c4bcd97a3171a03845c38105293a4d82bd1d36d0282074c0eb944aaf3702dc5c5559d99c20aec67554ed8c460a7404192310b4e0b9467f829d29d9423e0a0908ea9db169ca5ad6ef19b14db60f880b7028253b283fc4870359324635d84ce8c47188c1ca8c92922b189c35985fd120b5724a5a462395b6241491897a30c46502a488c7452f35188e18b859b0c460c14187936d114e1ba44518745192241fc64048a780f207c49b0817b02f2051c0b19780914717f435986f10ffa18fc3138c708c470c5c280859b0c46228c5bb88a716e20584313936100da1ba45c28745060e3e8c15d8b728c4701e40f880df028205ec37486ef0f121b840828c93122a244425e94bf071a31c419f81610c4603dc65083071905188e0a0817b0de21ff4375873f0d6617f4ae382db20da18fc70e85530c465672bd1d23105ca5e72bd0c01f003203ca9b6d36d199d5e7e2ea84d30a2e070478c536d8d6632a46458c7b097a194c15d816126d95e76bcb8c9eaf371d4416f828105dd5e5eb778c70a8170b9464f4c5da84a1322483c1412815241691880830b4e2b542d38c61072a241c482859b18b60b9418a816118d6189c9b0806d0dd231b43a2830705c20aec62e5231af2e020c2d3979b054e0a6c5245223a4620d84911579b8106))))) (q (q (q (ReplayFast.packedGroup 6 0x5c66346861aacbf07cc63e814702c231749e884872cbd20e641c883709fd5ace35e81f32d655c362d480830b2530ae6158ae6ae135c3466556a3ad463342b12d709196d54fea9f9718ab77003411054f78d525ba2a76c191038952d61d585d4a9371aec313863f0ffa1fcc3e2877b0e8a133c0e581c9071a4dc417153a38c4e02fc15d8ab10fe607248d5c7451f4524163138904a20f441c153829b149d441e60d829d145128f651e8c08a1ab1804b124b6f8d7617f45b74d03872231ca60acbff054228ca5b7c623098d2bd65b78b6095e70e4451a46238f821efc3fb87ef0c7e1a6c9ef44a7946e0a8460140c3a356303a041c0c30c4643549d184a71652030c86a86a90c46185418386910936020c68184a70b4e166c578829b158e0b94564c4b7165a2c045888b270d765ea2311c0830c4643545648acb874e1752564c0831a06129c2d38ac915ee0a6c5658acc9593020c0618307061e340c25385a715e60a6c5648acb85ca112a564caa315922b2c60a8ac495e72bcc57a8aa715de30560a581811829030e25380c3165d435625380c3010616245974d03894e2b6a60ac39103de121ca4d45998146095a253c0c30c46020c60a84a7074e441c0418623094e0e9c86a80830c46129c1d385d50106169c31180c3094e56fc1d385991dae01ac6818439094636e46c7910b9b4a5e345e54d038106169c0618623094e0e9c2cc8ed709c252ec6818d9b0c0236e22ccc0c322163052253cc150186020c2538599220f0b942ea85892215166625380830b3243562c485d48b33030c2cc8db318ab0e446c74599894e020c2ea8c150106030c2538ca10536169c27184e10a2e14642cc8def18aa5ecc7148d5300d652ec86a81610c4e5f1c16982cf02f643eea9b82e08b33030c91a44a7982a020c061838f0b9643ec25382e50c2610ec2cc97c5193516660f986a922160c3c183869108ee13243e087bf0f4e4e64a76829b185e307ca418c32894f53dc60a84e50106169c1c790fb296a0c3c18385cb0d521854348859909c609540618d5f094e09040a082c71a62104c15d9106a9ef020c1c790fb296a0c3c2e586a90c2a1a4424d847703e613243df939929ee0584b778c5d02822f22a7bcb9f1a5e05040c18e388b33326c23b859902822e0cb778b70a9db2dd46418141030238e2a5ac0c3071e48d46d952ad97ee5bbc5d752359b725bbc69b520388ea077c21b50fb8106172c1c78c150b4e139427086a924060c3c183815708960b94307821b058e1a4423b90fb053630dc0f98c1f02c23174913c147186143eeaf385991812322c63d82bb041a43ea2ccc1f318ba13240e881610f7e16645b85203982a030c22582e52217328414d8c3c982b030c04185a72216020c2d38623018630541c785cb074e480a90dc1611ec53b4e0f981611da5480e3548cfb1a0207cc18783070c2a2e2c67486910282060423b949a982b030c04185a7182a442e2ea85891a01305604185a70186188c1c783a70b96112c3268c149da7050462e4c158d5233ec66c8cf51a0207cc0a381610d2211dc62e4599a73238e2061c0830186188c1d385d5182a166421f8439165a13841a48ed2a1db039c686c16929ed1666041862301860e9c2ea85991a1a0a6c60a84e122160b9421e8acb069243b2885c0830c46030c60a85991a1a0e9c2ea85a709c252d476b94bb1da62d14876c6051a053b4e2fe8d029a1b020c60a921a9a1719e438081a89a07146428b97c8982b020c31180c3074e56fc2cc85a709c6593c68682e5087e10f4b618c1505363b4c6184c158baa14642708349182a340cbe097989a07169c6084c158baa146427083490b4e3054bcc8605040e342c68191cb067a46ea60ac60518293ca630291689ba753b44034d0d8c46020c06195bf2c9e0e9c2d384e10baa146468682e71dae52ec79497c32f8218146cc8439092a128c18b8d8d1a6a368c5e48dab097a039c0b086292d6e07ac0c18dd29e535f0c67f4ed38c0a051c99187252f0d3436041862301860e9c2ea85192b7e593c2cc866d01ea169c27184e105ce088c76b94bb0476480c68690d51da6128c20983111e320bd491392ac9da71394b6197c71e32097c16982c705ea442a686c0830baa169c79497c70c0a0b4c68684131da643b2901c0830b4e16bc2719235056a1cdc38c85fd24064dc496b52358bfa4352382c7530e0943568e8923504d61c9486a40c38186166404197cb05ca56eabe5c0c31652030cbe597cd87222c82be5c0c32f3952d614d8ac6a437169c57843fb8ca60bba061d21b0b32020c06182e507f652d4be2c29b186d0fee04182e52f960a6c17297c505ca0feabe5c5a7182233cc1c897988187166404186232436030ca5a829b0b4e138461b85d51dae52ec28c85171b6217f4be4d7c11e5152d62d38cfa8187486c06194b4af8f175428c975a8187188c04185990b4e138406185d50a2e146476b806b29765f1c1c897c10bfa3632be3c5d50a321adc794975b05a64f9a76bc11901d63b5a061c29b01865f161c88c2e81870a6c04181f309c21aa42ea856d18761e8c2fe8c311e52030c1a4553f84be09b491954b58106169c67983912969486e90d8b29071e54fc172921b2f3b1adc25b859b16022cb431385fd0c7e1ff43f987c52b921e4458883051559486e90d80830b4e0e3ca9f82e50cda) (ReplayFast.packedGroup 6 0x7cc35c86a902824d9c2fa9617190e060440c8c70990f1ae40a091dd08fa11dc6378c89190e20641e5817d08e14d9e35c814123ba11dc2d780832d65206635c9777124e5c5c0358818920b44b435c89051902249c1cb8caea25b2dc4b77839716ed24160f986b92ca5205607180830b36205418783050c2e0b1c4828ccd1972335464786050ca64d9a482c6b9120a3cae6338c8b18f6333c3bb83170576194c0b086271e56541a482c1f3120a32ecb6b8c80920b12dc2fe87a318ea24146424815a25a333465c8b830d7a2052896c6b92bce055cb6c81f32d9e44b45bc96d716e144b618382c70d72205463a8c852a9e0aec2dd912cadb332d45bf92b318f55b5e0b0862723155b3eb678cbb102a2e12b67c1f30f46594c5bc56bd8aca1c929fcd3f90c815ae65ff82a318bd5ace6348e9ca3bb07aca1787c10f7e1bb49cc91dd02e9594e24485fd0c47188ca1753fdab5e07a268bc48b29e131a62ad859296c3303c1878b60902b07cc0a08c2b090e4fdc0e893fc8caf16bc0718c6905ca038c32b88151a2e5b64b6b839d2ddd205635c965301c65b6421c85471029594e07185af18d20b9407196532db2195c35c96d702c2189c51881f12315594e63182a5146d48c60f89230ac4b1acc2fd863ea8470e5468640e381c6169c64e4173890e050c264942302e516f600a802301b1038e2de82e501c557f61e88f6aaacf10e464b542587aa3daa9a7c6ad27b22b8e0b5862081c7327c0718ada954b56f4b2540e381c62a9456fc4390a8e1ae464b877519252a9635c8ae315ba2b5c56f84bd0c4e18042a3863f0fe61fd49a7873f154a055c0a591671dba186c1838ad895c72b8c2d380830b5232542c99425061e186cb8e949781da1abc99e81bd1f664e02a12c6b918e22dd4959c1610c4e07ac8c54fd182d25ada3bac7752da92b8e2d385ab01063f4407185a90b3657f42a386b925662b7483f89e915ae12f40708627017e34343fe87f30fea2b8437f877b0e7e0e2c1b5934f08722b7c3008ae2a69f166c182830f15b257245754ae395be2a940ab81ed0296554c8a98edd22ce2b8c2688ad90bca066c23752b3a56610e440ac815146a28e451796d51bee02fa40ad57f00f207c40bc934f0de2205463b52b3a56628bc51b816114614ace03c934d20a231d2518c6272316051c30081eb0c7e280c3fa83050e7e3b74518518b828e1804bd64a1f88c612aa493c16103e65af2491c3d108d9072e023815481c716f4111859b039632a41728ae518f605841c98923124e09fc66685470d72425c05f87fd0fe61bc43ae877b0e8a4d847d182af0e6e1c649b882bd071a0d9c03a80e2839716f417284490b4e16ac04186bd073a16f411185a904fe1aa42cd86ad143e2b745748ad70a8e189c05f8ab10ffa1fcc0e581c903ea1dec3a2838d05c60d0419f96e6943f07cc35e839d099e1f043fb918b25665ecca128161143e41daa12c90b18fe13fc2a3816b0c8217d430085fd18ea32041e68307259b0b142f952b394825bbc517518b81ea01e41d897612566151c8e6507f90d621b427f5043926224cc27f4929924a24a427f4cb78c4a1af4558864303961ff43bd93288f5b1eb48dc4cab80820222212c62902d21aa435687a70e921092615c1f3028650949fb4a1f80d65c82322d1bb06aa46ca2dec5bd2ea219123bac6250f4a594a322c5bd143e169c3228ae7195632dcbe2814702f61ba437887a50ffa1dd46688c7d02c210f4b5c8cbe8eeb597c30086408c8b16f41738bff0a961dd456e8adf15ae0e4c322843d15c218a4a4b4775943e2ffc2a586a90d5e01f43ba9759259a200c02183052bce440c11290f28eeb16ac9c0918b035e579a2dec5ab143e16f42d382e718561dd45738cab19965f1463e839103e605840bc94a30dd210ec34a87a52d6e32fa3bad0430a9641fc56e8ad7072610ec570833d0c5205a48dd82310ee941fe03e843b2afe41dc6548cbd0f5231ea821cabf181230045fd97b903e6599c3e0843b0f4e520c6024c2b943e169c6158ae7199632dcbe2907e9857287c1738c2b0a96020cbd986a90d5e1ab43268443208621b456f93d902d61914ab38ff920c20b4c8c54645943e16ac03586452702052c0d78aa4a087110c615854b2f661aa435786ad00fa410c4948cb527b2051c0b5918b2acf4b344018fb32a420bd477e518b81da4e04a8b8fdea08716ac2de86ad23161af483b93e702be04f421b93831df930ae55f8c0917f65ee435e81612f1928fe1e6844a943f169c2cd8c2b2dda410c1738a1f087a559c51f8cab197e31f41ca80e11a19559e1568a3514721ea45174a1fadda302cab38bfb0f52287a828c1472f51410e2d38c2b2dda022c2d5931107624144b12965f2d4610ec1a490431fe65b3ab2fc5470a9a302ab12c5a718565bb4045931107625c2482896252d66152cb2f56b38b4e4c44b848c0b2d6605845fd57c58b4e302c57385ab00d619149c08141035e2e02bd9c20304025482bd4c6012b8d5e66af38adf02962a9283fc5a7028e16acb2f817b071e1bac9d89399015e06bc83f8b80a3171af407685ab23155e360f985ab2f1919160768644a3170e3c1cb93b1023206bc035918b16ed109621294ff076a0ae42f9578da9465aec03595e7035e4e02322c06b046208dc9c0951721e5190632286950c815e1e236819906fd)) (q (ReplayFast.packedGroup 6 0x5ce9bb8fd08187051406197030b4a09140718083043605cc253807d0b4628c4354859b1952319c63d80e7028e058410681770dd21bac397874527320a2416f823f05720aec645830506020c1c5bf817d199e07ac24581a8894f318c6518cb518ea56fc106964f2d8610f41a48cb1067a47f487f82d322e505ce0619703028a038c6048c0317f256fc1d381472c9e5b0c32b85d50c0a1a3c6074145848a038c2cd8173028a2b5456e843b15c2319456b4145898a091407197bb098a129c0a28c5f041a058403e969c828b340c639807d087655fc0a28c76894f166c5fd8c5b087630120b9cadb01c65c0c2d2821b094e28b4262822b02e65eec9004173871e317c6388161041a05ca516c1f32f722fec0a3816118ba124c2438b60894f300c6318ca318ea083403e839102c205cea51965d2b05030e12280e3018628f421f8e392dda28b4253814702f61ba43d2843d16f218a47e88a3918020a8463040c381c638e4122859b098a28b40b080c3094e10ec5bc8c5b0c523d8c37487450f4a0b8ca41820d18c1030e0718a2d02c207ccb768af327a205cc061830f15e932261c8833d1912133a646c62902d2569c3a687ab2d6d3226a8f948e95e70e7c5794c6f80360d32632c0e70722343262dcc0917f23004bdc90ec970b4cfc05f4b7b86b23c025b9c6a90b965ba251cca351fa228e2565d7c12e6528c6adf83a72c761752516cc5b17f60a845174a0383ea0e6426748a789325092122c24515b51cf60b08edd0576244439e4245848a327a32bc0e30b460e9caaf85a5221e0a0450191051c523b5a122d6b9048a195c51848a3adaa189432996068caf10e425184d3071e195c2cd830f060a2b2cadf88a3195e290c9188cc29147166c07188a3145a28d451c90ed145d228e45188a6959732fc6698c8d0976189435985fd2a9d28c6b5c82452e06168c041830f0b2e2b2c122830f1942091418790d50d6632545b981c903e228c45174b73992a1acc63881472e1120e630e870189da31ba122d6b90cae020c122870109420c1c26984392786168c2d295bf0b96592c30688392afe59245b982bb1f462dde3a686f126c12dce486890f27f51c0612296b90cae1c045b98b77170a1acc2fe843916f656045c0cdf72da92dceb5c85a301062dcc632814103d616942d180e301062e0435996172e125dfa632c1410b4a168c07180830bfa2e060f58c6d195e32045218317097a039c0b08b8103061bd436586ed0dee567c0b84b8199921254a9b4b79947230141508c6496e70e9cb6c47019702334c0f586b30bfa0504b0b8439197d0b660d4870127bd091612283072bce0b645bc8b7116e618040b0862705763b74ba082e085b35ae4122970305b231e6adf83a7146f1a3c2ea42d985ce0914af3815701c65c0c2d1830704aa169404180d7146e180474a861d0bca5c6422397bd03d61ab4bdb823d086e01ac0ef817b02ba1bac9cc873f2aa60b6463c82bb19113a568878c5f20f60a048828e29288e3f8a51bca37194631d464283f9897a058407b4245ad725c0c2d285a30cae038c0ab95e70c36435418883f905d203d41d3955f221e280c11182b70e6e1e6c9e5914f272a41ec08d824504760a048824a03a8525b3cb7c910487f35ae418890d50c36579c0ab970301c6020c1fc8a03170a2dc43d0c1f12e850fe674a8e970b461aa435681eb2a0e5d845218c6d1976320406f816102ea1ba437587450d961e847d1817d03060ae41808cc90be6095c0558473076a11dc1fc576183d61accb0b97092f0228bc639915109a20e548ab55078b4a168ca8396492e871accb84c1610c4e5eb2b81c65719394d060c09340adfb126c9c556e788ee57f2b6cc5970ba95ae6b5c8ada89271adc24956b9ad72327a3bbc6b702821ddab6bc1e502315b3e87b822522095ae664d97bb2f2d5ace0a09614ac93242c48493faaa9f5bf4ac0553d83ca045aa9bd50719925cf49c55507926a24dc27f536782c2189cb24512d80d605c260acc1518bd3cae1cc96ee9a17122c68544a7894e318a71cd703157d331e3598cc68caf195c56d4cc783de594a660c4f50b59321e0c093b68e431abc08980cb036e0314390449383e6051c24284928caf195c07182e52d71195e071865709da16bc637c4f30b5931ae0a08b83857605d4a9b8fa295bf07cc0b086b92dde05042dd974302e9195e64f865717060c3c1828adf0d72435463881610c4e18fc3f987451f460aec6414b838d7231c40b08b7503d605040ba86f10ffa20562a380be8caf038c04186a90b36205432b830f060a18641638b8318d6333463f8cd5191e1af40f981610ca60aeca85891119821ef44038f77198e11eca9e85b72b552e0e182830f01c6166c35c8f2b0d720c1418786a918de07cc26796ef0f8232045c187f70bfa3ddc7128c7698df0e5c6494b83990231bc63c85fd0e87194c23d950c8caf20542d780e30106195c6358ccd170631fc18b84b703e605840a08c87060e323c0c082bb1c725acc2fa8edd0e861cf40ee874505060b7a71cc18108ee126c71c8cc70dee1d44a8d4c879706050466686bd19aa1dde24491dc8caf2054071865718ce2dfc63d81eb02c21ddc1838c8b03020aec7d1874d268232a23bbc8150cae2dfc0a08c7b0c4e05840f586b90eee5eb2482c04702a520662ad85908caf44b44828657060e) (q (ReplayFast.packedGroup 6 0x5b5415d820b1bba35dca90823d049e4d3a54bd311152e2f7e03c80b72f451a563598694951307ac7988a8896c309b4135907895132a246b68dbf14af12f407b47758106206406197890776195e0ab861b21ee18e6136916885c70b8c32b81af0106169c1878819060a03b435c85a90b56030c2cd85470c721dd4b8f823d087216fc105934514ad1dd67148c008c73151c18786b90c3614fc69b9097041608f46cd806b20a106be04185a7061e206418285a90b56030c0d7938105ae18e4bac46578cae0b8cbd980830b4e1ae408280c30a8e2d845ef8c69154a10e44c4877513252f7e2a383072f661ae42d48bf917be425c1058c01aa423afc9ba4bdf92be56f45ef4bf98a8e0c1cbd986b90b52166c2b6868b17be425c500820b071e548475f93b097bf1aa43568d3912be1dd49ec8d47079b05ac1e692cc96c3151c04185a702ae31a457a8141028e2efa57ac0c322ca09b4ba64ad18282051c5d14ab182c2189c35c81eb02825eb4b9185f529ed1a560f581430bf65c2232bc6570106169c40c86b90186166c2a386950b7e363c3ba84391b49295e6a587751a7d16fe35c85750bfa14fc32084110ff6134c3f3838f0b7d1a5635c81570c365c7429f8bdf0d2a3512445c3d12b65195e35c81050186151c32b85751aa62fc434ac161017e07acb59465781060414171844b0a8e169c40c82e70b36112432b93090bfa354cbca8dca8caf0c4404185a710325ecc2d586ad0c32106427c816b1116188471485f3849e54822ebc2cd25410b8e04185a701860aac082859b05c60c3c18288190be60aac2eb84390946295c55884d30aea2b422ebc2ab0c36195c3b98a6485c7041417180c30bae0c1c2d397750d292bce2d383ac8d2b1ae4155815715e6137e0b084df0d2a28245078fa30c02051c3a3873f1db92bce1558a0714b2294c2a381eb028218040c091670c821a2c3fe91650dfe09bc0d345d7820a020c2d382e310321ae406182ab0b36175c21c8a570c4e2ac42ba85fd0c7e1fd43f7867f08ee134c568c38f14012ac635c8a8715622a4252bc6b914ae296c558c5470ee92a4e1c985751401175e15581570c365c7450781410bad223e9ec861906520c8c210488ba70216a49ca86b901861aa42cd823d04160a34549814117e22ea45e885fd062a189cac884bd0e8e1d243f787cf0cfe194423b908317d11a5626f82bb1411195e31382ab0c362a0435c85750bfa3ed431f87f32b92299a2f9c30f0d722a0c52f8a9b097a189c2ba8c068baf2a340ab861b0aea17f48b444df83d605843138141231605d453486e9057646aa171c6b901860aac52f8a1303d605040b0862702ea5c2437485fd0e8a2a6c1708307057629b2144c0d505ad041608282e30186169c5ad82a915a20a24262808309be11242d58e292f6622542d384c52efa4d3a26fc5a715ea0a22171c2892f6603d408284b70b4e09fc04186a90b361ab435d82e311222ce49ec839105ce088c15a8b0b0e6e189c38c949b0bea17f43008b5d16860c1c58d957b16a2129e24d845987a24d5c2f942e3873a020c082828901860b9c35d859b0a8e1164313978f017e2ac413687f303921d14171820b047a563c08891cc88b3166c22c85472f66169c26285a90b562c0c65b8b07067e38a49a796c12b1e4dd4108859103de0c3c55444598a8e1aec43986272f1e2ac42ba81ef113a0c3c432433f8b4e5c82144c1050b4e030c1448b5b055627f2144c5a7098a4c440828083096e166c35686bb0512224444689fb111e2ce444593d903ea03842eb84cf26f61f043de87c916161d243fb8789062a189c686838d0f9a2d2419d833f0aae28fc0af80bf1f4618fc3818543057617f422c84de85131aec2d384c526220414061859b0556151c4f686272f1e2ac42ba81ef094d041608285a70512556c5798d5502c2195c03594a32b064f4434a86e91be21d1418382e1057635f257ac4c52e412bce2d38dcd01862a7403c80e12e5e4db45f94a3f947e10da144c1050b4e556c14486570d7a13142d5827f00d638a4a5181612ef5195e57980da8513041406182ab0b4e556c35482890cae298a082caf5020a03b435d81f30b4e16a43578af301b64ec403580412eb22d8411d952103125b0412c81e92b4a0c1c0af95932b061bb43e0942f09120e446e74b798c1a112a57ac10501da2bd457980db073a2d86357806b047655bc0c4947295eb0414579975d01b52bce26285a7075104162d380c315e607cc262931119221f0c37096ef14c234ec03c80e12e560414187830504de5ca2579c5a7098a4c4406182ab2f3d2a4eba68a3d84da097c8864a39aaea2dbc55e4a2d985607445164a31893a57f2516c14328011b360b086272e49195e0b081f30d7a249c26796bb142e1efc0a3830f060a1fbc5458aa114e215d4ab2867b2dce2a4a253c9ff061e2792144c5a70186020c25393d90cae030c2d382888caf2774155885c85130a244b1885911223cac4d84289855620f442482891059129e25389db0556216a253c4a7135e215c4b08f2b1119129e1558847107620ac144c3972ddd091641a82ab11fd05de3668fc6828b07cc35b8485285e1efc3f787c10e82051c302966504da0b6a061c24505ca030a071c5e70c3e13fc01396b0818709140718145018610fc6548c67181231ec21d820d191a32f2061c0c315b5) (ReplayFast.packedGroup 6 0xa7c67f80e301860a7c6808083018616bc40c81af053e166c2ba85bf0423038c061861b0bfa33d41088305094e48f412f91e4894f159412a421182ae051c8b441af81c61ae4061829f035e3464670862702c217f431f87f30e8a0b84ace83052f5e2e520d7c0c3053e166c68081f30aea08420b9c2ab053e2922082c62502c6585432140e38b4e038c595853f02e65ecc0d78083061e0c1407181050d52166c253889516ae2d7c9ec8439094657f45f344a7818614fc0d780830b4e0c3c40c830501c604142cd84a70b7e2cba29fc5a701c62cac0d7830f0c36020c0b985a71032038c2d480c30be62d7c5a294970aea181429f45f3818606bc187861b010605cc2d3881901c616a4a4b85d7111e180429f45d78aea2cba29fd1e504be09ac8de90de894f1ae459b958716b22c6425e85750ca6129c5844173835e038c082808302e60c1418785a70d52166c448888d16b62ce45aa8b5d16364f6425e86b30ca62c2c313957b2a162d444538b48894f374c33b41af8b4e038c59585f32f66038c08285a7010606bc29f84a718d221ec55244a7860e5ecc354859b0d5a2d5c4448b3716321ae49ec95bd097a2c24313957b094e2d3a29fc0e3165a038c0ab8aad0106169c63480e30a8e2bd40a58b22835f038c59685f3035e020c061810501c60aa43b989f7152e2cbc06185750106169c40c86570a8e14fc8f086190bce175a4fbc5a71032166c56985bf8a8e16fa3b9c59b16ae2cdc5ac85752f2a2c220d7c0830b4e206407181050186055c0d7877315762d140a58a888ee7038c04185a71032186c0ab80c30cae223c0a587731579223e3b98b468caf151c57a41af956e561c0d78b408be7038c08285a7018605cc5ad8b3916aa2ae44fd81ed016e038458583150be60c1c58d81810576510c5a4865708722d0a32bc1810c02052c76e9731034d17ce2d3817301c627ec585810516aa2ce4070859b0be610e4a118b488be72d6c5ae85fd0106206455c80c3168606be0a5865682e7038c08280c30b360aac4fe89f913e61ae425e89ed0c4e05cc18389ef2af627dc24b8af309a505ce4f989fd0b362a4c4ff40e3835e038c2d38db481c706bc08285a70186020c354859b01c60c3c182881902e65ecc2f98b810872128c5ee888f2bfa36e45f3c6b529e634d418a8da3097618a4a8587cf295235a25eec0ed0d5e06cc0a7951703d24e0402d816e970304140d780e302e6020c06185a7061e20642f994ad0c36525c5c081471b312f4eb87826b2a1d2e06041833115ea5c6c2da913d09a245841f88d988be75ecc0768305061e0aa42cd86ad18a627546f78d7927b215d435a86531aa2542c15d8ddf0e424d3c0b580c5058a42e413591a682e7020c2d3830f10320c1406182ab0b362a645508a710aea1ad43298a632a160aec54784391516186c0a38605254a54448b440e38b4e16a4061808302e65ecc2f980e318d22f4c04185a702e617cc0718c69035e030c2d58b8102822f545fb8575175a10e41a48be7067a1ea4970806b06c24e049f992ae9703020c2d38c6901860aa42d58c3b152e2bd42da8439069245241a9835b227a573c7f04a9781da1abca8b933d02a602049c040e38be605cc0d797b30b4e020cbb98157151231a41988af52e4616d489e84d1060e16a42d58e9d22c2187407185e5225e456c1f28d6f0576350a544c5a70106206430d971b15ea5c8c2da8331227a2a24268916095130fc46ed953917b917ce0d780c3020a2fbc6a88a89035e05cc082808313aa030c1548c5306221124bd985ab067e38a42f9934e95130c1c4518d7882e7030c15581af020a020c54c8a1714c605cc1838a71114706043d0c2bb05c705040b081eb02ea5c5c375826b0e7e0b520b9ca17028205840f58a850b4e2064550857505c610e454781750c5205ca171caa11516055c30d8f28835f04141718a89152e169c187830504fe166c3d080f5035e088c15a87370e322e0421c95c317f21acc2fe88a30c4e18fc3fe87f30f561d14170959105764dc42138d7091471acc69d8d271a9212f418988a297f3570c6ab8dcf1afe379415d96d5282a3e8a5c0c5a717f2169c2cd8db707761acc699862702c22e0431f81cf0fe657246b047a1820a0b8c5448a970b4e1e8425195408f430b8c54485a7061e0eec3d08bf9828e365a5c0c1752e121bac359873f1dba35fa3d0cdb71a661e8453e4a978b4e372425e8d4f02c25db2544ca970106169c17185a901862a24bd98bf918d20b9c5c08bd3860e2a9401185bd04b20b5a5c0c5a71a66189c6008bd317ea1acc2fe84390c7e2e045f24c0182c20c4413f80f504460ad439b87190106169c63480ed0b56030c35781eb028205d437487452b22082c9b89521047a4e4c1278081268603645b090ea97f30b8c2d397890eea0c1c5e385a703d634cc2d3862702c205d4374874505c20aec6b04a89952e169c17180c3151210e45fc8a1517a648c45f24bf98872570c0a083ad09a611dca3c80b714f92a2654b85a705c6030cbc481570eea0c1c5448a1517562f6c5db93610c02544c76e4a89860e5e245fc838f09a61a3c06b8b611a6605845444bf983d62fe40b0817515121ba41358745234201e4bd14bf997be298254bc1050b4e0b8c5f681eb1b92273c4e880830186050454b8d4f05ce189c0b081750dd21d143d282e12b22)))) (q (q (ReplayFast.packedGroup 6 0x38c54f8a610c4e0f347db8b970fe60c143a292968423030c07181a104e60c14108843904c6189c1718fb714a234249188d1085c71ff43f986f10e8a5e9cb9b82bb148d098e5228cdb2462337a108c0c301c606840d78cfd010609cc18285a30b2e340417186270c36038c25380c30b361acc2fe82110c7e098c3f98ef52b9233a2171c0e319b109ce1398b9b140a2e1c5c686b303e2189c0b0918b171e10e49188b9084e70b8c13983cd828207ac35985fd2e1109ce52882731a1101b61ca806c85c7291466d8273872a2f7a0d0c1a10b520c1c0ae830f0a7e030c04186a90d5a09cc5d488cd11a22f445da862705764fecb9b874d0e8e1eac3a98fd12a362f8c5f4816b16f20f549664273828209cc0c087a11a6109ce0f583171a4a25ec4be8d6702c24fec25e80e702ea1ba4365817d030635ccb7e844a83431aec0f980e30b5209cc183815d061e14fc061808305ce06841718459028e16fc1e681612dde0aec1c797370e9a1bc4ac1806b1dad16fe5ec83911799116617186bb03e6112c1e6816117050f36354859b0d5a22b44578ba127f6322430683cd17490b8e5ce85bf1765068635d86a9034205048ee847708fa112c22c82e306520c9c236895a88b31aa4356860d08b234ba171c95127f509ce2d480c30a7e0a741398a83097a039c18780c3053a284c0f58317060e29b4120818114be058415d81dd0eb20bb2139c5a9061e030c29f829d04e60a740d08a5484e7281c2df8a0c82bb16a418780c30a7e06bc183815d17da35dc12081811a9e0aecb9b95a105d9057635d81f3096e0c1c187859b05c634cc31386cd0eaa1f04a17847703422edc12082bb2af65cdc1768beb0e9a05f43d5815d076a0f2cad18be4834307cc35d86cd0f8250bc23b872d02c2189c25b831702821d0c0ba85f50dd23a743a2856d2b225cdc1408283059e1bd40d0827285c71aec0f982e30c4e05848c58bdb114635b2171cbab05c635022d4c5f301c614fc2d4808310160c1406186a91116372c6a98d7b0c4e058412082bb2e6e1d343a387ab0ea65b54177951b05da37843498de7038e3ddc8c58dd4911717f43598d310c4e18fc3f987452e6e0aec6af480b8b460c5c354831110162fc44eb89d91b96354c0f5814127f612f4073816102ea1ba43a287a50d965cdcb6a817d03060ae46f08de706020f54a72847490170c5c359859b0bfa1fd45d488cd11a22f4431393fb097a18fc3fe87f30f561d143e696d52e6e19445f182b917d20f54ad9964f1ebd1fd635981410bfa07acb848d3085b31944241818305b11d0e0a081eb0c7e5eb43fe87f503a21bfc39f81a704d60b6a2f9c5a9035e36ba2d4c5f30a7e06bc07187430b520c444058c552469202e07184a70b4a168c35d81f30186020c35485fd0c4611dc23d844b1116202c00d820509f63d5c30c89510c4e0584b77970925aa04f45bd488b8652009c27c8f6b059618644ad90a312f1202e27f8a311b0e16fc69745a981c606bc3a185a30b4a16a406180830d52166c1828bcb0f461aec0f984b7062e17f4311888b0c4e0584b7786cd2e1218fc96a838f0e5a1f3c3f9806b1015222e45688af1746222c27f46238bfa1aec311488b88ee11ec5d3819b07a211c22d4c6bb03e612dc061829d01061aa42cd888b0b52286442f886114e6299427f862702c255ec8c58a9514622a322d4c6bb03e612dc14e8317028a17f42d486230d7607cc25b847708f6229c31386cd0f9e194c534883f1082223c53548a7907620f452c8a5d111f57f427f45a99412281c32986270b51222e35d81f3096e0a7418b859b060a20bc50c8831141a13fc0a280e7141e281c31381610d9a1f043e786f5285e19440be8477271628423a1c6bb096e030c18b859b0e86222c1828db70b3634cc35d81f3096e189c36687cf0ca63582445c6bb03e612dc18b8bf50bfa2eacb9a862702c21b34b84838f0c7e4b5439687c10f9e1fcc035942f101719c43a2811b2b225cdc0578281059a09ca3a1c0c3053a0c5c2cd8a15153e0c145378653252e575c53045f3835e020c17187430be51dce23e818310151d0e0cf83110d7607cc35481412ca6477423b847d0e861dcc9fd8d9b111636b23b9c203040a5b744e54743865256cc4e645f38d7607ccb298db68a7f038c67d853f061e038c5c580e3035e020c67e82e30d761aa40a091dd08ee11f467a87430ee617ca32bc65721c51dce194832708da250a3a1c5a30d5233e49c583d12f0d195e13190f48be724e49fd453f81c614fc67d45bf87225bba29fc0e3035e14fc67e8083089634040f985a50b461aa42fe8b8b060a24ec49c84ff146233a43a18cf88a7f06bc07185bf033e038c041831119f607ac35d82e30a7e331c4a5894927f605048ee847708fa222c68945bf9a2a1ddc68e410382c2189c0f985fd2dde040c96a45a98d9a1f3a29fcd0f0d76594a171c6bb145906be0d780e301860a7c187830705c62e6467781810f423392171c1af01c6030c2d7808305c631a435c8307061e0a7c29f8b871712189c0b082bb1f461d1c3a287530fe6546c31f8b930bea125c74e453f83d61ae4187829f028214fcb2585f508725c24b0b8cde8a7f0a7c0ab8ab119b10b8e0d780e3061e030c14f82e3172a2e1cb77839717190b8e18380c3053e0b8c56f8cd885c733ac670959d03020b8a0d7c0e30186) (q (ReplayFast.packedGroup 6 0xf4c23a4a938d7a2f2449387771ab12a46b3990f484c7098c77e4a899bd62d6c5f987771be12a1e0ab8f190b6e11cc51bca371dc111ceb8d947d21e90f4e23983d309652a0e03281a094d71abc9a14a698aca096a52ec0cf022529362978348911f223c08c80eb1447068411e4979861a038a447c88f01c625e441c823d09d6138c2b296e304fa0434380951727060c3430c90d092f3223c4bc870109a2038c41c84eb09c6159413e810d27e6545c511844708420c3430c4a45961e0aec58f4a3f961e2c7ca8d8b52946f5dcc0a58b44944b18042fe8b4694475ef411e497981c625e4066844b0892223c356877510720ea411e84f72dae306421b83cf2b5e04624bcc88f01c609f42b28838911f223c2ea494b840a3c62212cb1116022c9c5929387084a1d52447c5a5074e08f4bdb820103424c6c032888e914f1124451c6ad086e28fc19493fa911f112c22486ad147e27dc21b83ff0a3a4fea445c20304f920e62d68531047920660c181811ae9185630a8e9c8eeb13bc66041a18d521abc0d047438ac60dfa390c54720b64b741aa92c28cf70604a2145f3813a026c0f445a9ab4a035a093c6af051a0a3c093453f8d5e129c2cc936488b328941c88a2285ef04d417b82c480c7018c1a644278c4a0cf4864842687a35ed47fd42ef8aca095a14dc2bb29fd0846ba4825f04da48e4915835b202906be05381e883434f94110414583620362071c0c3028a038c0d08af1053e2caa0d0c8a7035e06841838083028a2ca42cd887910f62b249fd849b07a218349ab8f5e835f084463c81a1828a2cb404181450d52166c4a585f303420c140d78b3d113222745ac8b0f163e12f49fd86bb0c4e28c4abd8b52835f2ca4be6979c834317cc0a28b2f16525f34aba8b6e82bb158c9ca414582ba0c3c0a2415d82ba06840a2853f08b206bc25084d308720e3c2cd888e834306840aec1450a7e06bc061815d060e2fcc6aa88a31af906860d7853f1b6a038c0a28307094e020c29f8c69035e055c06186a90342134441c869083435e2426982d708ee5c6405793232a9a0584a3c96de828b051429f80c308b20a6c0d78c38828b020c29f881908b20c5c0d780e301861aa42cd81a1060a129c0a2867b0b5237ac6f88d551afa12dc0f986b70ca6058415d82412a160bbc6f187550eb23ddc3a48de905be061c14181dc8cf7084407180c30d521abc33d82d7146e04340db93e5261a08820a2c53f035e030c39085a91bd637c40a28dd68e43038c0d08305094e0844041853f1032030c33d874309ea13dc10880c3088e0b5c088810d0e411d0e04180c3103219ec2d68531146d19ee3a184d2834314fc0d78db504220c44041853f1032038c06181a10cf6222c27584f30aca25e406182d70eea046411e80eb04411dd635487749117030c357888b0b5a14c451b825705f6005c00f80a303d210e40b74a3785ae044411e488f9b1636848768d329117030c354955f05ae16b42768531047a1dd6040810b2dc252aa33dc53f035e1dd229fc0c308b20a6c33d8c3b111e0c3c29f474383860b5a29fc0c30cf6223c18280e3094e020c10885a30e86165c29f89a3111528469168448911f19ec0618459053630ec2d280c30422038c4478a11060e172c25389789423229c4478307142128b609781529423038c10880830baa09cc22485a50d5e1ab4345868f1dae573c04094bb142207942169343084128462248a3f086e0b1c20189f99dfa3c041ab8f1893ef5654224488f8cf6168c10880e30186020c357853f0b960e9c447872504ae003c00b80a326864cbc7ab811300d6256c0a08b612e1d25e616b8111047a55b4110488f84220e9c22485cb0b4a038c06182d7022216f411e888f085a5ef24adcbd517ee2eb45f7816107224f424a4c5a30b2d229e45389490421229e2258211114e252e22585f38be608424a4c3a70895250e02380d9003e0552405c5a50d5a390c953811b03ca03a4a5d84370652202a33dc67b042231e40d048a7946e56fa447c5a501061ab4bdb823d0892080451f93fa9117084406182d702220434224823d04021c82405c6af0d5a4fec0b6816b27f91e8620883fd1ebd1d0eadf81c30b2e0b5a37ac14105b111660d780e319fa1bd422c472d8d6e477237ac2110b46038c06181a1074e56fcaaf964f0cf60c3c13981570dea5da45c746f599ea5dbc061467b842206842f9c3a70a7f168c04196d884e71284adf42638bea1902108c2110186098c14e89f084c7038c578821184c6084406182730a7d16fe992867a8a7f098c108845981c633fa171c017069909ce14e8a7e84c7038c13180c314fe0a7467f426384c6030c14e830f060e282c14e8a5503d6050414e816102ea1ba43a28fa30576299a131c211061e06840718307094e030c0d7826301ae0b8c1398a4885c7030c25084d30b960b5a139c30f2f360c1c0ab8cd902c209cc5c683952f4909ce0a08e2f01ee33a2131cb9703d6050494b874d0e8e1bfc3a98263053a29bc530824103020aec176426399da29340c080b7034d08460618211053a0c5c0d080830b36098c1718a8710be218453280e727f611641398a1888b305843138a87097a1aa435681eb028205d437487450f4a1b2cb9b8fd103060ae45488a9508720f54a6142e38186084414e859b2f6209ce182891484c7030c108829d035e) (ReplayFast.packedGroup 6 0x2852366caa715fa2bbc3668aec946f1fcc7db4a1584120ae40d095f7047928460f5953093ef09ec2ea49db83ea32424b0c1f30d76594c56f8a648df3038c1858abb0d6e1be41818b1c92b71abc54194130441252e1528ce4914f03cc23948a3ac7a241209cc13907bd20e624b8690903f1bc4a69481980ae4532405c04101091f2e51b8abb168a2d7c58e81ed0576345a3bcc6b71f011cf62fe860115191bd63e28a028d9b189c7db81810ca60aec40f87f289bf2e1c5c48b9b2dea2e42139c2730d72137c5038a5914ca294c0f5848b0df6321a33dc1eb02825a7a29ec2c91e3110962fe89da86d32c2c1528aec86cf2d6c57d82a513f90b0e009802101a50ae600695f4850711b40ce4273953a285454f83cd14c1083e54c8aa10912285a104c0e3061609cc1b3820901c620e4141887901020e9c107880b018e21ec1b4428384e621e441c836701c60824139887b2b7e111c208849501020e9c107807f0f424fec14182b91c8656bc1618424850714f43d0427386ce082413984391072038cadf80812ece0e9c107807f1eae168c2d780f50446097418682b72d86593c2588739159619ec387880b040a2ac4141467b8d5e042c9ca83d3085a50621e9c6a90d5a480a1b4c6ad15c64fea139c367041256fc41c8447082209cc1b480e301025d9c1d3820f00fe3d5c03583d30baa2b2c181827b1c860374366867b0bfa0ae44db89b50f411b36be1910a8cf717f45eb8dc31a7e35ac0f583150cf514f60858473290d0f4e1b380e3041256fc41c84470826104403f80812ece0e9c7ab85af01ea088c12e85d5159609ec15b87390e1e0a0a1b4c36906ce082441c80e301020e9c10785d504f62684405436986ce0824adf8839088e1254071847700d60c0c5e481eb10320504a274283aeb6144c169931920e600e489a4263af9a2ca2107c58b0ba90826071883906ce083c13185af00fe03d4111825d061a0c0c15b87390e1e2ca47ab86ad0d765f34aba8a39098e1ef43a8828306d217542c5827b2b9e54f4bad87cb219e48bc10492b686d304442e5827c850707bc35d86a90afe2584534875d003e594c51f948502dd098e5ab8abb16760e44186830316be54a458e420f907201fc1b38f57010201ac071820f0b1a162c2e5830304f6045ca9e92a701d20cbc1b480e90d5214f44cd8999114656bc1e98365050607ac1e682628a7b14f462a8391198e2ef229ec6ad0896229c50889f712950da64ad81eb02820da46a88def152e54bc6bc43698eee278445342639b965d3c6f0420f907201fc1b38f570b5e020403580f50446038c12e86a9061a0c0c15b87370e72175436087190e1e0e3c088810f04fa29ac2bf8a690eba258400f815f02de0b1421194850d9a55bc1b2820f15121cf413185f506a63c021b2cba91aa61bd46a6420faade083c141cbf10bfa1cf2107c3152ade07ac0bc86e90dde1d143bc959106d20d94bb5820f0a7a0a0c1a384bd0d96060c0c08d728e7b189c544863f1f6e1a4c68c8bf11af6050439e4a898ffa1fcc378874502f65cdc0a082bb17691b36257895b111e0504366916120ea43c4281935e914705b4451436781c60d9cb8a855b061a163a543c4210895277e0a0959293b70504329873c8f3b194c48887f28a87145c2c744738d5e04c497643679072020403f80f50446038c12e836706160c34181827d12c229a40f2801f14d60b142398f570e025c54ae786190f3a0adc5ad8b5d0e723bf478085fd0e1e150a3cecac916591b368af91db059a4a72239c0e3060609f44b08a69003e05bc162815f061a0c2c03580f504ba1b347ab87012e2a573c30c8473056e1ce438789db1dfa3c043ce85fd0a87150c1a992cb236e4d7c862479d97ea34746e7879d1afd276e5f98d1b1afa1e746e6447381c609f4534801f058a2b2477e85b508e610e451b46cd81c60c0c13e89612a7a0e3c0af830d061601ac3668a892ade2fb46f683cd1a9d1b36071830304fa2584a9e838f02be58243ae823f061a0c2c03589db2ade1aa4a4286cc8deb07ac37a46cd8d721b345e249dba0ee2fbc6bc8def03d60504a59953302e11e76189818103d6050425e879c92c31abc534875d28051e7607395268eeb065c3ce475d814e29a21b3c8390102038c05780cf018e04440858775061a0c0c5358af502fa2a941b384e9004a13ec0ce86190eba134c24a89db15922234469971712c1276e54389da8ebb13a427d86190eba2b244ef888c8ebb276c4e98893073a2a4a1b3c83901c6031c088877515ea2a9408580cf010229ac181830d00fe188457981950d5e04cc0ef817d015e01ac35684af089210dc19d8b3906ce2cfc595854725ea16dc981436786ce1d7454a8d4e8ebb36dc6638bc686cf151c56485f50c821ff43ae8367073a4c546af82bb1a612ce62578a892db65c8c1669315111e4a5257ac8390216038c067808114d6044418686af03d22bd427484fb0c320814278973913f1277e27484fb0c32277c1028ac893bf234c4e7877713bd2bd641c810b0d5e07a407180cf010229ac0888775018e01fc310816d02621124579c4d32c9e3d5c4fc4ac98a8e3bf2558cefd06ae3c02552c205026a18822d6c4f109ee16b254bd52b1bdd223ea958db89073223c2ad80e304f6046c2e58838952b5c5c5f646cd83d634c436683cd0eaa379ca8d8d7a87a7))) (q (ReplayFast.packedGroup 6 0x225e28983f8812315541348091298e02f2410c35524b1204eb88826d21a609acb8847d3a32a09c485647cfa332484c13392828f970b5c06147a3a326099c90746fb8f461bec929835124b91e8e926925906a649ba3cec6bd2d111e3e5e3839317791e3623e8d928f17112cb6384488ee7004c01080d88ebf0904a5e475dacce151cb44475b8a8e171a396d15907d644e2383d37322351bee1ab835d24951b361aa90c68d8b0d7c91246a58d7a512234ac75f099110963f385c087f30994a8a43cf88960f3c22443d38f222084a59438b8e823b721b3c6270d761b121a0c6bb2b1a3892107c3671f450826357856504b61d7405181e882070c4c31382bb100a1d3c3ad80979f460744178406d81c60c2c4bc83d300da040c04b8a150412038c181869507f2109418b80df041e15b42e584d30df24f04a0886cd0df60d0455783951e310d0635984d328224f0423b80e3060607b42fe8f190e0e040443d814b10261e8458a420f87a6025c081806d01c60c0c1048a1507f2109406f83170d2a16942d1859b11161b3437d86b30e5a0e3c1a08aaf10ca2aa455584bd0bfa13fc3138653041e55ec3528ab3156a1e3c1ea838a8e5b038c50a888b0412025c18186950d5e134c9e0827d0eba29a40518017003e008c0f48f5f085a05ba1a0c31701be1bec366859b071e1cb43b9887d10ee0d0443947738b4a168c2cd84ff0872055c30d8f5f07aa12c48a88b31160a2c541a0c4bd06811cb62fe86b3062e1cb425e820f162e0d04583472d96062c4c59984bb06811bee3668abd161e2c7c0f68a450302510c5a6843902ae186c5a38a252e591b3655d8b0d163a07b43e582bb030210e4a218b4a884b1b3457d43f98b161092107c33d041e56021e9c06d0412038c2cd89e513d627f44ff89f3062e12f44f68303068227ba036c0e306060f4c1fc86fb0e5a166c5cf86b3062a189c3e781610c4e0c5445888b500da2eca396c6fb07f2038c18183d317762ebc313816105762ddc17046fb87f20f4c071830317322fdc5d68bb902c20aec32989110dd24d845d643f9812e038c08183d3142a0fe42ff81410bfa1c1c2e586fa8e0f134ca0893c12f091bee04b80e30606082450a84248df3004c100801b010a08f22ffc3030bfd1a56162801f114d17fe69b894b1ac90fe6071830307a60fe40a085ff097a1a540b08d348d2b03dc6b145ff83e2341c69e8d690bef01e42abc1610ca60aec0b889110dd10fe60a08dd11ab20fe46c043d381c60c0c104859b07a6285c5028a19141a281c504831723890f4e071830304120f4c2cd8914884b169413e875d14d2256ca7c823c87a707ac5278aa1150a298c538831701ce12f40b0818106cb0aec0ee87592b59059621c8cf68207038c081816516ae2cdc57b84bd062e0c0c5ac8ab70b362c6458483418ca61acc31382bb0fa61d4cad6420fae0e523a0b2c103178a038c1078165020636c410483031ab6252c698420f820605941078db106822e5418b8ba917a2232c467859b24390d060818165041e28fc6d886b303e20d040a085fd2c2e0f341b28d4707a60e2c3c6878b0dda4e6433d80fd02f50f4e1e5844a86830f3469c420f81c62fc46e584bd0282354c0b080f7060635ea0b2c10301c6082454c8a5f06061092081c103041e05941a08cc7155e1adc50187c10fee3edc3138aa886830e7c37c4165841e2af45af8afd167a1cb418b80df112e226c2cd8b0f0d76280c3de8789071a1f043fb937b096e189c05f87cd0c7e14942ab85f70bfe1c1c1a0835b265a02cc058800b29d205943b9420f841227c2081c1f3041e1a5435d86fb02060e64b298bbc8207331c0818ba101c207cc64887bd0f121aec3e087f70bfa56045d286230f4611ec5d183d3174d1bee107872d0df64ab2396c3991b1d1bee34a86bb2dfe083a34ac20f1b720e7c4838bc887a70f2c1c5420f8412083c5408cc71415083e1048a171542083c0a0872c8717166c1c6838b06760dac1e945c980ae084a26fd3f11405025e071830b012d0da60b190932b0109ce24585c8812f0824071859b06060c34139809709be0da418a86270d2a2ae458d8b5d0576194c359879c8d2b0a9436644df89be34cc0f886b9054a2e1c66b8ce7028206042fe961719be331c670843919ba122c37d93b689bf166c18a862709be1a545fa8bb70d661f3e15d86532e6e1d1c3a487530f9e0754178469583e205044a58d7f0d661a5408185fd1ada35dcb0b84391ae1252e0a081611295137e0b0862703e2166c35c82a512c22e6c8c5810309be2e3c21c8b9492c30a941e6816119e205044a5c2bb030203dcb9b869f06cf3f543a3409786ce025c4a58d54812f2584152809692c305846778b991a3e0aec0a095ad01ee1d54351940a84e7166c52c827313f627b44f289ef13fe1ae418a86270576194c3ced5ad0eaa1d4c3a487d303b23e8a139c59b14b21e745308a0714ca1ae40f58961028217f452f961714b610e4139479d8b361e72212ca9b14da284c2128a4a8f3b058452c862714e6281450c8a091f6e0aec3ce4a73879a07ac0b08c6b14e529661b38a9d14c6285c5388aa103d6050415d86530d6a53c468b950b041e2a2c21c8a8e8b7f16fca5948a7858a00644534a538932519a51fc0e101be341251cc07909a23f7240fc161268a02fc10587fd103e08f250ac0e30616) (q (ReplayFast.packedGroup 6 0x22c4fe9327043e13b4163843f02ae43424fec07d00f627f42fe89fe979b01f403d89f097733fe47f683531fdd2ece7f482cf203103be8fb85a72c3a12fc0778bad052a2e9c358864b05cd2eb610f974b01e207a414b82fb1c152e9e17e9542974b43a4168919e8e6f169c9a38737052927062f582c6937f26fc4e0860113c526fe30285fd137d03be00b80ef043e4d1a2f6c3cd16e917a62f685e90d6118c631886b10bda10da5d1c3e7235d2e861f591d29737366c2fe8d98973312fc2d385e123ee2e4632693c4971b09ecb0145e38a324cba15ac32f0afe03bc14b42b1a3ee169c2e983a70bc609fc25f85af09a21b4c19782b10116088c11d82e5052a4f3413b8e0b10160214183869705fa00ac02287dd0d62138428084e50c6a10e421582b3056a477c8e391b72d56476215ac26b1f790ace86690d9218a5aac86b42b18b4e174c8fb84bf09a21b4c19785e304fe16bc15a82b1015e00dc135872725de5b24159472784d6387411990528da7169c00b801f01de0a5c2bf80a7049e07a40b7842d086611bc358868727721f72158c4bf0bc6169c2e983a709a20ad48fb827f0562005c00f80ef1f2e0a5c86c857f014e43340f4816f087210b4a3590d708de5aac86242b18b5e1c9c19786d305611c9e12e827b21ba3f342848b8c8da70c14183963321ba3f342848b8d04be42943ee851906c24312158c5af1c160ac4b5690dd1f9a429428487268563382c2d782b10da51c9e12f8b8c8da748ec83092c904be1b4a158ce0b0b5e08cc5c89017209a02642ac825f048e1c9c1584b918a12382c2d78b8d04be4294b1980d5037a00448878883059a487a15ad1f704fe16bc8f18ffd056a4244b568361236d1cde0778258856b478c7fe91df046e03f415a87370eda1e5c1b091b728d60ffc99d83e323b243dc0918763238e2a3e28c8a8f265d1b4e28a8b8c8567262c15987390da52e3601882311f792e260f581ed13e1178e8fb85a704fe12fc2e983a717120a5414b806101de0cbc5c68b910d16178430c82e51732087a2f0c5e30bc21ac25ccc4ed1727186421f861e97232e349429269242e2e4c5c89256972b088c0454b93a33a1424ae796ad066a40a485a8fb9046a0994a0d4b9186c240a45c7c23b01152e265c48b8d8a2e1464942925706c20d4c814942d24c12e262d385d30ac209dc1d387dd060e2e2412c8439001e005ca7c834b265e233a5c4cb890d1e13449be4b89861e2e1c5c490b502ae2e34a3591f6971b4a0489181a515322efa5c4c68b23ed2e1e18685a701ae3e5c57983a701b52e0e0f680b703552e0632f830096f71adc24286050ca650dc2634b7981ce50fa2eec5a1041a17725bbc58d0ba918ae316862b09fd2d7e0f8954696b701f483b4b598d7a07d41d184ce96af46fc8c04b53869229345a8c5330d612d3e8f98a4d05312d361f283f126012a6e54d94052e4d1e9e009801b010d1d6e35c875a884f167435c85470b8e1f943f587a7084d2c3658691529697451496c83f32551109e3bd8426969317941ec4b47a49a49b41f99118968b151c3214a9b95364b225a1c4f118dd2d06276806295332a64928928107ee447259ec4e109d6164259dc04b06652ce62ae8590841f07240e3820e966f1aa42e7475d8d720e743ae44cb88ee132a599d4bd297e2cc63bd873482cf059c07c4b1984622bf258ac55304da578a586d13506a6450a585d27d24b60d4c9284b09a16209949094a93853e511250cc2d71525283628a8a18837f06fc5064b058b42523a0b5c63102d52bf6287935e94631984518449f8cba127a57dc5372ead1fb61d087ec95e701040888af28f3b1e74b334af79eae1bea57ac8a718612bcea3480d895c704442ea4acb802200640444a93a2fe2a1490a826521652a265448a9321a609948e74ac99926326c1cb8c9c952f480454b4ab5956a4c4c1c88d8a9577004c00d8088956b4c4c6d74ab1808a5792557c5192b9d2a9e29794ba954b12343b2c7b50ec92a6e98083ed22cd281e9d88a148e0f281c38393f494e729cc7374a999532448c1f8911295330fd41f99256952f4654937822923d12a562e5811a95272a249194a8f801e0cba51fc559284207f234ac6bd0d2927ee51f89fa951b0ffc9984a899512099ca3b4a89a11209a48c34a85a2fe099c90a4a73986e0e5c6174a7183e63172536d71518d129967e283531f91298e1b0835525c5297ea06832e94b70fc41f2905894b3420487281a5232d292e28c8c68948b015c9ee4a3f845656147f24a258a22478a50cc50d0a0e478250bc5090a1e14549634a158a620872509ca131fae3f6c1f58fe29427284c1fb83ed20b1284e81f83ef206d28360238407283d27ee113902513f63fa2113c227286245b2113c235044e47aa503ca0727e9282688b911d22265aac88d4a0787de0fdc9274a058022596a4fdc23504523ffa410d0271fd2099c8054359904249341ac901a904320841ac835120392086410902086b30d641af924a93e749c41339210922b24544bcd02124de25861b0924c922b24541ae836320352456812835f24a524460318118919f233c812901d06a6406a467d59b06b60d8492548cb93320e744ce48b5872630ba458c4a109a5229e2a6854b1b691b16362900d20260d7480846c5a4460d8c362489b851a0bba2f8d08506aa421a09cc5f10271) (ReplayFast.packedGroup 6 0x4fec2e74a4581fa02f24f7c50f2c622bf23ebc01f001e054a35fd33d1f6517362d090ec83930724b1a45818aaa16021bdcbbf1b3612246ca412182423aea0fdc1fb1489048625f812106f603e42e68f5b2d5e0d8c71045cd81f2048425f835706f70ea47c2412182420dec79f804913dd0dee1bd8ce51c410dee09084bf0b9a3372090cc6f1cae0484710837b1e7e02e4ae882d31f550dee72b8037179e145498c87150ed24d741f1837b1f5659f47c983ed01710dee1fb83eb16fa3a2a090c1211ee63304260837b06fa138c9ad4121991a3eac2898e57024208c4787412181260c7c3eb8037179e07e498c870d0d7e048405c4c8d991a3d6c1ad80f8991b3234660cce51e7d323628d8df28faf130c02880530fad2f3e5e78cc11d1e3232672c36101f1337670380f8991b3234660ceef04be3c3a646cfab05a609747458f0f04d6395c04f80472c412f3e7d3826d1e1d04860918121179d31be07c82331e1d2f3e79296a11f2527be35785e30b9d27b64f682bb13dd176609183ef0bb20f1a5b5cb6b22620fac8954b6b87ee0fb494d4b35875601cc1d64a37ac824c6234fcacf02822daa04bc2bb0c4e194c04b8a36841f0aec10740978e8a1d4404b438b857656b40a5838b0ea91a6624481ef2a19182e33b869d0b8109ce309860b09fd07567e08fcd059e3eea0ccd3fb0ba506161c784bb0d32073c0ea84b9097a1a7c0c285f5197e06646e08c77166a31bc5e784d304e61a346e34c6f897a066425c8cbf0976370421e8439030a0e3ca34861a833306641c78cc0833332fc0c284952bd2066421e8c8d2cd231ba0ccccbf092e125466e4195833206525edc04117b5338621c861a99bf0d8c8aa4c6f99be31bc7a04cdf86ba0d8c7064273891653ac1394cdd8c360612646cc8d06ba0d5c7974195832a00a266dd5cf0235335e32e84749923066ca464185897a12dc0c28d888ccb0f2c24d906a830b12ec3328c91087e335c66d81851b21336e1c78ba5097636920c2c6050309335e3328cd6992319940c284bb1922335c24b84951b4636942fd8d9099af12e425d8d9c8ccb0e3c3328ba519a712f425c8d868ccb199421e8185199318043028db88ccb324421e8439030a12e46c9849717351986330866509fd33062698cbf897a12dc6c44cb78cba1a42648c38f09a532367ae83511e8131e6025933098ef12f425c84b71b8a10e46de4c6f86be388a635c42907fa117c81884f307b1319e022963898c7012405080d29807300c7534c61849206943c187b7091d31761698e3298b70b4c75c4c559d222fc61698ec086f339445f88e451bf213b4af84099897a12e404c855906f1314e275859297ab0e945ea8be6985700640aa4c07825a0562601ce1d1df53006271939497f3181499b4249897a12e41244bf19ca238bc97b8e4497d7101c9f74be9880e59525f3c4b9096e59aa5f2c2d31cd90f0625c84bb0bb20f025f1ce7517bf0b4c7534bdd897212ec2ec83e717ba3b8c1e04bdd897212dc33a83e709192f6e05080288f2b12e425d83eb0bb21e543dd4bb9825e3eca3cad43d07810e9625e84b90aa60dc2124c09306e506160c282491e9106160c28bb91d2e01142f18fb5265e13842808fb11d8a0d5c2d9803b1eca017caf784291f3a1e5436483a504da3c5a3cacbd707c60cca1d2c4bd096e1c4c3ca9319074a088c07a808697b306942474bd7897212ec09183c297ab1db43d94bb984923d245dc8b3a97a304bc0144bb98492105c7a44339882e0ce20c2c1851c5509261ae8fb0830b0d8c7d840958f36025412481850d7d2ece2a98376975b1454b2b4ba5892e134a5ccc587291128fe1d385d293ff03b49a389fd80d227fa369c0830ba519168c6826b04be429215ac0112ca10ac6009802101a903be987822080e712fc2d7827f0b4e2e6415891f70ba60e9c039822305ca4f3451f82b506160c14b0e89c1069a191426886d31c160a5c0f089fd01dd2e1e27a84e70b2d28265d282d3059e44924fed6ad26760712077c0ef037a4342393d221244a0d6c80646459c5253e47058294856b169c2e984d10b4e174c8fb83a72c6601cc17293cd04462e64158827f097e16bc15a830304ee0a5411d89c113f90ad62d385d323ee0e9cb198a3f00e60b949e6822317320ac413f84bf0b5e5874188834d056a17ac17a82f9052a1ac411d8635087251ac07742b58b4e47dc2e982b5147e01cc188869705ca4f34b0e834d097e1b4c1d3963317320ac413f85af175a19143ee8ba709ca1ac431a84390856055c77e8f0106a62e1c5d282d30e4e2822322c22304fe0a5411d8644975b146499d95cf21a12e1e84282cf216d28fe2d3807305ca4f3411191f717320ac413f84bf0b5e0c1c187830d0d1e16145c389c10da61cdc705823b13fb27fc322c0ef0be34cec86840ef919e03bc0ffcbb920121912077c5132d1a436a039c5a723ee12fc0398307061a1a3c34385850da61ac439b8535175901ce25f85a701de0c0c8fb8277052a27042e9829701e227fc2c5827b0616097415a83a717320ac413f85af011627f40398fcf176640b419a850521b607fa039c08b21a20cd40ab88cf00e628ac2fe843f145101ce07e80730be2144c7de49ff8a6e0d320ffc5051fd63fc47f78fe703fe176c18f8525147d27f604580f113fa0b9c10f84ed058e10fc0ab8fce93fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc344d386b50fd9372e039937d13360e3c6e5830312da0c34a9489a69b9723ac59fc917040e55524eccde31bca276427384f50b262cd4a1549d99bc60c346f2827709f2009c2738323002a0ca463785a700e65074995815303c254041728619047610842e989bf071e376c6e58b3f111e25a4b7789d89bcb267c2d38b350ba1378e6f18de5061a269a6f3c2bb11b6009c00a889d02a605840a080f72221379627c8027002a245c45d82ab016e0b248539081059a054c8344de39bc6245c4c488bb055603841cd859d275d378e35a830312da262445d89530626060432984bd01c216740f68027003a008c00a82e519e24f244d14dcb8606372a6f0cde1090612244e34de191a211ec4644dcb9b9622dc45780971bbf0b9446b4dcb891225f44af809705ca2752460cdcb1181376e86c905d01fa4a026eac1bd0841342e0a586051a15372e432801d06460054418808500f2372c6ea903907da3f726eac3e907ca3f5a6e5c32306523f6c82b83f3206d2d2e191832506524aac95483e922650ede19183250652265c4c48993076e0cf45a54d99832254026bac35b2555322ea6c9493297926a607089a8989305844ab4c458baa2dcc2e74b6789c213b45be4b638bfa1912342c6850d6107e64fe81f88f77145c6e541f983f2017c7ab829901da022a39cc5e907bd07e60fc808a8e170f8c22546bf8d0e58720fcc1f905cd151614f8b628a670c0c12d4501999a333c645809718f50ee60f7847d27fd0dde62f8bff054632720fcc7391bb607e428083b906ed147e24481ef28d90dde02f8f572d5e0ddc3588111021e147c61b805f0112010c1bb96af00d614cc1868303061609f46e985430b1e13849dc97392bde07a421d84671bb914ce6058abf2cf22fea28fc43d2cd114061bb87391bb6044402f8f572d5e097435883b905ae1a1c2ca43b9aae20ddc02f8f572d5e0b0435843778a6618bcaf742c18ad20bf412d41f99bb6044457d805f1ae60ee416081f906ee35d21dcc25d04d609841378d912ae255848b5822d23110dde02f834d09d655c41bf42c1805602220fccafb1bb61ce41608d7b03f2147ca5d42c180be55e20fcc1111ae6024c087805f01ea5abc05e86d90ed607e41608377044a145419683e30c9a482c1fb86bf22050dde02f81111ae60b047ab96af06ee1eec9ae8d910a0228942b086490d621a042c743778d9e193487983f723c50b0611682330a0e0b0419641f9812603d405e86d90ed61b443cd854503f208b411982c18d9e193487083f722f907e63b6879b01260c7c5b381f9044a14548f3855927ae1c2c1bb82e905820ee48f6881d240915169ae85450a2a2d9e8c4906322f11ce66ed805f1eae03d457d96af0b5e0e9c6cc9669069a50b4ae785cf0d620224343802b0086587412e830b0c9a10ec21484b30e7237545918d9b177e1ddc6ca4739856e1ce43878ddf164631145b387771891377e8778e15153537766188c3d22a22d926b9cddd044a35ca6eed095046641f26edcddb154e174a234c4690841376e02f86cf15f659a41a6843b09c213b419b8acb087a19341648ddb240235ec1ae8efc9bb73c649e78e6e9bab2a6c11690fc998328246604dd38ab615743584dd182c2560a6e7c48518793736270961882ef05dcb514dcba7b213fc2b082969b935e240a58ab89b8f156c2b094609b7f1d0c6df4dc589c658426e1cba70d6137063148163269652026dfc57f0529285e3ec84d6941b285c50691b50a0646ca6dec3a32a51306e9138ac69453306c1528a289b3314cc317834e9b233644116823322f536468f08225241135ae2b08d6a9afb09dcab04d7b9af645c411691b29af708cc11291f49aeb35d4119822523fd35d68e1822d22e935ce116908c9ae303a41bf4d6f81c6174a6b6c5a700d935ae705825501460a626b4c0ed053101be03783329acf547c5ac44cd83de11f42664d5b8ac209e475f4d558186173a6a6cd4d143601f44f44d4d80f601e455f4d49a4920b3489146399a920b3431c91229a93492413692a4998333048db413988be04e26a3d62b2ce1351694390b504d2485a687c5471a1d350e15d951b2b4253fa6a0d663265e003400795ff069934fe22f83de9a7b18945a24d3b82c2586cb9b4d3981a22a22697c4e309e6187a693c00f008251c2692c3f126b9059e0b385e09a3f130ca604d19885618d268bc4e50b1d34560c082ec9a270f94688c51526b92f460218bd09a1f1af41ce93a28f5f0c540b0870288bb13343d7845c9a1b0eac2e94d09853a037c0834d0785a24672682c59b01c60a12681c687166d33e627084ed0c3d06be12980a3035d33de152859f0d7a2d641d1968899931af45ac83a327512bde0f694948f531ea426984a3061652b467b94690386593c18282e7022e03a41298b9b19f201b432285d3193a327c64a8adb0b2a5c723d4c4d3087a0b94565864d09460f6c55d957129ba0c2ca56946900d612fc0dd81c3060a4fac1628253011200543d485950ba63d7c0418af6973733245cd4cf9a16a485c8ce912304ca32540a38ada99ef07042694cf190f621e40144cef8abe0e023d4c5d51432325c64e8adb18e21ea46494ceba59e07a2673c4f709d2165a672c2031432244a66ecc8d11153306504928b059a44fa512c5071449323627b84e90b1d31be27a84e70b1d2f3e2d386b096fb) (ReplayFast.packedGroup 6 0xc8c194842108ee0a9c057827528c21ab445d8325065258140af8163086e264a15ec27528c10a9e18c80ed057a0a9c14c4319857a03b427e8298857b007400a85bd2702022415e80ed002a1abc188934305ea139c27c8323064a0b9430c82bf99823c041a98efc857b16f4076829309de38a49c04245835202d40768027004613d41918015064e0ca41868de3060e0964a308245057a2cfc24d84750d1a056cb708a190f961c1c48e42bd860e008c27a830d04b2518435780ed293e009c277819d03d25d2c153c23b0b7a4e02122c307004613d4186825928ba139c2c941ab892e2cfa0d4c0b501da13e4273802309ea0c8c194830f0352366418595a509fa0c1417282590c325174a3089bb01c610844df8df2835303b401184ef0616569471481c3270102d612281a903561bdc45d830b016a0a9c46f830f05ca24dc4998097060a243a153c4e7002a0a9c01184f5057a0c2412c83af0b2603541b242bd854e211423b899f13364d444d342a7908a1294185891718de267c15389bd134d0a9e15584d113120e6c93840b589f2139c05a84a3094a187c637830b122e081c4cf89a7131e15d430291e4816b211423b80b5040e0c2c27c84e709ea13bc48d892f125203842ce82ad073607d49d6968b0f8608d4a2c40b5838600742778223043e139c27c80270592211423b84f506320c9419383af0616164c48b8989133e266c15380e1073616740fa86bd1f025a2c84491f9234647048bb91cf0a8202d404982bf057a154c0fd46f7908a01cc37b8721117e2344450839910ca5bbc6ef472189ce13d418789728def00742778223043e4fb44fd41ab835206ac12243659512266c9ce899e835706ac18788ae835706ac457890b09ce008c27a81c3060a09642cb8a1883570c2c45741a9848a211423b8325065207b439081ab06060d943f6896912aa253c25e80e102820c4c0c0865303521bdc37f86cb1022057c0b193df12b2259431784368fdb0d940d58303108a009c27c82cb033e1fb44db8985097a379a3f6c96d03da11dca984365908a0d94070887c86cb06ac42289530fda0c0c1b2818110ed1fb625e887c86cb0c0c18a81ed113a21dc1b284f909ce13d427783250652057c0b48881086e18bc04b88948357245c3f681aa907b221464888768fdb139c27a88f68357211405b819f00460054068847709ce13d42c881ab055642cc2ba89a6835702dc0cf8327065226c44b181ab1392324418841ab862a038425e81ed030606ac37b86cb02c22242390c245061a067c011801501a21c843f684e7004613d418382590b262862390c8450e421fb427c84e709ea13bc48d892f12520e6c41e82e51216410cb77907e907b24bc46f82ad033e008c00a847709ea0c1c3478259107a37a41d78d39122d1bf637e8e36907b07b427c84e709ea13bc49489ad12fa274405b80e107360604a3a47ed8d1e47da3d7c7af12a51c864228073061a245c4cf80b7092e07b423b82ab132e26240c180e1073651d2338c6bb098d0916122883d0fda1c8442e86270ce201cc42a86bb109212f427c8027064a0c9c1878b3f1062214423e96b1060e210415d957b251a0e1c94847ed90c21c8442e867100e6215427c802709ce0c9c19487ed19220c144288de110620b2430c81ef0bfa0b648ef82cd253d1fb641e809710811c86172883527da13f44fd46718fda217442c88490726167425e883d0c4e0c542a386b9003a0c8c00a8325064e0ca40428a01017e1c843f987cd0c9e19c42368861060e214432a88408fdb216442483250fda277421e82e5109a4fb44168835067a01f42a5904493bb212c42c8849072621541d889dd090e11e44188d9910a127761918325256e4b4c1a992f48fdb00741918015064a10fc17283b1010e3ba2122c7ed061e09124eacdcb13aa1af44ee4dcb8d721aec4e84d45840e07fa159c09710e5091612282e505660c8c19484f909ce18642108d451377139c01184f5060a0c2c0de82591375351627384f512e70c2c47bc59723ed091600e84f509de09141858972848b0c2c4d3899f1b32091427384f50b220ab447b89bd8aea245a47bc3270652499c93c931724fd091627384f50b220c9c19488ff120623dc46f82450aea499c93c844f24fd26ee2c886399432245a159c2b30616007427a84ef0c7225ce1828dca8c730acc00e84ef043e0c2c01184e709ea0c3c2c889730566366427c80270c3e0c1412c82cb052a18e44de81bd1a8a245a4b9c5f505660c2c6cc8027004613d41918015064a0ca4182815909fa0964ad28737052a07943568437137a2a644b989bb12ae350c4dc49bd9bca030a159c30b1b320c3c17282b28c7337cc1918329137a43bc9628639126e11fc49049bd923a0aac4de4df386460c9c1948a9924d24a0493d844f13750ace27c84e70c2e008c27a8323002a0c9c19480d50b2e263c4cb89a71346245c23f85fb260e0acc13792808fdb008c00a80d30fd937be47b847d11f537ae4a7887713020f344c24de987320e8c4d84de5854e09126f1c02309ea1aa432f8259052d376e18685929b97087c39b4b3f864e0ca483549d98ca6147a3f6c7ed0ada139c27a8989117627642cb8c6f134e0c0c039896d1336194c1cc851e93b322ec4ec88eb061a2cfa3f6c9d9117623ac59f898913b222ec6e5899f0b3a23ac15681ed01c2)) (q (ReplayFast.packedGroup 6 0x263c34689530612058445d81eb028612040c1944d02e90e1624080791fb90b6e013801502aa23020adc9a705b6056c23f868c85b719c427c84e705b2185c1c2815b134617ec31f872108ae262437b83870d6612f433c880705b61f32390cfa909a23e3a37bc32525be134496b463f82b6268c2fd86b30c7e262425e80bf064e0ca44be87ed10b232444e386510cf2201c37b85a10e4119c6328868c8c7f268c1c2815b0f5e121433887bf0fde1f043fb863f0d7619e434d96248f5f18fc0ad8385017e268c1938329130a32444e684790ce21f043fb88408c7f268c31f815a8d1b02fc193832912da32444cb4541862e15021c2c2d9070a263a31cc325065218e41f883eb25b118e6192832925b60f9496f43858c721a340c289a3134e265c35985fb0ca2254c4c483150c4e0e14a5c468d89f2139c16c861713460c8c193868d0c7e4ad2346c4f909ce0b6430b83270d1a0c941a892d08d1b268c31fc5fb134d18e605f8327065232444b64457864e4ba426892ea817f268c05f809712a502fe4d380bf06524ae445d80bf167e11dc0d589a302b6266c35d81ef27ee1efc9cc8c86863312dc3d7415b85b2263a05fc3131346056c4cb84b90caa115c05f889505b2263c2408845131e067c013801d004600540428cf102aa050c51c40bf874e267c35c83190a8e254c31386c7017d126e35c885088af056c2698997030e195422b899f131202d449d80e7061a1a3c48b824105e61d5c3998d050ba11256219863488af056ca3488bb132e268c05a86b9030e195425c8313004e00740118015063224ec6788953131207ac9b3415b932e266c16c8457131e268c16c84f9004e139c191801506520c3c255861d02b6558a22bc479131d0b6e313895285b3268c16d868d05b20e3c2e496ef12a50b6616c845706460c945bb8d6f0df5115e16d868d05b218e443d8027003a008c00a8457125a33c222bc6bb096e126c1918325064e0ca43e087bd0dda3ba4035863f110a21cc24a889110fa0c542a3859d25e64b9c22b87cc8c7f37444a9463986520b6c34686bb05b2009c1918015071e4bc431c88050f821fdc31f85f508420c3c0a94805925a276c4164639a5e20b6427c8027003a008c27a832309de005419480b504420c34187825705ce054c11e842102224f1431c463f8c7e190431388108e9f07ccb5d42db85b610e44c9468d85b221644af8889109221544ea89d10d1a1d3c468880510cb1bc43fe8b44900b22240f5895f02c246923a7c95f0936271c25c87ed10b20c244be8655057620143a7973690ab21940f5885490cb26b40b0849b138e12e43f688650e8a56441059409128a039c3658183030e22a446848658dd205d40a08855861e2342424c88912be058424d89c710aa07c442486e926c1212642a884909721fb43658865030e22a6184897c912b0c3c45d487b87220e744d8486d9ada173a432c8d10fda21540c188490d95126e24d8b3e8dd701e48aa44cb819e4e0216dc5c905b20c3c16c886510da0b6c0f588ba85b718940b18015004e054c26580b5004613d412b8323065205d437486eb0de21e9439f87fd2b6e21ec21085f50c82245c19182db112a0d4c88448958646097c1a9911290f712844cd44cb86460ca435d81f32f5a05d42fa86ed08421f04265486d828222ea432c30d05b120c60f581f110610b6616c89a690bb0c2c0a9483d860a054a3d5c1f519911bde19383290f9a572432886f685b31eac18b84f909ce13d427782d9112a12543598fb70fe621744448439110212ec43687cd2b9220f242ec4951f6e1fcc3598317096e331c432885d110a19443e6886d8b4221f216cc86d11760c2c16c486d89f2139c30c8015004e067c0a982d906460ca421084770eee05040f5886d0d6617f41e6961712be10e44ac486d92ca54bc1818980907b194441e47ab90da0b6405a886f0bfa1acc43d894508722504ac087fd0f565b5449e487b816a331c18588aa90db02d44a344958c4e21ca16cc4f909ce186401384f5064613bc00a832910f6054c21088af10da410c4548cc703d6050449482d9092a2482457c87b004613d405a825709ce00542cb80d9143121ee273802309ea02d412b84f90c3213bc182887b170e2864821890f012e242a43dc3230652070c6ea48778b42322242ec49d1b312166313895e90a3151c9a6484981c226b241ec327065220f2420c6bb0c7e189c4b448118a8e258a3f6c3170e4302d44a246f7938e32444be45338a6609f2346c59d13591726013801d0046005467845bd83c61ac22a0c0b5127d13f628a9498871323d419e88ee86cb145498c43198b3a2622153c52d0b9109162b68a8483530c9c1948cd6816b02d40d48245054d0ace2d38a3e854f0054153801d09de0acc172821f2a4209d4044938085670054013815309f20a9c18182cb09ce0c8c19283290c320acc4d988d713c6260444a8313030207ac0a08965057654c40b0912708ee108425e84f909ce186419389bf229e0e2482f42b3802a009c0a982a706060c641b289bf09f2139c30c83031bd613e40138303059613f4159889c89fb06040f5814122620aec4ab89690ca61acc685431990f613e42738619002a009c0a983230652108423b82a706060c649c0806b06ca05046f5817b03021bac9cc953486cb22dc46d8097115d0c6600a802702a6) (q (ReplayFast.packedGroup 6 0x5600a87ba917700545b348b7802a2f42139c01504e522be00a8bda8cc3005433048ab802a2df20cac0150329066600a819891530054a6a48a1802a5342315c0150c55227600a8b988eeb00543ba4895802a535a3d0c0150f41224600a8f5e91130054ad74887802a4e22442c01527b1220600a94e290ff0054a07487d802a4fea43dc01527b521ce00a93aa90df00549cf465b802a196a40bc015102d05b600a816c8c4300543104029802a00a227fc01509fd1c6ebbc871a90d321a412f909e90d3461c130908890af215c98f4861a0ce0b4c852436d86da424242cc26b04da430a42bc26b04da437a42acd07231d214610089fb04462aea426c4fb09d2193430c484b840a0804169916e89eb1aa42e9419b89ea09740cd838f061e339c2ea48498d7234f2422c03f1759177615085dc824f049c29f4365807e0d92420c5111a4920d628a8a2490631054af4482d897e2f3a408d1290205120604f8480900f06147404805830a3c1a3f6c1851e6d1f260c28e168f6306147c347af830a3e0a3d2c1851da91c860c28f1e8e07061477546f7830a3aca365c1851c991a360c28f8a8cff06147b4467d830a3dfa33cc1851ea114fe2b2853e8c7307ac84745c9a3963cd22a0c5e528a108ae35d9588844f08ac11345318a62256a0cdc4f5061e08040cd8541022227ea2a0c25d19ce080c27cc9f32329066e27a825d061e080c0cd44f58616244a277c2cd248513260c394ee894b00940098152876f129424483b6894b231c23d88cc876f120c4e243af8c9e19443298f7712ed090e178824305e50e6e2748013265d0e6601c95dc863324c404b890c85bb0604685424384860b72081c9390402080ca90810285d71af41c34169840227ea081c103127205a426483ae820724e408183192f660e6c17583990992215a18cc103094a24e418c97b3106620ec172882b2dde216a18cc103094a24e410282010406571499582930d520784180831911fa239c47182bb24820edc185830d113e54a448044e78b22286218cc20101ea0c6411e42eb8402080c99589ae820705a449c89ab094a23e426489cf0b3a12f4102820104065eccae2829310a60e6c35480dd03c20c044ae897b062a0b9444389d303e21ae408182bb24320bac69d44c98402080c99544a592720804101932b12725ecc25284c90736215c1cc89ae8993080454b44a592725ecc0b48201139e2a5c1cdc16907361294429439b82d20e8c1cd89aa894b0e5c423445b89f613a45c941699272080410197b3265605a4aa084a5191a070c22bc88b19c905a649c8201004236fc49c97b30402080c99581692a810ede15580c282d324e4bd995c50402080c995829301ba0edc0f086a908ee08141018301004a006c0108013130e22e44b58843133a254425e818103da05a44c8843d1342126c6784169840a080c180896b0626263427d8025084605a49f0870308ea1ec422d8994876f166c00d8201002610e404289fb047a23cc47688332846238a1c6c2cd034d0e168cd82d322410ca6217834e864f1ad42ba86768337339c50c401d83360072192c67f0d2619f2191c33d0f121e941c686a12d6d0c66009801b01090b6e32386b083570284a3d41a98b96178205fd273016b44641699194804f18b429c4023808a021a00ec205040619a418040158b9206a405f801503e6599c3e486bd003a075c0e88318803b07cc0d496bb027a528c035802309f2009c19282c90c9a434200ac1ab002a02d4011801d06460c9417280891a8a23ea0d5c015004600740d58015004e008c21f8159087a134416d83b7131d0b6e05a825d064e0ca46488d99167e0c420d4c0bf0726262205ac0b508ae06a20d5c4c90351055635e874e816b115c05a891706160054011843f004e0564268843d09f2139c27a84ef0652055416d838510fe22040a58edf110a06ac30f915111390e16011843d071e20c40a083850a8226e4624884b097605d403c89a90dde3f74a7e905e870b0504011843d0c7206ac33c89c3070a213233cc3291dbe265a31cc4f909ce0c8c194861f1426454431c415589a2008c21f898f002a008c21f802702b210f427c84e706460ca41db81ab2a02187c0f08a1315360d6c0aa40b5816a266a22bc457004513261728088816b008c05a82e5220219e426488de8cf3008c172830b061a132445089030eee21a231cc07910c102fe01182e5017e0074277821f0993007400a808913f50e26802900706a6400a0d4c323064a3ba205fc639003a13bc10f88ff11ca02fc41a81a9072a23ba0d4c02310d205845af81f10dda1f040d488fb087a23d41c48dc0835313149e884c9120611dc1878b3f1bde228205fd40911c20c9400e8323002a022405f83a71dd102fe434816111de039c2d084bd062a008c47d958303e60e4463293d10dd21bb447a89030d961f0421d830f02fa132447881a9017d18fe2d08c648c7318e400e84ef043e0c8c192863f281219c4475807d10de08344394671aec63b9c1ad91f08c7f224403e88fe8c7318fc31c88688c7f01f403c88348c7301ec416448184ea2e9a22bc2e5003a00540444155804610fc013801514ba04640aa84d10c722d2a1c3c0e1073250cc50142d9816e090484c415b86c248a205fc0bf08f2121c46440bf91a212044e34023804e0074011801519e2056c05f82d912da) (ReplayFast.packedGroup 6 0x7d406f82a50d7a167c9da8c8b0e6a1cbc3e286e30fc21334084953b0b8e00b4281962e8293007404a800b0f56040a010c0950016015c058945b003a040c15286bd0b3e008439a87eb276a54ec2e385030f56160499a95ec8163040c4da830d061e0c1c48c88bd15ee25ba04ac05700160074081884710be0c3c1868307105e20dc41f81ef053e0904a5e87350f8a599a02bc00b003a02540818057105e1e443e187e70ff220dc1819529107d0256005801d0206167c15281f50d4a02542ba856d0206122476680af01be0a943dd806b03ea1af43c893910402222c46b40958aea040c152859f01be1af4058814928c6040c15280df0b3e07d40a48735050e4ed42b785730aea1af425b820102d21e4c3728109020e01ac1178051012a08f441241699d920d6c08182a503ea0baa04ac75902060c5c0fb802d045e351caee86530da21f4404a8242829315bc2ba81f50f8a1b8c3bd95ab0212041c016945b01264d52058c8bd06162462010c7c516b10076058800b003a16bc27484f70406008418585910562244c1d68a88804316bc01082c319b900862d784e9004213dc101801301a2139c45240b1820602c406f800b054a007413f85af0b5a0c3c1868307119a22f445288b3097e132412088c716664ed432e849706d61cd4358846d0ef610ac99488c281630074005882f00ae0c3c42f405782060c2c18288c9106d0076081827f001616bc2d68021003603cc00e8057108e214c41f80e70162052442f810310760aec04b95ad10b61d5c17287330f8e20ca0a4c30d106d02c60c084bf0206167c14f8a930482217c59994bd06d61cc439787530fc20bcc349864f0caa1714427856d092e11b435886910856150202bc00b003a015c48981ed0206037c152859f016e2bdc684897b12de1b6c37187890fd64ca43ad8975087a25fa02bc30d0016007408182a5033e00940098057109a054c09f889880af040c15280570162067c27d802509d2004c17281530c3204fc4388097112504fe10281410167448c88882cf21c902c60cf84fb004a13a400982e502a621d430c897f028217f4891405790a223a200ec01d060e269200ec00b003a040c2cf830300ae0a9406f93af1225015e35a8103109e20dc32884830aea4ecc3fc400b82d2083416c8149027e002c181897a8017097408180df03ea07ec186830312de260c2d084890f221de43de87bf0e5e1e249cc94bf02fe015c47382a12aa22de405880b30015015e172862312fd002e414810303ee015c005871f0e524f2ca5e82a111ce0a9c172897f2dde21d20fdc303116504fe0a482d9041a05a4081813f124a25ec46680b7003a0c1c0f68d09138a275c36e8183076e4e645c1413f8042083400980d10206052416c820303ea04fc45288b3053a007418388c711b209149c6413f83ea040c09f81fb016e342437087c30f2225ac00e8307139507ee486801d123d04fe0fa84b70206037c18b818308fa07ec4868919104e0c1c2d089350f221adc9c686510ef256d43de845d0772154c3e68603027d07ee0fa8103016e1bf4684414985b208340b48103062e20bc423882310a620fc0f784bd01ce168400e884f030611f41818837060e217c3c886b7271a19443bc95b50f7a11741dc85770ae21f3409fc5f910960dbc0a4813f0a5207ea16cc20d02d20b641c683af05b2083424e830d09261b843e188b90f222692249c1f50206037c08484df0926129226fc201044d12760b48998875f0b64106816902060ebc15084a5093a23e4172830d13a6275c04b895c894b227c18682e511b2235404b88ac893b0b641868493aa5226921d7c2d9041a05a41c6c82f10a60c34a94885e85b30b6437c881085b30b641068169020620bc4238853106e07bc0c08241297a1cd439887c50ea652bc34984ce85b308340b4810305b226ac49288cd048207b405b94bd2926342216cc021041a004c068838d0206080c45e82d912310e3648981030482322c05b88b8841b0c3c4d2830506160e340b48021020609fc00d80f3094a08344d5892512f60904a5e87310ea60fec15d895c841b0c3c182830b020608042ee896f121a12744ba894d075e137c313897f05ca239c106820722d90ebe2618651075e25dc4b8819103d221d40af8492893b0c14185830f0bba25bc27d8025004213dc211862909be193c328897706fe519cb3a849d27c118a6314894c89bf040c2d086b7096e0c5c26f45dd930e040c37a8735297a090448483190bba0b9446e46f58d6e1bd2252c103108e214c41b883f0d6e194c12094bd0e6a1cc43e28753295e071c267438d82d2040c1858305061e20441728319053a214c415885b2dde20ea18cc935063224220b4c99d11a2129437c8169061a20420b4c021002605a42c680d3111505a608188db01be1e9c10280210406004c0688169113e23b446e81ed016e041c36d86dd0e5e4e64a5e824111ce2e040be9081071a429a46dc7a7040227ec41944a591a213ec2748b930949235e11e88dc894b081400d84e909e2004c252932f069a0afa468c30b05620c3c6738ce491932a4c41f406780ce3d4a460c881038922fe45081c48ad702ac2b582568fab55b408942dd8ca60b7222ec18303de11723ddc3a303ea50d2291c09f0a4510be21785bc828b02740a2452f8a5e2d42296c52d00ae0a041a387d526e1)))) (q (q (ReplayFast.packedGroup 6 0x90e05c8121097e130c793824301f20d4c122c2a904ce5abc07c824507060d8412142a9817204842618ead2d5e03e470183611d52384420784e10a41099e72d8e7b05a63d9a122ce5b1c5a0b4c6ff42439cb63d2c1698e7683cf0034a7d41e388263eca0d1c76d0f2e1d8a0c3c04302a5060e26084c3063e391c1b78e86824b141c01e832c81831f0c3708020817302e4185830d06d502e626084c30306391c06084bf0172369c64d81a3274204940f3826d0642113c7824183818212fc26080b91b4e326c23b86ab03061a441c381e3030e4e840d141e381821aac23b81830d220e1c9ac818683071304261818308022d220c1c0c1097e130405c8da71936060c0d1c1a303c63ebc3848ec304d23a820f1c12504e2079a0c1c183097e130405c8da72742079c0f1844f1e4206f41668e8683c73c740de82cd1cfd068e72f8e351ca6099c227841e830712fc05c80c1193613040d181831f5e4e8450c41a3817212fc5e282450182326c2068445140a068c0f18e34834706940d141e3ad0238c20c1c4bf098202e46d38bc50306326c06084c31b3e04940f3827129922ca2060c0b90182145c12182a903c60b0c279868b0b2d0b0e25f82c31a61078e35581e306121f7418042c3897e326c6af82bb1d4a081c9e282e5186d0aa6060868b06d5090e06085e71721079e758844f1d6d0306260967701820e1c0f38187897e130405c81871b4d079e26080c106d60e1c261847703c6391c0f383170389079e09e8be0830f061c18f840303ce113c7be82cf1e39079e7cf82cf1e41061e758844f1d6e5a84201831e818302e425f8b29097e02e4060830f1789030626184bf0172367c0b184c11b4e050417940b985520dac2608243067a03045e1814102c613041838d5d01720604b7b40c181820aa4161836b09820cf4121847d16ea07cc0b186af03ce12d41838bb10caa061c2e7868b06262e2ca0e8e0b001e007c0a982c5063d0c4e18980e70e0a52ba19ed69b15590aa6b5284c1061e5a3c1a081f305520d1423d8d8f067a0b940e68d3700fa37021a2c30f09820d04b5282a92d1e058c6c38dad0d6e0e44a51807d05ca30d2154d5991b71073661e847b1869021e02080d5002e021a060c1cd0552030409e84bf1652130c25f8d9f02c613046d382f3830602e4a2541cd8552067c16180c1027a1304179824308fa36a459386bd03990aa61a282a8870f12fc26083871b4e36cc23f8d94868b12fc1a284c11b4e130c6cf83051abe350c698434589820e341a28d8708f60c3c6c7438d897e130418793d2868b1af41cb8344870f0e1c24284791b590e1e6cd847b1b250d1606084c1061e5a3c09e81cd068319bc59342a9818204f425f84c105862f145e382f3155a12fc5e286bd189e07360b1874e818311dc35786ab03ce078c26080c1038a0b0c1b5838705e60d145ba8bc70b3a1af40e686910ada2ab40f986a505560aa414f8a0b16ca2e2c089822b847635a20e6c4c11786090c1b58245096a17d43088bc90c4a08ac1a0958108a20734363434588ee078c06081c5070e130416182f3068a12fc0d283a91c9d0e1e23b81e3018207141b58345097e13046d38bc5034a0e1cb3b868b1c9639842278e532d420b4471f4387868a11dc0f180c1038a12fc5e281a51b5e397c25680f886d712fc260831985b236cc6d3848317890b661b58bcb08f62f0a0d1cf891d25030625f82d901823a4c73281a31bb2326a0d1c1a3061e030425f84c105860bcc2bd41a385b2030474984bf09824f4c9d283870aea363c1cb857a8183068c06096a106310dae23e84891b59068e0d184c127421aac16c847706d63dec1c686911d6218341d78a05059a5ac478e43af834613049d082d91ef60c3c1c6c4c1274212fc9d293d3070e15d46c78397077d068e16c836b071a12fc260844f1b52369c6c38c99072e068c6d6857507523e320d1c4bf0982369c2618d9d08ee1aac34885f50c2236ac1878bc303460d021c6cf9b071a1aac23b86911d6e0c3c50283071e260b34790438d897e13049d293d3070e15d46c783971be90e1e64c847b19410dae16c84c1070e0dac7cd838d1f3611dc35586911f3e19d41fa8d9a871b13041b58eb7071a0fcc2bc8f3a871b32541368f0a870f091426093a1097e3dbc1f48d931b2a11ec1878d9a85b3165418782d886df3e7c1698eb686d7113c1f48d92863f0c643038e988633383c79682cd1d8d0b6612282d908ee281426084c305d60f8418bd6ad08410bce1cb8bc708fa36a2122c4c1048a0bcc243878c85e72f0c23c8bbe85d713cc272859285b31a2c2ca42c3897e13046c38d8908fa2ef2158c5190b250a9e006963e848b12fc5e284bf0e563652121ce05189d08361998331001a4daa0fdc46508d107de54882d328f905fe0968dfa82d301042f9802882930c3c18583050631041e9209273059e4652058d081214e0b3c85a4095a23a13bc8cb402183ea041a005c00b0042210a02bcfe92a5a4062010c395130d00760a090688017002c00e80951ace002c02b8095016200740fa8103054a167ca2d8ec900420524352810301be0a940b487bb06b638f20b4c10302d207d4152847d08a611540bf94d90dc21f0cb33417f863e07d408180df054a1af425b859f062e33dcb3383870a061ef49c8802d00a61cbc3a887cd1a8e090c143416986de) (q (ReplayFast.packedGroup 6 0x4b1229dc53b04be0344b9f8fba8d6338a4a044603802a169c2e980730c061ac2395cd1f0c6613fa301c72b0c051cf677e8cc106ba3c62399d071084210ac2244603802a169c2e785d30c060c146ad93811669180e12e80150b4e173c36a823d051607a417280730c061bf637a82a88c4b14643ee46038d0e0bf418845e9871a1082128c4eb04a10eee09993e0831b114c1a64103820644ec7ef8355228d040e081836106a63f62081cfd706b644ca00ac103002a097417280e3279a063411d83bb010a0114398937506ba2cd440943bb84ba038c3018294831b08f410b82e504ba040c00a873326ea160c16b85e9061e0eec37e8363082a105c2078813031a18943bc45e9847a005439982d70516085c172825d01c64f3408185e90e7a105420b87630ef2007c05386508ef347cc12e80e3077e18d41b590d08ec717a421c83b187624c44409473d802a1ccc37e47398d060aa2399c23d042e097417280e3002a3e5c39981b7060a1ce439643bb8c360eec42b45e98bd2055c046473985160efc75f81e909e61252399c25d0206035a32bca3d0cad1b7615a80d502de0e5a115c6dd0891040e081825d04551cc642c97448e5b27f410846fda6ea160c1b088592df60c720b3c1ff04da1aaa081c23d042a085c12e82e52702038c7cb9461077e040cbaa8166820703b413f8103060a22a475f825189e618d20b3c23d042a4e04076825d05ca038ca308f97174e0efc06d821704160054b908a0504a2059c31a84390c39094628e825106221344903461d8c36187418384e31d7d094613f810304a20bec27f81e91a3e05ba046cb6120ca09bc87a4015802a097411d82e501c6023437e422b85ca038c115472b842e38a20d1c1a30ec11ca62ae82da8e4f0104291471f8d0e1b1a384ccc123721c161b08efc8dfb35ac14a46239a3e1122127c01f02dd03468c4826121190056172801501a208f412e80e30c46518412782968cdf097c13588608c471464337401581a208f410a821704ba188c17280e3002a093e14583ad04ba1484ba39310802b0b9413f8103052e1b5400a81e926de1be4219842d077e0aa412780ab0d0e2ce423793b88df307a422383b902de04cc21046f5886611221ddc6f507762a2c1558dd687771cf415583ba8deb18143008aa1055637c236ec27f020609640b68684831b063412781c506211b5617d80a71c151a1617d81e88c474e04068c25d01a21464342862281a3097417280e31f2e1b545c6961f075a134c98880d10dba0c1c34584451e311b762c88dc51e324e0c54340d189ca145c78c82c9058e004418280d08bd317a415597891b922c8a36ad68728c11b4634382a88d8f192c15446b1a8120eaa0efc1df0eea06ba357c34b297610c49bf81e88d575a4cb37903d06a6411a0adc7270d56056c80746ab86a60d5480946598b2e196427f43e1883e0f842cb46a581520cba29ac535043d1a6625784b30cc2532a34bd0010d2e3fb41b191b28d2f0d741af8ff8837306e40f446859b8e0ac2337c56104ba164a00ac38700290516023833d028a1292328c16f03d118c628c8596861318ac1844629860e356a312c4390765188e3118c691f2d188e02480d48c2310c4b344607844208f2301c0412a0517e6a7c94cc8be70c5c11045eb84ba16522bcc57910a917a62f48147029627922f4c9f50282283a2f0d3d52c15177656b8ad515ba173457045c7a33a4c7494345c590261f4c93845ada11655dc8cb45818aa658a22bdc19d03d115e61698d488aef1e8c92f457384d615ca2a8c50f0a2645a21e3c4dd0aa20f1c226838087871db43cb8bb300120f0a2b9c101006e1b542b74571826207a22b7c0371315150687290692242445c297c2710aa627ba294cb3d143113e6a9f84f88a4351fc0578869232a0994908450386d60b22122c24508d711ac2de44f7998632bc6368ccf0c7e3202277c65d0339139e0f78876832f045c953813b1111064e0cb819300511166837845889bf06c418f44cd8df62a9c48a44c98baa130eb56851919b50d664888358822b222408a44c1862a0584a9344bf85ea207225ac2a900ce3d5a256c51525f11296032806103d11276203967a892f007c0ac449380860bca241c483092645741f8913689270f941f3913e89071cb48b14313aae22e9c189447b8b4e03b4a04847b03d25d2c2e784e108fb13ac18b86870b2d11eea2e82fb014e382c8fb4479814e07a2238c6530d3111a68ce9285046a40a21bec37f06fa159c238446584ee5eaa22ec10b048607a222ad28324aa0d841a99027154e497a05cd0b121520d841a98fbf154e42aa033c0b900cd05a605c816888a702e42974451817223020d4c0b903510b6e05c82da888b02e44e0441f8172374a206c0b90e710f8605c8684877f02e46e143b9817233aa0d7c0b9035d0ede05c8630875f02e44414397817217ca1c6c0b90bd10e1e05c85e0870702e45a940ef817203ba1b7c0b91ded0dae05c85ea868b02e4ab5433d8172221a099c0b902650c8605c8880863f02e49f5431781724f92189c0b910050c2605c887285e702e49a142c381724cf2154c0b90d6107a605c81e8848b02e42f49600848702e40d89342830702e4033834c8243158413b82550ad61a5a07cd37926d102e605c81211de2396c05c81210306091412180f906a63aa4133c40f00dd) (ReplayFast.packedGroup 6 0x38c222830f02ce14fc135810f09261914337836d04c22d5a135c0d106ba148212fc60304be09ac84e42ab8b925d6cbc191ba853b5ab40b3810b0222097407185950d1e1a2c343830f09a60a5e15484930e650a260b3806b002a1e4438d85df0e5a058414e82bb2e6e1d343a386f10e7e1d4c0b882d5038e1eaa0d4c5170352187a12cc5171b8a1642046c08d0282151434f42118282195a0eac39701b105ce1c3954a82cf05cc0ea8167002a173c2d18289042209647ab4289802a075412e96bd05de1e8c00b8f5684b30974006801704ae0a220eac167001605cc00a825d03aa0c3c34786870b12161418380d704aa14ec22982590612172c2698f4f0a4109660b981d502ce002c00a825d0d0e0c3c06b8585060e095429d845310fe038c68f834883ab075428b825d052e05cc36985970b961ca20eac17304ba1b4c2e5961d052e096415581d50a324cbca35800d08cb10ec1a741d58b5200540b9825d0da6172c12c82ab052e587410d846501a214fc1b081d504ba0ca619486c688cb55842b084651ad6003c00f883d0e110966b5687c683ab0c1422281d504d60962194c31105fe0be40338709069610ec0ab424f802e093a14bc17304ba038c2e9829703524f1214bc01504ba038cb0e8789052e5ab428c932f0c62003420f83290a750a5e12e80150b52059c0718789220e0a5c3e3c16704ba58cc15a8305037a0ebc3844789ac3a1b542b087dd0b320bf427281e9092a0aa214bc2970c8a17f4bc54705801a17ca2d4c167001605cc2d4868704ba0b94071830f060e1a3c00a8283047916a612e961d002a16a428c932f2b7608f2356c0ef047916a6356825d002a1a5c11e83d1036e16a2356c25d02ce035c2d44283862e0f4443f8221071a005c00c832f05051a5eb0e855d0b2e08f407782ff2e7a4ee229fc78904be09ac84d42fd85fa0952068c0d104be09ac85041678d2e59fc0b98167002a097416b853f0b9d1a5e0b981670d2e06dc00a825d0b9e0c1435686a9094e12d4108416784ba059ca7a967f06de160c00a811301d235f429d41678d2e09740db96ad061e58740c181668d2f05cc00a825d0d2e173c382967f0a7e1f2a382c25d02e6173c00a96bd2ada3d5c1084697802a1c1408980eb01d235f434b825d2c3a0d34155470584ba1c14343956d2d5a06340b3470584ba55b4b0e96ad069a059a369c5d30da625222c1c18d0d7e0d32155c53b0c4a160a14fc5cf05ca038a136c23d2c3a08820b9c173061e0c1400a826d143a1cb43bd82e50e36025c14ec29f14de0a74676429f85560a7c523426d84ba05cc1878595060a09b400a967f035e0b5a0b9c0150e0a05ccb9d47ab84be0bb2396d5230e591deebb282ab053e2942382c26d022603acb3f801504ba1dec18381af0e091dee136811301d609742ca83110f461dec16b47a799fe0a7c6da479195f20aac14f89ea8bbf177c57c8141172d1dee17e818c8e5b298414e8ce28bbf0aac14f85de8e0b0b5c34bc53b0d0e0632136c01504ba09b40248697143a5c1411e80ef09c24fca34bc26d2d5a012400a825d27e65b8427084e30e4a084448883cf0862087a344c4f92db616dc2dd825f24710f3e033834e84db09b400a83cf143909b612e868904da0c1c187956d140a0b140b38f5705ce1eec384868305b509b60b38697021a09b40db83d783d210c41eb426d84da0974188426d8d12059c34b825d0b2a0c14ab68a051eae1cb413682e70f76140c326870519811cb612e83052ada3d5c086809f05f607a4a6d83be8d9b2b0456746c5894a086234bc167002a097434b891104be13ac39286c48d1300541e7c23d2bf2059a0cec3cf033916ae17d83d0833b087c1cb819c8b53005411e95f90b0707fc135854c82cf00540ff816704be4b940ad457d89c64cba1e8c31701dd09b61e8826d2da50c4e34482a8843f04340f440838b3213ac0774015802a087c041808b28c254842d58e28843f020c2c180830626005412e80830afa1a1cb86821e8afb020c2be85838b4e1dea29dc53b04d60984068860306b63f9a2bec0830bd60c4e1898295052616ac03182108627020c3964297840e034411b8fbb04b309847f3421f852a0a5c03087928313018410f41778bfa215a041c083002a09740bb8305011655c407682592b4a13ac9f4417784ba005404181f90afa05dc0458acb08f6061c046831303120c7cabc858304df35cc1378d908b074dd434f85b517a50ec6563814116c905de041825d013e5932041c083270215f400a83b102ed15363c88a6506c21b321d8d381002a15f48fb825d0f464c9c0c483b1087a0a3e033834a82ef097407185cf02ee4dd42c1854d0a8e1e9c03c8a268107120400a8083051e1b1c17340838f560974041809f0b51020e12e87ab031212042be80ed05321ab404184b527e6059a3d5c28b0902005412e87ab2ada1e4a3d5c305036e3afc0f484eb2e951e8e9ba85830f460d6c7e5826d210d1e8e135826f26ea5b342c1457d802a09742b087ab0d0e0c1c70580170f4615f404182a90a6a35aa3ddca0512091eae12e80150b2a169c2e9847b16691e9e4f382ab159d1e8e3c9873687a72d941e98c268f270c5c10f4791a17a43041ad8fc28f1b01cc6864789a17e460a301d08704c2461200ac0150b4e180c3bdc5d300e651741d5477987e6120a3b1c48307ee))) (q (ReplayFast.packedGroup 6 0x13d408c811b29be168c2cc8a0506850666102825d04da2314b0e8435002a0c1416381990b9614fc13085f1119d1516a3588ce84c3018c0c181b70225066613680150331081612e826d118a587421a80ad002a1ac42a28311040a0e9c2e5810f155e55c456594bb0a7e124c6be850304c212bc54c8565087654122b2c37b1615151612e826d2c3a10d446280ad040a172c0878aaf159652ec29f8545087614ec0d981bb2e7a54122a2c25d118a0c141638fb3057d0816102826c8a831adca1d453f8a2e07ec16d453b863e194228ec26d0d0e10d454a85890b0a0054154862d0c5e18ac1a480130bc6233a0ccc1990a32245225ac34d119d121e5b28487186112563198538886b02b4173426d84da1752219c4e109da185a1b6c01513e50bf62ed91d084db005412e826d022247dc2e785a52d7a0b8c3e782fd06b615da17ecf572dd6060a17dc51b265d095e2be825684ab05a4229825505f6060a171c015104109b650c826d0aca173a136ca1904da02b412e847b2f7d09b608880ad04ba286423d85cf2ae20bba12ac25504a613ac171425fa16242a41a990aa84a33fa48c98355232108ae8cc919306a64642102c01504ba1324b0e94bb0df507ee343855d0b2d02b617280ac826334c46cf8cfb0b9a3622065c5f32dd60f42056c2050262517411e80ad29be13d41e840ad840a08f4056813128ba09741d380cb0b9607ecb0e822b2ada09b2065c205047a02b41d3813128ba097422480cb2ada06842e740cb840203140db80cb02da087a115c1b701dd081605681110baa5ab400a816f899a174a056c16f015a046c1d38a9529ea04c4a2e825d047a07ecb0e80ee83f70804343831705f902b605680150ba6132426640ad82de09742e580ad09f6339c9e2868f0d0e08aa056c3a7026205bc2e58aaf021e112c224825d071e01ac2b6825f040a05cc1888895015a09440f4967702be07ec09e836d072e05ecab7906d1b650e5e5978b11012e2c021b6cb2d1b624f446dc425f9a061a2c347822b861e097a108c2210d7e17ca0b7c131143102b6040807f112a02b4437413182de04c497282b304225ab400a89ff119d084697280ed013e158412e8081045504c60b7825d04224e0409842fd8c4621fa098d67f0261084612e816f0ac208eca0485990422045a144c03d21c908462b0825d0b32390c0b486d50b9608420b7d1f704ba05bcb5e8725051257642e884eb09e60bec24a821e82df09742b581690b5e088c00a85cf0baa56e42b282ef094e049c1d382fd0b325eac0078017003e0c14183967f096a0bcc0b79485095e15042bc95d106da2ca40a08bc486db0b645854301860e52c217ec0a72da10b5e1fa9038853f0bd416384f31d7d0a761c385e8852f10d41544289813e5af41df426f837a1eea0d6c6b90c85059e35d86b31bd9038e9cd81ac81a33c0466083552371005612e801502ce01040718cab2dc20c7a046c685035d005606880e302ce005412e8acb2ae22aec16b825704a613ac17d946f04de0a24366830506420232144c25d02ce038cab8801501a20b5c17785ce8263558436a80e903d10346071801502ce07e4ab88d7d01a1038e0b3825d01c604c40e1c0410385077e0f395248263038c0988167002a09740ef82d70b9e53e417741df81c6059c00a825d03be03440b3805f04ba160a0efd4f92ac1038e12e82e501c6059c09881df0222174a12fc5d3074e173c04085e3021e0a5a0efc25d03be0a7c09841df84ba0b940718131002a077c0b495610daa03a4128ce4304231bf40f442058102174c08783a70892339c1808775015a07a4b3b86f52709077e12e816700fe160c068c2d702ce2abc068413185ca04c20bbc42d192104c6098825f04ba038c0b3801503be53e40bb82d7077e094412b417784ba00540ef816729f21c6c098825f01c60b5c0b4825704a6347c27183070c3205dc3bd41df82ce0204098825f04ba038c00a82d7040605a40ef82a9002a059c1088205071e043c0f4843319fa34cc6c585cd1b41084600a93750a8e1e9a102d37505ae005412e953d022e204c0d7859906ba0bd4271873126660b5c101937502ce005412e953d1026045c0cb835d0b321cc427193be82d315a417e413182ce0814098810b0222097c0b482030d12223418784930422234a0b4c25f02ce081403f813104ba038c144810b0222005414e86892a7e112418784930cae042c14480af072e0aa421981692aba39ac1b64397815e1974aae836d86261aec4ef945e86272d540a08bec853b0c1caec428982222bcc458839709a6111c2198312840b059c020825d03875c1418f880a8263059c085811100fe097c12e80e3002a0a74a9f81c306220db4098964f09a5070e06281c309a6112446588a88263059c088825f04ba0054071829d0476042c020830509260db426997670a3a04c4102873c82631dd414481e90262140a1b6c16704be044412e801501c60a7455a953e86031dd40b681e8853b042c02082030902077c392809f055207a427584f302da18d2144c77503d20c0435386670cc613fc308853884c319a4b6e425f84c2097c18783070511097e00a826102ce53e46be801504c21dec12f825d0e36038c0b98b6284bf097413081670bd60c3c2fc40d181a214fc1a9825e84d7107c3354261853a059c2f58aaf0d16097400a83072962) (q (ReplayFast.packedGroup 6 0x66457180ad02da09d4a2e88bb043606520ccc0ad04f6009e01383a70baa009cadf83a702360acc5588199147e0b942604199804e56fc1d3811b156202b472180e9065e593c07592a705ce0c2c21f843d033213d4367847507ba1cf20cecd31012e357a0cac9fb186d05ae5d480971769009e0138131809a02b418582e5033a36c2053c2c502d60b1a013c0a7004e53d4229804d015a0c0c08986c501ba27ec6118acd187e30a45b483150685029e25480ac804f114c173804d032a10ec01385d5071e04c2013c2e7009a114cae58acb015a0c0c1628195087659a40c38abb2ae2192c326858b155e0cbc0138421014e043c2e582450a75029e326873c804f1e8401380a6832b2b2c0c3864d09660652053c699014e16f20cecdb31a622ca41e68bc4832b36cc6ca9151178905b610089fb11f10136056830d0099033653480170341029e23384ae812b57e411e404d809a1314056809504f62b8c2398303089202b406680c7019e1754adc823d040227f40b68437246e067204ac095014e01349c084870b9d029e04a967f08e6013426280ad152a08f410089fd0b16161c22483b7095622743538437246e0c0c9dd409588e6013426280ad047601fc04094090892065444585d5166e56e413e810f0afe1abc264801f014e07a4216824d08ea0c2c2e784af05b20b14179806d01291326040862102da04cc21b4195809a11cc2628449089608eca04808100fe01ac05685870b162abc185830309920e3c08785cb05e6065427384e92afa05849e889e089d3259c3bb88ac89cf224c4318cc7113106562558195095e0a7433541958d4e065433083d70a71132655785d3098301b426644a9a8ba09dc8fb4487a9ea14c411e447385ca0136056830d00990e460748532867b2f246dc95291ac502269628763257a120a026c2e7015a013400984e916864cbc18580250026054c55d820113f6219c44f81410205013602691f70b9e02b4181808908a60cf43268391021a0334535815f08e60ccc21d8a4d21a111ce3268708872302b4b3f8209841209f20cdc1330819013604480ad009a5174a2080ed1ab6044a026c0ad0b0e162c315833d0b9615b40448453071e09eca7a82a90c9e044c6b886c513f60e4423b82d9090e11bc40b840307fe01320bec2c104f9022619e806b071e12dc05684530606066c2e791f70b46349c044831f02fa11cc254957503e613246808d371796039c0a084c089931adc2449701173d12a625486b7098e1ef427b843b0992194c27344f78d6e13dc9f3970115a113de5918b7b1621139e3a886b709920bc427393d12e0255ca273c2bb16062c1c55484e715d9132635b84c927a25c040b18d2289932c5c57f8b130c7e2bba0cdc0ad08a60cf45658187071e13142b685870b96162c55787dd0c56517415495cb0c9e19341c882d90cc214e4b3481f90876066c1bd4391872212a65978d371da62f2a1c8c5410a3e07cc556433d867a2aec1c8433d867a0e46a4580ac867b55c45658453098a02b42ea84f50ba6162c2d2887d0e86061c13d92a7067a5214326869905b20e4219ec4c50c9a1a64221833d07233b441c884739642363c3bb8bbc88a70c2c056433d88ee248c16c42838b1221fc32d8d1e827f587410d40cb821e07a2056c13f095208ec22983a7015a0b940658d03060e0a0ca2e93811ab647da141c307061e27f410084730b961a3c14140cb827e12a411d82e513fa032ca2e85a701da08549c091f70c4a0cf414f8173057d032e22984a905ca02b409f823b074e27f4239961d0d2e03bc06594f489571cac1544473ab72173c6aa8a830f16233a1a1c16103d605040c084bd20bd052609e8578827f052409f80ad047a2ffa0a4c06b015a12a4229838f074e043c2558149061e2b6c64d834318e631fc5b8814129c10d0eabe8c9e82bf11cc1624149810201fc03580ad02920c441a1815f09ee333463d8b7f079a333a0afc15f02c207a4484877486872bac5728ae906862dba0a4c3050292132445081e902be140427bd56f27a23352264cad715d62ba404b8ad889570b94254c13f015a2ffa17cc2f9058d11f6252821c88f71a1c18b426da232089e1699272831f06440c7413f84460b9c111845308f609b41d3838f015a04fc0618d55044e1b1c3438c9b15b65bc4650426d8402086c270847d117504fe326813f08a6088c23d83a7015a27ec565826d060e0c3c16284a90b963a74255840f2de61e82255c5cb0c9a537422196f3095622ac1ea889089531c7c2e7426d844627ec565822719360e3c254843b04da13da254c64d071e53747d984430992172cb7988ab09522c8c65d96c518e912a654c870707aa12a2264c5cf0a065874a5d82be83372a643838461095104fe01280ad002621ac0cd88a502a604fa229c0ad0baa174c06184c3099910d632e82a884d755fc0ba418f8b7a063c1354343aaea2b92194c453079d09b62ee86b72afe528a130d20d06c2402a102c19508dd0666257843f096102b60cc826d04ba339c18787730a3a06640568aba833310d4136825d03321a2c183830f0e3e172c102811b140a1eec16284c90e11081621a826d03321c7c2e58015155e13320cbd53d032d066612e843504da0054b0e88c5040a066418882610b960ca421d8349119e14640fdc1fb0d8d0ca629f946b06521512130d42b0ba6) (ReplayFast.packedGroup 6 0x22214bc38d052d18ce11b82331fd9087608980eb043918866b483ac8bbf46449298235203506d60da85de8acb121c6e686210ac918be48288a3025204ac10f43d393fa0f4c5a08292843b373410e462d9fe646549378235204118968cb927d046a408a311c0a5065d1886139954a8c2340fc1b192c882cf059c35b86bd1be117e697d92bb06c2415224bca5f2ced06d60da81e888c3003c24b429797d6118414b86108bdf149c51b45dd8bde17742fc461f846a17a22f5d3bd0bde08d42f54611871a4f8a2f8cb4d0be1180e5b2848b187917e65d191b68be34afc1f392c88bdf477c5d091b08bd74c1496183eb25f917a652d903707ce40fa2f0c19108dd177e0068c2a8bbb0fc41f291d8858f0b1c38084448acf159c9ca44ef84360c5c32f821b04321b1418b8017003213ba08fc11f14c64ac41ad92c88b3330dc6e78c3088f31aecac686bb0c75028e0518478811b1664046434986920d2c27596608bb710f41a545d190fa17422ebc0272969172606a80170db9171e5b280b7144111960ab81e708c9170e85883611f7d16f60138a2080cf053c0d88067005116e601094d901be304a2d8cc2716ca30f4a948c368b53152c6684591977e02dc53b458b862e11f2164c1350591161e01383aa8337066c0f44583a04e3fa41388fbe8afb175c59541cb8586072a2bdc0150aea170a2bcc0ed0b3115c609a82ca89675d4c61c44838826134a17ec2fd2345104695d82cf251108b60a58147155906ee0dd81e8805700ac655805b0116010422e84110056022c08884b3090632ac18f802700823b6417b95c11e3208b453944b3805632ac02f82e7063e193417b82be882300ac655831f05ce19342084483adca134a23ac1b703d111b6270941688d7034c18580d485ff2e2c1518bc6806b009c2ca402b80562aecab88acb006909161618158805715c4a6e8571011655e418f805900b62b2cab880451db22abc015847505ce10ecae883ff081e192c122830b04fa11ac25986a90afe11b2122c2f7002a030c363822d1dfa193c17f8c0517f6302c5fe85b10b72542a044c08909060fd4122457188822b2c01581f90ad2030c28182be8ad30c0c29dc2c5057d08b677e8233045a5c2a27fc73b055d11ae280827c87b72b341ed8aa288a330ec1518db487b72b14a948ad2830f307c61e8b650716309a015d571005500d601a8186805700ac5658187157600d60f18450805700ac56595cf09ca146c235402b806a00aa065d03109e634fa015c4ff0056022c1ed870715321344221842d019606ec50f43db88ea0f6a235c2c90165066e235819a87b730c41ed8d9689ff13fc01ac64d006913fe01a808b00562b2c21d810f0a76104617b80b2834744542b49260824713842758538806b048ca6e8123005611d404580f5089613440d184110a62494c88f927d07e600d2208c68b0c35068e54c84fe824715e4ae8857907c611d404580f50822048c2988035941a00d492990b126ea447c93e832d29ce1fc2091c5790802104401a83e308ea0cbc29892532162466488f926524fa49dc28a832d0246068a204c409026b04d42b8457988ea0524298c8a71872151c61d44b3860615ea190d7270a6212ca015c02b01160c8417345778a0602ca2b1c56b060658222acc503058a0c0c06144518366114227fcaf502910c8608b83211ae10f6e2a5814882f705040bd43218ac6159c363413188be0f6a01ac035007a00e4834402b82622aec0458acb09fe0114953831f2ae20c849d88475005607e41bb8559161a0c2c1d8413188ea04c429ac8b5187104c655d808b159613fc022847500564a9c18f81f927620ddc29a81308ab32a5c29ac11701d24ec4a37853509d614ca2a1cdaf1b6e1ddc5e34535a76214d4503946f0da23732160c64d1b8a150a015c08b157655c456580f5254e4ec427f8321063e00ac022857724c644642ac82c1031a1bea2acd0ad232a148490885590bc20b3416982e924823c4c9394385870a4a1a2bbcabb01162b2c27f8045254e55c419082e70c9a096c1ae81488ad30b4c8c94149829246622b2cd2f0a850dde00a83768a8b04bc0c345399bb6163a27bc01509ed052688f82d3250902ce0a480b28a635c9c77983f326091476aff94ba8a030aa46b482c089ff222408b44f794662ffc1568c9c89cf142400144c989ce1322274c4e905460ab452844e9953e0a8468e44e789ce0a8c1568a4e89cf346c1508a9c899328a462b4035a15200d488944c185420ab467e44b3a5920fd496144a989c2314a243c4f31a2d11d6013808a88e7447c8cc82cd248907f60fe93392bd90b66284823305b109ce324841f04e5119e42b85c688a700542bb438b8c0a0e2a14fc0150f9d0a2e13a829e81070a2c0414427802a3552210c393084d0f4e1cb887a855f005415742b7802a0ada17cc5ef05f1059e35c8166876f07bc9c743a7802a21121cbd7b300150e0622f840509c60e0400f84e507bd0d462c48585004e002c27f434385a659b216cc0151f790ace13889ee8187005406142ab802a4394890827120d1096e92b919105a6444a056c0ad186d093613e819504b509161f487792581066600b821c832b0bd413e416d872e2cb2056c3d3187901364c594c526d1009e056830d009a0e9c05689f7004d04c61558a97046608946bd835123f50136098804d004e))))) (q (q (q (ReplayFast.packedGroup 6 0x19e015811880c700ac08d40139de2004c173401b8806574a009c01309a60e3c012843d087e056416180ed03fd004e009829305ce19343258013071e00ac012813d004e4e0400d81e100ce10ec21b81570da2018c12a830f0a521b52033c13d004e110c147866b082e047c46780150daa0c34185830307b63084369874f14e219cc62c401b8056044a009c2e700560094009841708763ba41a5801b0032079c08a801700cd004e325802b004a04f4b07844308c2004c0ab886f086e0c2c36a8063002a138463c89148dab009c55f8c0b17f630240b086d3873a0552012c6d305ce009402182e52692024212cc68b04b11b4e0138043008e009408d8157087e0ea20a8c0a70b2900960218027061e0544185866f0b2a0092337c2e50c360242012c04700860c2c182866f035e28644fd8bfe8027004c01281588d9f2abc05343b985860a541dc46cd85ca00aa353c3e50959197e01b93188bdb13442c392f08bd31634053449588521252264c05f2a49131e9229019046a463a259c0790bd106beb3f811301da06ba250c4b317fd0dbe07587d484df09ec1374293837a18ba0bec41702ad05a6172809081a31aec36640918992046c264802702fa024425484c6812303440488157167608f44fe830f0d4d0246264967f29ea034411e820101220dbc3678112812308f4264817d0122020c089409181a213240be967f047a0a4c048838f143208f4105865e812319b407a84a1270227f4903933b02d20242149c23d099259fca7a817d03d2020c50c85ec82fb0344013829302f91b4618581568d9f03a40a7417d899253d4b3f81e901d64e040be823c899303440de89050f761f5c317812f02560c0c18680db047a13241e893bb1de2196a366c6bd19a113feb41828109fe1c722f6cadb193e32842f68c708d5b1a84b6544c9a9be036c35640d18d9a034411e80db09911b3606880db012a4342261c0270986029a2bec519014d05a60b481270551156600685e2826b0b2405940d1826a009c1af84a901a2131e9c084c70479034611e89fd026a5ab4086835f004e0bac16480d086bf09eca7a9381004e0c341af4537841a10e4b424217804e15f209ac135047a02549c086a90a6e5ce40788c19085e087a09ac23d026a4e0410b4135847a04d410bc4c921a104d610b810d21a204d42ac88ce842f009c1d486cd00921aa411e8217021a0b94a50932f09ca0b2421c86350552030c05946cd847a1b34a7a9381022612940bec17d0be51b3608683030b864342354c6a90902518235fcefd0b6a07da358c02715691abe2688a988d5710b41dd46a79736047a319c69b0c790e461c8811682fb03a40be45df8c66177a0ffc1ff18211a7e2a3864083ef07dc95291e5059a45a20ffcc2f183e17346194091941a07fc97f80908d33332c2a38ccc8d2f04d434b46838d0611b234bc2c90e02140a2d4d5092cbe16a22a6c1ff02b609942a646899a66025c6b040918d561534048815a8ce319c47f74685a05a4182338d02b059e4122337d4f527021b12126c3030b6106560ca9637049919ae60b8c4b1846173461f4667992e327c64e8421192518ce319903a8cc72c248cc4661993e326cbcb8ada8a773f4c29d90288cbf2b6c64f8c712b2e326a32dc37d08dd195eb0e8272852b06cc0a94189a83a062414a46198a2e231430c464f98ea32e465d80971909062e56d8c9b194231c464f818b1929191606f80e71469150632985408c8711841bf46258c4a3fdc118823701fa423221bc1592ba610da30fc6b90d6a2fda30ed575156d0e2615c83888a73009c29c4167898a059a041c1e1010513c627888ba8c23002c013899c8c07002c013892a8be309d430e45eb804e3d3a22ec04708b9053e0a8814f005110de09484368bbb17742f5861f0be10dee301837a8bd317a49de4297880e0a5a2e1c135058915a61ad92d28acb3f4c29dc2d31fd113a6b5480a689930be417b83d0882357840e243efa8d6029a17ed275223a0fbc94042c1a04249641ad926e85270ce4053c0a700560c341608411052613a417286fb00da0bf418184450e790bf6274841109920b9414986fb00da029c040822304ba3bc413d83030616134c222815302ae1514224811d07c6108c55a82fc89d30c2c05382930992043c181808108220bcc16382be899313240538431082215a2264c0a70862010c42e446583660c7a149c0a70476104413b952105260164a9283030a7610c60089712833710b4215819a88230c3421842fd85fa10448d642fd906a13f417e91c921125a5c1e24431814e017c6e6834c87a7465c27e92508713002cb1e88ae843b10c422441238b8642a2053c27b043a233c05394f50246060a10ec0a704f653d49c08277061a03d412e83d3043a32346e6856513f6060c08f81ff02b6144c97f93190e221cec15782810ce20e221e9d38129ea0d7e6e686ac86530f4cafc40a7875a3ba41af830d06060c2c23282f905ee029c194435f84ee0eb477483d3122a002c30884c9061a13a42fe856506bd184613b83ad1dd20f4c04a4465801637342b284650e1117e6820904b06a640ca274c4e9183a31641528a2a86bf17e4308835d06be4182078cb4f01e20d2a1e9c3d313fa13846204291887254120afd60d088a0a440af463f8f5a02ca267c1ef099d131ea7a80ee81830304263463b89a2) (q (ReplayFast.packedGroup 6 0x8a402f914b0a4a013c28485af22d20b6483d8037056609c451b85550aa609fc16142d9836a07e401382a6836b07e402e805f229608cc02c8027155e4d1c0da84e305b241ec18582b885b3005c057853283f307e48a58233008a009c04242c3a21e15ac8a741f9a2ce43dc2849123002a0b0c0fc907b227e00dc70e87150e221b5c3ec8309155e0b648b44309955e1752161caa703f244fcb5685ce83f3009c0fc880b20f507e60fc822f22ad07e615f81f9065643dc8b39123002a387427e870f0d8608ec1f18aa7057e459c87b85090b5e4414293854f0c6e112c223834d092a18ea0fcc1f922450afe8b3821321ed0a0ebb39162846744fc1a99166845f0d748b342138466448a0dad16706a6573c89f4051a1ee441411780510a4e00c428482c3071e0a0c70a8a370e1a1c643b68213036a0afc83d8361227e01246a083332d5a453c1f191692ece0ffc8b1915d2d6a113c2e683c2857f441414181b5006208bc70a87110fb21c5436b82c30a120afc8b482d906c244fa16ccd412282453a15fc031220a08bc1418e150e1a1c640288527057e448cb418277221d0afe88282830a120d8489f85e3001e00c41178e150e1a1c642938051146e09fcab082be85870d8c8ab42bfa21e5a0c8914283802a448a108c2e50ba635b420784cc8373202cafb805900b606e20d0c2830b12573c11e81a1265e00340138b350b1a08420d0d5cf047a4cbc00685d328560682141c68f0b1a0b0c2e980270756163414182c3004e0c3c21c82d90d160c1c222823d03be0afa16cd66904790b0e2e5829d81861332141c58d04760a0c2e580c312290a0e2c48585004e002c23d835106120a0c14e830f089201cc161429596ea4e5c64d42818a063c62123c0150b5a42bc138927e8487105ca6e41cd81da019a0dac35b2295053e024975e8297073461b412b82560a52094c36b0591048601b82652c1503e60f59340811f157432c4023847600aa004c09504fe0b62000c00125324a8c0048363205d002600492a30002090a004c02300124a2a011d2a300020d7494c4009a352008c8f792a304521424000929906c640bc924801502964a940048a3b15fa44c485d969902521172004c00125324a8c8d48023249216ec07a91ef045219c2000d249004647bc8d48015044a023c952850f00021c341d38a3b25164cec898400180024a4c07c91a9011e4a94287802323de089400a879b0e321e5c9b8928f1a8215fc945921f007e155481a82472176001400493a1146e11341a484db08460f24214929a800303e48d4808f254a143c01191ef044a0054090931900024a8c58a93631e35048604792a523521c443ec8b15254503e68d4808f254a143c01191ef044a005407c90bb15fa1c5438886d70fb2048494985810add048601191ef0502487c13f856281f3008c8f78281243e09fc07c929304ea15aa07cc08f254a4a8c2da802323de0a0490f91a9017a4a2c355809f040646a404792a50a1e008c8f78225002a386451d902f226253747418189029d02f6287801501f20e9a047c08f25164a8c1b085df205d023eb5691a9217600dc01191ef044a005409081b5251614541d383f90e2a487c36b80bd0cd6023c6df8d7c836b04848d4802323de089400a851926765a9c898929f034a139c9514121a352008c8f780fd205e2abc94583a70e2a1da4112801509fa0f8c07a812125362dac6899525253e016402d81b4824346a401191ef01fa40bc557928b074e1c5436b8515044a005432f8399296e10dc90f808f252615846778dbf2062048232fd1a9004647bc07e902f155e4a2c112801509fa0f8c0cf854522620fcc94f868f2bb51326bb880d680474a8c32f8023254a19cc9248aaf205e03f42644023a5461b3c947835b205e1b4433980f500ba08ec01146cf8da2350494986d30d9e40ba369d249047607e2368d2a30cbf197c9454673a4924a8c339902f0da64a2c1a9928f0da207e2369c6731ce640ba368c673047640ba32fc3530cbd1b3e8d492a32492005470c86ab8e221f6458a467380d619cc8d492a3249200541ad928f1c321c4439d82330d0b0abc13f80948ce746a49519249002a0d6c9478e190e221cec1198afb04fe0aba338c7110e760ada335d0bb235215bc949465f93fa4a3a32bc05d195500d65c6868f00690d960d28b7482970d940a545df86ca46a40a5c14b25451326b5690ba86cb1324951924906ca46a2264caaf25324a8c1ae928a86cb00ac11d802701ea08cc284801502221b3c85d80c3006e197c6b487150dae15bcb0592930ad6487a121d29906ae0d749478c672515052e9248233002a2abc94583650e2a1da42848353251e017c264880b226253e485d832f252610dc0a58d10831301640068243063d04fe01589fb027e030c281801905f21e4a09fc9fb264e16540618027002a04fc32b81891a9a1a142ef8670831313ac2b081888bbf18c41a985de8caf165417380c3002a16bc30183870cae591a09fc13f13f5181e013878c875f00545ff40878186173c01396ad010e035c15a830f060a06f41d787090a7f14fc0b94587a7f224b2208c07914410b2e20882b5059514a662f8c9d054a28ca230c6ab03d1110e3b2832c886f00dcaf9865e86471934aab42c383ce5494303428f804a0bca12ac5870751056607093a706461b6a08ac07f0055) (ReplayFast.packedGroup 6 0x9c00a8c14828f02240138a7f18760a8467f40898112051c0c58a7d098230e415182a59b6e0b946da83030d110a8e18681468317051c0c582a3061a3402151c18b011229241568c11028e0a8c1818ce885470b9467f809719b1062e0a38089054a0a8c5108303061a299c54082e514fe025c52a4147811200542944089802a02240a38b7506ee0c3c1728ca1193e0c14641809718e1051e044830d06162f2c0a3808905ca2f241818bb1012e2e7a0a3c18b011302241bb832b061a051c1ae838106d630dc2448303183e2844613436b85460daa1c0ccfb09120c0c66c8a1119d10dae186819f0a850d761b58d00828f02241bb8147061a0cac1c08d0119fa30442a5835d087e33fa1c0c08906560ddc0a3830d06d610fc298835d08a10dae6db82a318790d760a081eb0d6617f4b0b95c700fa0bfe21c8c3281130b9417f830d01120d66181816c81130bfc18682e5033e051c0f5808919fe36e46da859f02821ad419b888f1b6250bc3df93990606501c6b1433785ca0c346dc83031ac634d4329950b061310e46d1408983d60bfc1868147011236dc35981410bfa331cb0b83091b5d022617f830d028e1ae419b83030a8e0d646b28d37057602221acc5470d7207ac21c8141079a04146964337861a0cdc3fa8db2866f0c346638adf1a6d0bfe1728147002a327464f86b9030e3284135cadb03d6327c0a085fd198e585cab38c9a830f005456d81eb05ca327c1838c710282320c56f82bb19365cdc21c874d0de209aa0a3c015028e061c56d8c9d06ee32541728c9f0d724acc6384187828e0c340c34147828e0ddc0c5c30b05fd051e00a833706160c3c00a82e50c362e6c56d8c95028e000c337823503160d5e0878351aad21ea219bc2e516ea2ab45df8bc9061a2f2c2fd81570c36051c00142ff85fe2d92195cb2b15e20a8c563421b833e055c116821a830f067c1818157045a061c67a8d97054630c4172821b97360caa0c3c1570436000c5cd82e50c0a061c6db82a31a01086e30d8cf905ca086c1638186845b067c0a0822d16450cae30d8002861310e46d04301887e33d216dc30d01ad05760ae83490ace10bc1eb42d9af263f7a163c223005627ea161cbab012e2fca129c6b528ad080e0258e668197032c33b41e58b22325209dc25d058615e427184eb01da03a41298203002a042c08681e503c20d6498580491112105c1ff82f502750b0e085810d05c613e41b1829e857f31e427292f6856f145c43e82da848b10a4b13401f8852007a098c0c328c20dda00fc3fd0262007c635402d805a291211ac025048908a601382c681971a4c3194045a1ca447c111823504523f4c87c80451db1003e1c084052662003c00880ca831304440c4952485670734a1442838a1a4da213bc1110e4d033614680cc84670144291422f861e116a01ac27b006901460138050828b04340a24213a25a05a2104c65d107106d659b802700161a4430688aa826b0c0c1044121860a0c0c06b411d9736119a07ec04b0816507a055c5c717fd02265c2973680a309dc2ca80ab01da0144015862902250146055827705d60224028816901fa35a406180ed092604d207ec051004605a2055c0ab2a9102f62be858e81570c341804089861e5522028c5170ac214e2014c40f09a5008601589fb270253d423e4009873e57340104003800601448ab4003805244fc0da8029227e459c001907b0012453c050851d06a6452a004c00320f6044487b9167015645a4014913f171e441489185b50179000e004916300062e5400480ab22d243dc1389167005244fc27e83530112452c02ec4292cd1000e055916921ee09c4014913f007e459c28680f50056088c891931909fa000c2da805c8013459c0559169001213441d9802b044608ca055c0290012029c15f9123075e448c0618029227e43dc28a803f002a088c98c87150dae02ac07a8169047608bc6b49157022241ec87b9123002a04842b782c2815700240289157099241ec89180c3002a00245198c9d01fa0a947f18c5f04761882028c029045e44fa014c00900a23f8c014907b015604441d640aba2ae00a483d96ad22d202ac8a791670b6601447f180450012537430883572296017cb7283ff040a458c8ae844f1b5102ae014907b18024fca014c0511fc643dc02291670052088c1148ed9220900a615b91570052453c8b390f70a1215cc891402980a23f8c0228aaf22d20a0c8b390f70426459c15b91570b6601447f190f704e2011457e835705661c34388914b09ba15543cb87d900be443c26b8203015600a408e82d9066e1384af795f1084645741e4847f07890b661f183ff078e457215bc0511fc6459c0048aaf22d20afc1d68233a1ee2bf4388873b01ea448c2da82b683f3088c0154051a2ce0d6c8a589fd00a10176388848b142d002687b81f9227e00248a7805d04663f8a004c05d1fc6448c11880150012154401893190e221f648b485af26d108ce8b3835b1a82452a0fcc05d036b06d47f14009a246002402e8fe3046e459a004c00920f601747f196ad227e06d61b091668013002402e8fe3224603f42de400980ba3f8c891800904ba459c87b835b1c32452c388873b01fa1a12004d0f700ba3f8c8b3802d004e16bc891801501fa0d6c50d8009229501760fc805f229608cc55781b521ee459c0fc805d220a))) (q (ReplayFast.packedGroup 6 0x5cda098c30f05ca02b469a8d33173e07ac0988d3102871d742a3839d0d5904c61878d33015a34a40988439084234b2098cb9f028234cc05681570a8e447a07bc2e501ee04c452a8d351a662c040f886b9028a34c418780d7173e02dc0a08143087234b42a38104828b0e8c49687c10f7e1bb49cc830f173e02dc33d4131861e04c44f882e5165a2cac07b80ad155a035c05b8143027e2ca41d183b32159050e0568157045a41a209fc439164a21243f983070e8a0a6c588413185ca03dc0568161026229fc1878bc901ae02dc0a0906902ae04fc458838f01f6074cb8b413f979205046da8db12ab20552098c2e501ee04c453e813f061e2f1a09fc0b72e2e06041838d60826304c40f881eb061e282a098c6b90c4e05841878131028221940ba41318936282a07bcc9d18e22b6c64f849b146502b600a80ad011231c40b28c9d15b603dc0b082e5061e327c5ba86270d7207ac8c58187192903de00a808901ee327c6508c71012e320c098830516e904c607b8089002a059464e8ca10d6a09ac10d40f785ca02b2078c5090bdd036e15d81810e9a1d1c37f873f0ea6069c76e82d5112e0bb2044c0ad06060224013830d05ca05b418580db1b6e35946dc8d370d72038e15d97370e8a1fcc40a40db85ca0c3406d821b02da038c690835d1ac5038e172802701c634d46da8a110d6a54ac19b859d1b19038e0a081eb0d66331c04b85fd027e34c206dcb9f17922ec404b8bca811304c4186830b060602b417280890286038c06d8f47067a5bbc07840e3815a0c0c185830d02620b940a1808901ee038a0a1ca811aca36e469b894b179503de35a80f714aa34d45cf81f10bfa050410d813fac2e10e469640f782c20d7453f8d631792050410d80f709760c22071c2a50159022604485af00e6038c06d4131861a02b418182e502d9038e0718d351a6e03c66638b9e81c7038c6b18db91792223c50840e381125bbc2a1838f2855036e6988a7b178a36c44a58d5e818f0e841c98a74815b02b431b82e6815b022400a80e3015a327c61d8db9018e29fc1568db50b4e174c8fb807306060c2c1c7856d1b62358c4ec8bc8818f02b461d8015193e022401380ed165a00ac52e8bc901b64e0431781410a620b62056c0e3027e02b409881ed01e2038c09f80ad02620b1c015808901da10fc9c089fd03965284063818b0e860a340a18aad045a040a0a1c027011209fc00a807d0206056c2fc81fd089a12c40a08bc717962efc2a5847f20b503c6071813f015a04c4163802b011203b400a8adb16ea03c421f811313fa32540e594a10286040a098c2c70056022407680270996036c08980c3026205140628129077e192431f41ed827e00ac04480f103da0cfc0c541ed827e00ac9c0808883170af404440f1811200546508adb16ea326c06d9381071e02bc31c40ad827e02b421f802b011200545ff938101da29745b28ac71862072ca508143020610f407840ad827e062c61e802b011203b400a8bff14ba2d9461b8489004e30e435a9461049608fc61380ad0b6e16fa0c5c13f00560cfc044413f811204fc0c58c3d03da169c2e9838f011201cc185824c83db288461c830b06061ad45638b65184e07c46de82dd186e10fc618418b827e0594185830303160ab46db8b2b178e35840f881ed091612246cb843f1b5d07b659581412a5e34ca0c5ca7d150227c45058a670d6a2e2432981810282342c53b818b2a5e29520c5c489087e29ea0b2c089028f169c303413f811200545ff84f7027e47da071c089072e00540718147004e173c2c685850b1228cc5ff8c9f0c560f84039830f086a00ac06b82950c49051e0718147061a13da0a3c0891ad200ac186830f27020dbc354879281c70c340614089828e062c186814701c602240138a811a020a8461e414781c602240138015028e05945198ca105ca0c3c5ba8c9f060e31c44a58c8282cb0b9418680890616051c071802715022f2c2ff8db8828f038c00a8b2f061a2b6a071c089002a051c0b280e315b60c2c55682e500da174c1c7819daa5204061818b1081c70594172808901c60404185814703e605940368bc90ba60e3c1b38b9e820305940a384c50112005406185d305ca0e3c33040e3802a02240a38165033a05042448907076e0404071419d804e28cc1858a0b198e0b9453f4165828e0224013818b06160a8c0b28777141505960f681470546050435b95b0828f06740b281ed028e0a8e1518ac683db062c1858b8b05422d920a3c165028e0674195818b060605040f68cd919d20e2c18041ed83e20a8460f85f7184d05960ce808903160c0c1858027144229244f88a0b14aa299c5e68b890282155a0a3c19d065602240c5830b0cda009c0a386b30bfa05944f88a0b1712050410d9617087229e20b2c19d028e17f4359832b03160c2c33681ed05460a8403b81f117160da40b2821a83db17f4359866d16ca2b1c1d881ed0436585c17f432b8112009c195419d8112009c00a819d14662b6c0f882e5193e31c435985fd0c4e0584375419d85ca0dac181819d1b610dae044830b004e0b94181836b14aa29fc04b8a6686d719b40b6836b1a6a2f246b18d8d02c2050452b436b8cda05b403c81f10d6617f41b4835d173e34b421c821a86bb025c1e68bb0865729ec61b82a119f50a8e044802715e20a844f8418b8112) (q (ReplayFast.packedGroup 6 0x1edc5f386c9078212dc1548f91052e3ae2154c4d1081e365214bc4bd06ea1e1c36c803704e20b4caf58e8901fb067c07e42958a1609c45fc428d802a3bea118c0ad1e11024e25e84bb1031014e2f68053012505c61ad8f5480a70f8c10783f107ce0fd40298f3926763a12029c24b041e19d428584bd00a605c499d8e791cc635041464171803e12ec25b8f2f1cea10a4b3d8d9f04123692029c2951cea3a9c33a803704e23bec5dc8e0d1632107425e84bb00a608c41a384d902e10a5699d94dd1d1a0d6c6fe428d9cfa09c499b424b803e092c7a2820f26763152125c20f0a22007c1468f61052a3e6421482331ef2093412583e307e23a449f18fa5093a13b423183ce852b007c10783eb07821b242f6876710823e92146c01f047f0d4c7d641e39d5e3ae40078eb4838309c470c412f897212dc22f84d11b4d026677280991e65007e11f801f015302b477d402d9e820d6c706401f803e083c28880a9049a0fc40168093815a3c32016c20f0a22007c054824d07d60a5425d84b7005a201c74284d11b3e10a474683531cf100b625e84b9003e02a404983730f0e1b641078511049a0fac01c812f0cfa201400a802d2bd61f240cf8544837f02b4402412f841e144400f80a9049a0fac0df80ad26de172c7888f09052e0a32054c0a9041e06fc00f82951c5e07041f88e5507d639440978e5903c60d846fc41c18d9612dc0e08e5509a2104c65a80151c75070625e84b9097612dc0e087610ece1b043b687970f6e0dcc1b883c1091a001426c8e510cda0d1c1548e44838312b4719401f803e19fc10781bf0152392411f8f33052a39f41568f7108260702156c4b9096e21041f887610ece1e5c3db83c1091e3db40cf82ad1e9a0d542a28e12855b0a841f888410ec21e5c1e08f6d0cda0aa646292f6852b007c14a80ad1e050a5610780a9003e08fc15182950f06092214ac2a3052a1414125813d09721b242ec8f3905521e1c04c8ee5097e2822154c7170a0a092c60142a5897212dc5ec42a3815a38ea14ace5905460a547ba42a387ee3d0214acf410a220932125c3f7049908fe19c823f015a39b211fc20f0152007ca3583e3097212dcb548c5d05a63abc6308eb8803f06fc054820f047e1b2c00f8a8f0fd9007e3d8801f0cda0a8434787ae803f092c3d788c50dee0a541a98679100a007c3898e1c852b0fdc1f5880717d219f200fc6c90782007a125c8410ed61c5c37b8e1d100908fe0df820f047e092c28c966305290a8625c84b710820fc455242959e223bec146c3531dfd092e2af8593051a382414a8efb0672092a14ac3611e210a3601394f9065d08fe0df8015097a12e465381bf0186005414685950cba08fc26882a9097a12ec652842b092d08fe0df823e851b06fc2af828d002a083c25d84b70b120a5465e8ccf0c0a32d421d85fd19990a5601381bf0abe0a3428c8015097a12ec2688a35194a1a941bf862303d210e4a7c8add085a12cc651428d8186005425e84bb0b26165c2d78603051a19742558ca4851b12f425c8ca6850739f41698eae805b024c12493530059007e00f867c849b09243be935c837f02b40df423388520d220e0c68f1cfa0704aed41bf8152083c71d8ea3100a06fc78696a905a639b41678ef9014e04b42e58502837f06fc77d8519066a2f920dfc84107e21d843cb82cf07823be49c18f08815309ecb0982330b2a5ab40548efb002a0c3c0df89432f3239d20dfc4bd097606fc21c8ca4837f12e425d84b7197a199466240a9849a02a41078233037e09e612a84bd097610e46c241bf821a12f46c182eb046a0fdc1f58e6d1d0a030c0cd83ba81535ab433f87ed041e02a41f883eb07ee1ebc33e81bf100d02a6054870301321e0c3db82330b2a19b413c80350f5d09e625c84b7091909ae1f883f71d110936264823384f608cc107802701ae06f4125ce6d05a63a8a119c23304aa005413d9613004e083c25e84b90976035c6538ca5093e10e421e8caf194617ec6564233900a09ec06185d28153083c05482331d46011c5f240a9802a356c13c8051097a12e406b823f2c2602a4653423f802a12f425b8ca8815319a452940a5865e029405483d6845b0dd499a8282844b12f425d82250a59083e0568f1683bb00ac0ee40038c76000ca35886c83fb0c2c153417980f207c43e087c30dda1b840bc81d7027d07b66b685d283bb046c0138595027604620e5c4a50f25069e03e817a831700542ba869482e3143ca32931880070bf40b8911b07ce000a051c0a3174d05c617e83e907ea49ea0a2cae90a8e2b9a09fc1f1294d04c62f58ab481ef07acb2140db85ca0c3c18380db16562c045968b1101ee04fc6878b2881ef2c0458882bb155a02b45918157045a180488895df2245036e07b8307061e03d41728223015a04c40b880db028a062c0f58bb10576083cb9b869d0caa1d2c5e187e7174a0e3c3ad418b84460b9407a815b01b7058418a8307061e02b45e48d6303d605040c082bb01b653fc1708da30d461a6c21c82f102ae1d6488881dd030f03742e1417182c20c5407a82e5044605940c38bc91ac636c40a08181057612dc06d82e10d360bc43aa87590dda1bfc0ee8171034e03740359426830f059407a822302b605120b2c1f303d62f120adc6b90a8e207a0a2cbc71ac205040f5814482ab05040a2c2bb01b6) (ReplayFast.packedGroup 6 0xf40528f5c807b01747b082331f31001e01e80331cf204bc6fe83611d19001601e80991d1a0a8c0198039030a12f425c81cf03b2076c25d84b7034a123c3d987b90f6e1b0437386d90ece0d549ae84d5068e001400394b70176053400a81090dbe1bb45af40fd815200cc07e80ff025f32fc007805f1eae59a4a1685db031a0e1c21c8c770cba185a07ece1f1d7203f401e8e8901520174019870d0f2e0d545eb8f5904663e4207ecfa10546003c70c81c104ca3e947478eec815300cc07e83f307da3e4405480ff9eb20d4c7d040fd807a00cc74483e51d0a02a473c80991d1902a6119805c81330d4c019405d827200f41518033097212dc02e8f711cfa06941f9848f0f6e1d9c0928f7480bb04e415182490f061edc02e803305460934283803d1f420a94746405d827200f401980991d120f947428e8d06c237f41a9805d1cf1026609c803307e60fb47c88fa1027200cc1b08e1f06a601747ac405387da2f5a01eccbf001e106401e800f097a12ec6698d8502ae127c21e861a807b00f40ab800f007a0c3c6978642807b10640074033801e20c4054402f87d22f5a00fc49929d9006e418800f801e006c01780fe8037006c029801b2dca00cc00f820f025e316c107801b05a62f5475e8eaf06b63504755401f8066006cb72802f003e083c7488e8d1d122f541ad8e7d1a8239e2019c01b037e52841ff96e5005e007c10784b9096e00cc6fe8e911d0a3a2408883c10cea2f543cc803d1cf900ce0df80330222082400d94a107fe5b9400f820f097212dc75a8ec11d720f0433a8bd50f323abc01ec7b518c6067c248403382e2083a017d33b0037003c107813900360f8c0178e411e7a0fd4b488e74805f006c1f18139001e083c1f8826b2d22395200dc139003600bc019820f01320d543cb803d0782007c10780fd049602b478a40fd803e3e947c880fd04663dc204cc01b005e00cc10785110ec20cb201ec01f041e3d641258f608037083c00f8f4502723cf45ea8f33001e390400d818903c500be00d800b0272003c00f820f005e39047a28f3d1c1a19d401e8bd51e660e245f184b9096e067c0d88491063e1ecc3b6879701320f0445b8f38807b00bc70681391e7a003c720801b041e0fd41f38e7502ba3ce2017c01b0272083c017803d07e20fac1358e1f1f220576a9284df0a8900f6017801b0272007c01e8fa502ba3a2475c803f01fa3dc40c4c1bd0355057609c8c5b041d00f6017801f041e057401e824b1c4e007c107803d0496006c7d68041041e00f4125801f06a658e47b0415d803600bc0ae801f041e3b047318e0117ce5494b1687b300be3a6c36080931d5505760df801f041e00fc1258e910312389a017c20f0272003c72a83f104ce00fc719401b827200bc00d823102ba08dc007801f1cba39641078bdd06a60de211bc279037d05760df800f1caa044470f401b805e04e4007801f02ba39047a28f3d1cea011c11b828300363ce2141c20f0cea06fc25c84b707821e643da8491033e18ba11bc139005e05740df800f1c8239d408683e304690576007820f046e05741f883eb04d639547c880470035057601981bf041e099c07e810d04963dc40ae83551eb1092e288824a846f007c748801f037e003c72e8f15002a083c7d283f1008e043403584b9097608dc7cc8a2d080606c452e846119660f546584237841e007c7d283f100661444b2c83c0805f0a0c03580270272007c107802f1e8a3cf41fa81691df63d0425d84b70b6a08dc6288c4708723132017c02f041e04f41358511003e12e419687610f2e0d542ec829506c23eb214ac20f0a220cb43b387b701fa2f9c7c88f7104663d62141c13d027206fc107823104d600f41338279822202b47044267841e1444007801f1cba3954125c44317cd08c60df800f1c82044470640998142027c04c420985a6083a0f1ce7517be083a0b8c2d31c0104e62f681be825f007c5f8820e81ff38bc0078c5d041d03f6b5f83a480a70f8ca50400f80a6083c00f868d001e1ebc37b80fd05a6201a07ec67505421fb407f867d081603f415f867881fb03fc33e867505421fb42058bb90f620d6c3e4400f80a6083c00f868d01fe19f41fe86f7001e1fb407e867f02720b3c39040fd8a1612f414a824c801f03fc33e800f0cfe12f41ba87870db203fc33e803704e20b4caf580fd100d03fe07f87ed17ba099c3d740ff80721e52029c20f049603fc01c87950462014c07f820f0496142c12684b702e2078c0978e7d080e0aa20f1c0390a160cb43b387b717ce1d843cd824d1ee2078c1678f23103a12fc17496711dd905c6107824b00a603fc01c850b065a0b4c3b387b717ce05c40f1c12f1d7105c601c850b065a1d9c3db8be7049a12dc1568f7081ff05c4054829700a6092c107827905b203fc7318e8917ce1edc3ed87e9059e39a425f8e7081ff083c14b80a902e20b6414183b501fe0b4c0f140ff80a6092c00f820f097612dc33a8be70f6e1f6c16987e91d3e03fc16a820905790b662058b3a84f30ed423b841b001e078c1698e7c82e302a414b80530496083c0b88f6d07821e643da8be71ee2106c14141718152350413c94dd00de3e540b88e1a85ab366c1e58da4857b0af46ca429780a6083c125829701510af625c84bb096e367c1e58da6855b0ff4154c4d11b290a5e25e83750f06)))) (q (q (ReplayFast.packedGroup 6 0x53e4235409d804e14d204dc09b013a042402482fb02d20b9a04ed6e5013a012417d80a12d5a32da050c09d00920bec04d806f01424cec9f994a109ca0ffcad9810d0ae24342050c0c5013a012417d809b02d2537c05083ff145a2a3427080bf004e0dec5398ed0814311bc050837c818b027402482fb013605a406780c5032202b406481dd2f76196c316926d07fe1662064c09b00920bec06796ad02d202b404e8191004e4cec9f9821f09c25d2c16380fe813b012417d809b02d2027408482e6813b5ab404d80270752012404d96d7013a026c02482fb02d2009c0698a730192033c05684a124e1032604d804905f605a401393f309c203240698a73095e05f476840d3826218b2064c14b017f0acc163409d861e0c340ea409b817e5b9406981252942026c050809f013a005c11e804905f601bc1ff841708de5ab49f984e1044250747cb83b326223a741608ed10186032418c4125809211aa084c43f2941034e02481092c7a034c15c809d0136528421c86508213528402484390616172207fc4a1070902fea50975129420ffcb5696e52676002c02482fb00de02fc63180d705720814a5a83b3262218b4186814b209e15a497a40bfad5a0c3ca5a83b3262218b405f814b1da102fe2f0830b029d01be106841700de20c407f80ad017d03fe29b825480df01bc014c38f005204c2037c06f29ba0ccc006833109c20d3c21480ff0022139459d8831021202b493b410986c60d0c7ed40ff9fea0d8c8ea40fd84f653d2078caa915860c2c03d40d58c9a0002065c39d2ccd01ee1638223017601ec18293270c9a02b4111802b098e02cc23482cf02fa094205dc2f905ee072a03dc0ad02be01ec054c64d016501ee3268223015a02a40d9802b02be131c36281bd270201ec02b40a982be0804015831109de02ec059805703ce02a43c9932101da1a1cb0f8a191a9902ee32487390c12183c44240a983ce1f5c3c98ba7101101ee03e807b13d902963c986a90431026627484d280ef06842e786150369013e03e804e80bb2e7c556806d0c4e02b402e8bc70a8e425c24d81ad0416282c3fd87e701322e2c07682990b3601da04cc06d00ba2f1c05686270a8e06b43fd87e70b3e01de3c7875a80bb009c50593610dde1b840b0805d178a02b40398b8b01be04fc1ca8bbc80bb01b426286bb294a01745058027178d01b65568077178e01b45e48b9f02c20b945ad8b6480ef2f245cf8aad02c2009c50582e516ca01dc03681f5015a560c37786e1073e4e9c5de406d97922f1403680ad004e282c55681f100f210f45e08163177a0e540ac406d979201b45e3409380fa3f4a043c6b5010e1fdc065863d101e1a8421240878d6a1f94406860a80db0b945b280ad155a00ac02fc54b00fa409202ec0ad178a05940a14053825a432a027c02b20490106172804080770ae402d803a8083003c8fb84f1004e010415c8221058e228c32694b50bda10fc6228ddc80830c2c0138041001e070c21388cf294210fc12a4047804e10f4a5a404180823d5c00785ce8083009c0fe82b8807f0c3c16d403d88ca054a01dc05908e900d600a858280670c1caef402fa48e466c1669120800b001482f402d800a549a00dc01b0512464200dc03f0076444a007c0270016003c00d86090d020ada00dc27b001e145c323841f0b2d003e172827b004e003c00d80d5008e172c15a8503010e02ca00dc2e5004e09ec00785cb0136587c04381290165003eb56827b004e13d42e985a7001e006c0e1823c80370a9c2f9400f804e174c045827b0186003c163803509a611644bc400f84f6174c2d38027054e2852003c1b7030500160038005001e006c01695c11e5d00b6003801b00663d7200dc02d001e0104326801b0fda3d0475385ed278e3cf473a804f1e7200bc3cf87170079013e2f6800f0bca1004214824504660f6400c813728a610cc1a74041805a01041b087b08083003c25e84bb0bda4f1c0198fa11d1a0fcc0208f95080210a46dd40419d7a014c36487670d4d00ce1b0802d801e12e425b805d012600b43e48e010bda4f1c70f8dfd07e612b43b087670f2e1edc029848d1c3619b42009644805b003c0198041005a19f432684010852111a020c033000a0104003800f0cf23aac7aa81110c9a07e401f840101162e3c04284471d9e013c02c8eff03360054036827f01e100ce0038005001e017c33c8eab02222e3c01993c71d9e3d6473c8eff013200ba02fc005001e017c01686f719564f1c11d8807100a1e940298099abf60e9a016c02d0009024e00380051eba1ec40168e2280bb001c002800f00ba57443f6802d1e5d0176002800f2b823832016c111005900f61468e18805b017c4054007837e006c002802d000e00f413b80a51df63b94753822501323b2a01ec01b0151001e0df8005005a044402e801b000e3ccc01e87710f020e92003c1bf000a00b4088805d06a63dd41d2877f0ede024c003405d80ba00b6016835306aa388a016c01b005902a611f8f4480bb00140df80a1299e006c25e84bb014a017477d80991d9614b413a8ee48133026400240a586a602b4788409982222e3a02ec2230cae0b1a01ec0931d963d041ad8b8f1c1900ce08881b8800f2e3c76d4005837e32fc26880a900ba0a8c01984b9096e03f40028007034a123c3d987b70f2e1d9c017831b024a) (q (ReplayFast.packedGroup 6 0x13e029801b061601441868027009e37b45fa8141013e0b94015809b0126316204fc01b061a009c1858bf5060635fc6f88d57012305040b08627057643ec07b404f80a6006c185804f05ca00ac18180910136027c056807d01263fa42b282cd2052577c80c409f804e30e2049c0ad0125026e00d830b23ad024600d830305ca00ac1858051004e0c4c6bb8c511a9e02b403e82bb1fa640640128e66809f006c1818053004e013c111809105862eda048c0271b6a009c6b081eb004e03d40aa8d32809f009c0568531009e30e2029c0271656006c186805305ca0c2c1818ac7165e152c0568b0100ba2c4415d95ad16421d5c2ce825280a7006c186835880a3006c186802700a2059c2628053033e07bc04881410eee477444780ad028636da048c01b061a0144029809105d205b2048c30d0606024458e8cc7163d024618181ef061a009c3bb8d811afe02b40a140838bfa1a7a029c01b06160172028c01b06060c2c186805100a61314013854280a713140138ab916ba2c6c072952880a3006c028839d061a131418586bd00a61d643e284cf0c3a588a029c2e5073a0c3418184c506160f6c2a580ad01062aa455e8aab00a60aec329874d05e21f140e380ca81070c340f7879d0d3a0404a948b0f01030604a8c405395522af45558b7b05362c8c21d8ab280a30e7435e801b06060c2c26281f3077a1f043de86ed0e461d4402880ad0a962d6c03e81a7243608e43ce81d127ce2e74166869d05e1014600d830306160b94017c30d0b61006e00d807b00420b945ff401b805e008404180bb004e026c0288053012208f42fa820b0036027c05a80a30102161c66540bb804e2b22051c0a3016b2b945748ad70c82189c3f981c908f1028e01380810d72161cac54081999a31fc06883bd02c2249c3e08b750e920b7c15d8080813f082c2fa80270d3205140f9809f014616ecb3385470f8231fc376874902c250e40ba40a383e603446688c7d02c2189c66f96ee813f009c22584152d2a0c7200dc0210106026c0288091013e006c7f4844b082a0d848c8401b8042020c04d80510122027c04880210892112c9e38401082a108c1f1801b1c2a1c343cb84fd2036493c1ad95d5249648fc04a80ed0811027e8cc844b082a0f8c27e925280a302b40284083805e020c04dc22305cd020e0418021004e046ca7a938109a2023405685a90026447c858927d038a0d92046c091047a03bc34183d08107020c088802101362ffc11e808593fa02b4467408389a65b9401780ad122901460138c09157e303460581f302850086010805105cd008602880210106097403d801305160212041c0510056008400a825d2cfe53d49c081af0146049c04682f5060e162c16380130d8e3714059405184ba020c028802f02350146041802100a2097409d802f0231020e12e80c3047a00840418113013e226c0b482e5016a12041df8387062e18d205ac25d00420b94061823d010605a4089809f1136095421c83870be100860618021016a0a7c11e832908a60d6c17140b58042009c05a8531053d02d60618021143204ec08c8293004e021434b80bb2a41021600a80a88043030c12e80270b2a1a2c18382eb0952014c00a8085270200840098a6d088a02ca042c68b061e005412e826f140a5ac4059405382d20b940138258806702b4018c03100a649cc20091950192446432682cd0c3600cc9204053819202d2018c085017e00c49398419082a0f8c326862d01b100c68ca80d30bea09b40429021232a00c42fa926f0c5a3854083817f00a61482069c7150ed202fc1f1808520424654018851301a60cb492640d38bea02fc20b826c817f02fc8ca826d019349bc04290212676258205fc0c924d64f1c88c83e9017d0326042862d01924f1c88c40c9827a03fc28d9195059a0c8c9204085810a07e48ca80c901a609b407fc64d01b349348ca9119059a49042f38033278a371427e825d0b8a1f7c1b640d3810a4464064924d07ee49ccb278b468193021488c91952ba2089a042c085082e49341f1802b007a088c8ca84fd01870974017408580864f1c6038106807b010c0428019008600f205fd64f24d902061828c8e805f00bc3668081004e2b243304081805e095401780c90102042c09885c481031b3400a802f022e00ac04080490df6087423a81d480df1afc059402f818600bc05f80c90056020406c84b105ca0c4406981d528aa05dc03740d38c36034a06cc02b05ca00bc06480bf2c8a134c08880d3823a086c5ba402f887200bc01580812cd21344bb3807f815a1bea037c0d9049e0752017c0bf018600ac04080cf05ca032401384d30222043c21c806f081202b4017805d0cce085c0a082aa80df00ac05f80c30622134c21c8081019e0b94064810f022200ac03f8081004e115c056805d0326199c37c82470556069403740c38056009c06d40bf817e03240158357022e034c11a94dd003e0c3c17283050c360474327863b0d5e04cc061840c81a70d5c015807f0102128c0698439077222fc00f84fb073608bc14840d389465472067c15705e6043c24140c98056009c06d8594818b06cc0f440a1979a1044563406faba242d4058908100de0b4c834406f825a5a62024c09b27e6028427280c50136012403780a10222090c17d89f8818b042c16440bf82220d42050c09b0092) (ReplayFast.packedGroup 6 0x193a031c321023e040c1fb83f51aea047c16b8102802b005427180630a2e004a00ac02d002a029c557809906be0eb200ac01500261652029d0a9034a444a009c0130bd20014029800b005a0b94347868709a6036c0d08b730b0a1624255844680a700b4172806b0342112a009c30d000a00b4a3581a105ca004c1d993110a324cbc008833514960a02009c1a108720c3415882eb0952004a016c07b061a014c027843f009e01ec187800500fa055c06b808b00e210f432684d1010212a4056802c810351ac05581e50bba0f74384407d809e5e4403dc07b009e014c21f807107dd01ee038859480a701c4029407983ce0bcc3eb80f280e3013c03985af000a0b9c038843f058e02b4a358afb0116233a035c00500d501d603d82e6805b10f421f946b024657bc12f401b8036001453b401b800207c403c80ad1a56360c9b08395293a4e9a00ac68b0b2e156c345853e801f30e418580ad060a0c3c03a800f2962158439b802b0c624c9c467400f86160c3c038801b187201c403a830b001e02b4013802b002a01f428c85cb03f5005600a8123005a0994130407d88b200c203ac0710bae30e200dcc09157e006c6074071987201cc03884d3087a0e3c0ff4071804e10fc05696c30116028460d8fd280db03140f34041801e01042ea406b87664c4401940678a76009c6a64063817a165201dc1150075005600a866280a714c4015805300bf00140504053815a4092000c009165e0004595806315b60154594806b05ca017c033805300b901ae0048b2f00022cac0318adb0aea16540569545158d019e0f784890aea062c34e851e80c7017c185805d00aa2ca4004819d165d017e1318055800a017c02a8b2300022cac0048b2f0d6a0c2c02e830317120b74588405f80122cbc02a8b2300c601742458adb00be0004595857500ce1f8c3f786050649019e0008b2b158e152c0048b2f0aea1ad4056857b0b820e3c1d0859f13e20734578406380022cac02f8ac70a9600245978adb0aea015459186b5015a181403187e30af617041c783a10b3e27c4a568af080c70024597800116561fbc1938653060a2c4202fc2e500022cac596854700122cbc02a8b230bf62b6c2ba80ad010d01560008b2b164202b421f8b2d084210e45924009861a0024563800101b50026186807b061a2b6c103800116562cb42a480ad23310006000830f00ba009c4f8830d15b602dc06b8307015a00243458a190b9e47dc2534009a10202c485a82d32a2241a2000cb2f004e0004594800900aa0b9404580a100be181421f8b2280bf02b4814405580122cbc01389f1015a2cb42fe805300ba05b4181812115b602dc85a4053860a05b2004c001165201cc578864d0c36593c21c84d3164a0e3c59085cd160100065978009033e0c2c1828adb1622014c23b848506822c8c02a800105762c02000c02706160c14518805f0322000420c830510f207140b686130082003c2e8405f9e860b2a02ac5fd165a0b9403d8ac680a7194c01389f103ea54342fe8b2d05ca014c15d80f080a7009c4f881f50d6e50bc3de87510a8215b432980ad05e20fec0e9824104d20304578838f26f9002601389f103ea2cbc02e9575076e1ef43df87512732002456d8303162211c4ad682d1280d00261db87bf27321adc01389f1015a02dc5c181d30011014600a875e80970014afb40438616055c05680430096003402784390696233a027c0ad04aa00be0988030805b46447f48361233100962d385a503321d0a011c0c71b160e5453e401b8d6e02b400d8021800a28ca00dc39f02f256a2009c635083d001600d8005071e004c04e949105ca0c2c18680270986008466e811b0d62045ca9e93b104fa0e4401180cf01d204d40ca850109d613cc68c81968043006c002838f00420c2c14781310606134c04f80492c9e0e3c39e4021800a004c04e82e503c2042c0104013800a0e3c111802b00c6019c07580a513f5001600d830b00a6013c00282e50606004c02f802e8027001400d8303013e0b94015804f061a009c04d8013015216d432681f71b9a03f40c190d08027001400d809b0606027c02a400585ce0014027805300360c2c02880130606009404f802d0a8e01560568472805b006c185806d0036014c00283031ac6194c69a80812a66050407b40138616004c6a88bef02c207ac0a083031af2194c04087550dda1d0410985f51db9004e18580830ffa1bfc3788013060605aa009c30d0cf605ec057806b02264e040b4823d01d611b4110400580360014181809e800b006c1818013009e014c185830d000a187c5fb8baf01c62eea002c01305ce006c02780530616014418681eb028200146a98d590d72151c0828d4b004a338477e4025804a0a3c09580cf004303b4046400580a607ac00982e700360c0c027830d000a056c6c0400580a6050400982e70446006c18582bb0302058418a81eb01ea03dc00286e901ba1d143a8828f05be0b8468a91110a56015427f4013809e014c00d830b061a0084181809f05ca00ac0098baf16da2eec15d80ad00fa4062009c09f05ca00ac07a81410126004c6128c2d0576310c88890e701aa060415d8161062a05040f5802d00ea01c428993190e221cec15780f90e9a1d6416f82e11a2a14ac27f409f845203b42e1402d9f9e061c016409385ca017e01580ad00bd))) (q (ReplayFast.packedGroup 5 0x10e4abf4017815a00441c78cf3004e038402a813f0dbe1bb49b08cd8801b004c177800d00a6288a006c00d002e095a023c5a1160a2cc414240438dc604fa020c6e50de604fc0eb8b5e807f166c05682868077000c59b400b815a16e2003c003008d0016056803b00920014001800b09e2001a01dc0490016006c48a400b80760162002c0ad0096001411e89fd00150016015804300060014220803f05ce0104162863f00de30e201fc303007d001600288a280c700140554023800a008a030c0050c89016e00285c680b300144054053800a53e2021c0052c7900fe00280d6807b00145104031800a290a017c00513d100b60028a40805300145174027800a292200fc00514e9006e00283ac80130c34004800323ee006c2e78a19060e129a004c01f061e2dd41838c83001231c40488c9e803f19340018b370d2217b4008401b804e00fa00cc003166e01dcaf48690802b000cadc4007800e233a009c0030b9d004600185d4801701244674003803e004c187801b2c3a004400c8519004e002c0478015005a2abc11e80030be5007e024801980260c3c00d88c52c3a006400f80ad002200a40a4825b06a60d340d14029804e549425a401f8036004401382a7000500560088027166a50ac0084003802a0034016823d00d2000c2f1807e800700540088017003600b4006823d042a5584009830f2c3a231400c85cb0bc603bc0c7823d00c2019412a834500d20c3c2f6864b0c6a10e4215806d000601aa00dc30b0025006600880270016552c1399646802b004c1858011004e00f42ac8059005a016c00c8013061e231400a801f05ca18640dd829109a60f7c001801a802b004400a802c802700b40088013002b0b9412a802e8027004c00a80430022009c0398078802b00440318015005210fc03980708053095400ac011005a00a400a81ec805300440098063006200a41f1825d004e00b4111807b2bee017403e83d314b213f4029407d80220844016407b80c600c4014891480e300442e5802700e204a4bd0850280e3004c00885cb0b1a05cc04480b280c7004c038801b002a00442c681a90b9651ac013800b005a1c2c31d838d113a17b42238429092a08ec0314071802251ac016801503da05ba00ac2e50059004e00a868b0025005600a8255005a0044013800b00e658740388519155e178c0478705047901c60568011002a172c0168073004e0b940b98071012a233a038c1df086215da017c1ed005d00560088015053a174a00ac5190022165c2d185d28023001400a931100e201ec28c8831066a4cbc0098011090e14f203dc0a7005a036c0a84071800a00541d9406b8a9a) (q (ReplayFast.packedGroup 4 0xec1c188ce801700040058085058d002e008838f007600540018009015a00142d78bff001630dc009882d017230bc608845504d20032005c009187600f4008838f13b61ef43e181470e5e1b84608800b185e014402d8305184d0006185805d000202b412e800f000a002400185af00be0064813901f1f7e406c40d8039045a01341ca80e101f5006605680030012017c813800f203e00147df830b00ba00042d78fe90a5e050402282030f0a015a007c0090b5e00640098025058e003c17340198012000c2bf800504fa006400987430fae01d45ba8009015a0014031801d157d00662bf8003000a286200bc02b001300140a3804f0076000c00985a30012005c0298532802f09f411e85ab01990036073804716660cec297822a8013004c008838f000602b400b800d08aa02e4004801f0042039c1348271008e0cec1154009802202b4009800308aa166c1c780df001209a4142873500860152004c0ad00220e3c00482e5193e31c400080410c4e1ffc7db400980123282006c003001a286401480190062009c57540198022134400c40298006003450c80ad007e00bc1728831005a00a42fe8097079a485c8ce9287216a00dc400403f8002009e00880170006003450c8061015a004c1c7813f0dbe1b6c376872f007e082c11e8b5f29ba) (ReplayFast.packedGroup 1 0x400180328003000400d40038046000600b8007000220c4001933b001202b4033400380060024002805f0069001e00580ad000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39155 : (runProg 6 (evenMask 217) (s39155,get4 s39155 0) p39155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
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
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h76 h82 h88 h90 h91 h92 h94 h96 h100 h102 h103 h108 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s39155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,Z6766,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4751,(R Z7380 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2165 108),(R Z5200 u103 103),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u26 Z2981 26),(R Z5963 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z179,(R Z4098 u76 76),(R (R Z6903 u82 82) u88 88),Z179⟩,⟨Z1130,(R (R Z4875 u38 38) u102 102),(R Z7563 u88 88),Z1130⟩,⟨Z2355,(R Z5351 u91 91),Z2355,Z2355⟩,⟨Z3208,Z6143,Z3208,Z3208⟩⟩,⟨⟨Z369,Z4250,Z7062,Z369⟩,⟨(R Z1499 u95 95),(R (R (R (R Z4982 u38 38) u76 76) u91 91) u102 102),(R Z7841 u116 116),(R Z1499 u95 95)⟩,⟨Z2541,(R (R Z5480 u38 38) u102 102),Z2541,Z2541⟩,⟨Z3458,(R Z6368 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),Z4508,(R Z7189 u82 82),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),Z5085,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2778 u38 38),Z5707,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3665,Z6632,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R Z6799 u88 88),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R Z4775 u38 38) u102 102),Z7444,(R Z969 u91 91)⟩,⟨Z2187,(R Z5241 u91 91),Z2187,Z2187⟩,⟨(R Z3017 u90 90),Z6016,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z227 65),Z4124,(R Z6943 u116 116),(R u65 Z227 65)⟩,⟨Z1188,Z4903,(R Z7630 u116 116),Z1188⟩,⟨Z2386,(R (R Z5389 u38 38) u102 102),Z2386,Z2386⟩,⟨(R u63 Z3241 63),(R Z6176 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4296,(R Z7093 u88 88),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5021 u38 38) u76 76) u102 102) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),(R (R (R Z5589 u38 38) u91 91) u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3506,Z6428,Z3506,Z3506⟩⟩,⟨⟨Z680,(R (R Z4614 u38 38) u102 102),(R Z7218 u82 82),Z680⟩,⟨(R u36 Z2049 36),(R (R Z5119 u91 91) u103 103),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2826 63),(R (R Z5804 u38 38) u102 102),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3708,(R Z6691 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,Z6848,(R u65 Z62 65)⟩,⟨Z1025,Z4797,(R Z7494 u88 88),Z1025⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5289 u103 103),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6063,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R Z272 u38 38),Z4164,(R Z6998 u116 116),(R Z272 u38 38)⟩,⟨(R u26 Z1242 26),(R Z4922 u76 76),Z7758,(R u26 Z1242 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5406,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z6227 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z471 26),Z4348,Z7137,(R u26 Z471 26)⟩,⟨(R u36 Z1772 36),(R Z5038 u76 76),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2660,(R Z5635 u91 91),Z2660,Z2660⟩,⟨Z3566,(R Z6559 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u94 Z716 94),Z4672,(R Z7265 u82 82),(R u94 Z716 94)⟩,⟨Z2104,(R (R Z5159 u38 38) u102 102),Z2104,Z2104⟩,⟨Z2881,(R Z5823 u103 103),Z2881,Z2881⟩,⟨Z3760,Z6718,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R Z6882 u116 116),(R u65 Z126 65)⟩,⟨Z1079,(R Z4835 u91 91),(R Z7538 u88 88),Z1079⟩,⟨Z2327,(R Z5319 u103 103),Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z6100,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4196,(R Z7037 u82 82),(R u15 Z309 15)⟩,⟨(R Z1364 u28 28),(R Z4946 u76 76),(R Z7794 u116 116),(R Z1364 u28 28)⟩,⟨(R u113 Z2525 113),(R Z5439 u91 91),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,Z6292,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z518 15),(R Z4458 u91 91),Z7168,(R u15 Z518 15)⟩,⟨(R u36 Z1834 36),Z5057,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2733 113),(R (R Z5677 u38 38) u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,Z6595,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),Z4730,(R (R Z7290 u82 82) u116 116),(R u79 Z748 79)⟩,⟨Z2135,Z5178,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z5859,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3826,Z6746,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,Z6777,(R u1 Z12 1)⟩,⟨Z887,Z4756,(R Z7395 u116 116),Z887⟩,⟨Z2170,Z5204,Z2170,Z2170⟩,⟨Z2992,(R Z5975 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4108 u76 76),(R Z6910 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1155,Z4886,Z7590,Z1155⟩,⟨Z2364,Z5358,Z2364,Z2364⟩,⟨(R u94 Z3213 94),Z6155,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z378,(R Z4262 u91 91),Z7072,Z378⟩,⟨(R u94 Z1536 94),(R (R Z4987 u76 76) u91 91),(R Z7852 u116 116),(R u94 Z1536 94)⟩,⟨(R u49 Z2545 49),(R Z5487 u103 103),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R Z6379 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z643,(R (R (R Z4592 u38 38) u102 102) u103 103),(R (R Z7199 u82 82) u116 116),Z643⟩,⟨Z1990,Z5090,Z1990,Z1990⟩,⟨Z2790,(R (R (R Z5792 u38 38) u102 102) u103 103),Z2790,Z2790⟩,⟨Z3680,(R Z6644 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3927,(R Z6805 u88 88),(R u65 Z34 65)⟩,⟨Z974,Z4782,(R Z7458 u116 116),Z974⟩,⟨(R u108 Z2217 108),Z5254,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3037 63),Z6024,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4128,(R Z6949 u88 88),(R u65 Z238 65)⟩,⟨Z1195,(R (R Z4908 u76 76) u91 91),Z7735,Z1195⟩,⟨(R Z2395 u102 102),(R Z5393 u103 103),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3254 127),(R Z6196 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4300,Z7100,(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),(R (R (R (R Z5617 u38 38) u91 91) u102 102) u103 103),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3524,Z6444,Z3524,Z3524⟩⟩,⟨⟨(R Z694 u30 30),(R Z4624 u103 103),(R Z7226 u82 82),(R Z694 u30 30)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5123 u91 91),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u127 Z2847 127),(R (R Z5808 u38 38) u102 102),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3721,Z6697,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4020 u103 103),Z6855,(R u65 Z68 65)⟩,⟨Z1048,(R (R Z4804 u38 38) u102 102),(R Z7500 u88 88),Z1048⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5297,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u92 Z3101 92),Z6071,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z281,Z4172,Z7007,Z281⟩,⟨(R (R Z1285 u90 90) u91 91),(R (R Z4929 u76 76) u103 103),(R Z7767 u116 116),(R (R Z1285 u90 90) u91 91)⟩,⟨(R Z2476 u44 44),Z5411,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3324,Z6244,Z3324,Z3324⟩⟩,⟨⟨(R u26 Z476 26),Z4366,Z7143,(R u26 Z476 26)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5044 u76 76),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2665,(R Z5640 u91 91),Z2665,Z2665⟩,⟨Z3575,Z6567,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z727 15),Z4700,(R Z7272 u82 82),(R u15 Z727 15)⟩,⟨Z2109,(R (R Z5163 u38 38) u102 102),Z2109,Z2109⟩,⟨Z2885,(R Z5832 u103 103),Z2885,Z2885⟩,⟨Z3764,(R Z6728 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4056 u76 76),(R Z6887 u88 88),(R u65 Z130 65)⟩,⟨Z1086,Z4842,(R Z7545 u88 88),Z1086⟩,⟨Z2338,Z5324,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z6111,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4218 u38 38) u102 102),(R Z7043 u82 82),(R u79 Z328 79)⟩,⟨Z1447,(R Z4950 u76 76),Z7802,Z1447⟩,⟨(R u113 Z2529 113),(R (R Z5445 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,Z6316,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z531 15),(R Z4468 u91 91),Z7172,(R u15 Z531 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5069,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2744 113),(R Z5685 u103 103),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,Z6603,Z3639,Z3639⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4735 u76 76),(R Z7313 u88 88),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z2143,Z5183,Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z5866,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,(R (R Z6750 u82 82) u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z6786,(R u65 Z21 65)⟩,⟨Z940,Z4763,(R Z7404 u88 88),Z940⟩,⟨(R u108 Z2174 108),(R (R Z5213 u38 38) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3003,Z5996,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z200 1),(R Z4112 u76 76),(R Z6916 u82 82),(R u1 Z200 1)⟩,⟨Z1174,Z4893,Z7608,Z1174⟩,⟨Z2371,Z5362,Z2371,Z2371⟩,⟨(R Z3224 u128 128),Z6163,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z392,(R (R Z4277 u38 38) u102 102),(R Z7082 u88 88),Z392⟩,⟨(R u94 (R Z1551 u90 90) 94),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2549 49),Z5498,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R (R Z6391 u88 88) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4598 u38 38) u102 102),(R (R Z7205 u82 82) u88 88),(R u79 Z648 79)⟩,⟨(R u36 Z2035 36),Z5096,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2801,(R (R Z5796 u38 38) u102 102),Z2801,Z2801⟩,⟨Z3686,Z6659,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3980,Z6839,(R u1 Z38 1)⟩,⟨Z982,Z4787,(R Z7471 u116 116),Z982⟩,⟨(R u108 Z2224 108),(R (R Z5278 u38 38) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3056 127),Z6032,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z249,Z4141,(R (R Z6956 u88 88) u116 116),Z249⟩,⟨(R Z1204 u32 32),(R Z4914 u76 76),Z7740,(R Z1204 u32 32)⟩,⟨(R Z2399 u102 102),Z5397,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z6204 u82 82),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4306,Z7106,(R u65 Z446 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5029 u76 76) u103 103),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2633 113),(R (R (R Z5621 u38 38) u91 91) u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z6536,Z3538,Z3538⟩⟩,⟨⟨Z702,(R Z4640 u103 103),(R Z7253 u82 82),Z702⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5129 u38 38) u102 102),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2866,(R (R Z5812 u38 38) u102 102),Z2866,Z2866⟩,⟨Z3741,(R Z6707 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R Z6866 u116 116),(R u1 Z91 1)⟩,⟨Z1064,Z4812,(R Z7527 u88 88),Z1064⟩,⟨Z2301,Z5307,Z2301,Z2301⟩,⟨(R u63 Z3127 63),Z6079,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z294,Z4176,(R Z7019 u116 116),Z294⟩,⟨(R u26 Z1298 26),(R Z4935 u76 76),Z7775,(R u26 Z1298 26)⟩,⟨(R u108 Z2491 108),Z5415,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3372,Z6260,Z3372,Z3372⟩⟩,⟨⟨Z503,(R (R (R Z4434 u38 38) u91 91) u102 102),Z7154,Z503⟩,⟨(R u36 Z1819 36),(R Z5048 u76 76),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2700,(R Z5648 u91 91),Z2700,Z2700⟩,⟨Z3589,Z6575,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z731 15),Z4712,(R Z7277 u82 82),(R u15 Z731 15)⟩,⟨Z2115,(R Z5168 u103 103),Z2115,Z2115⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z5837 u103 103),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z3773,Z6732,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4070 u76 76) u91 91),Z6893,(R u36 Z150 36)⟩,⟨Z1095,Z4847,(R Z7550 u88 88),Z1095⟩,⟨Z2344,(R (R (R Z5343 u38 38) u91 91) u102 102),Z2344,Z2344⟩,⟨Z3185,Z6119,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z343 79),Z4228,(R Z7049 u82 82),(R u79 Z343 79)⟩,⟨(R Z1470 u30 30),(R (R (R Z4957 u38 38) u76 76) u102 102),Z7817,(R Z1470 u30 30)⟩,⟨(R u113 Z2533 113),Z5453,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,(R Z6340 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z586 u28 28),Z4486,(R Z7178 u82 82),(R Z586 u28 28)⟩,⟨(R Z1892 u38 38),(R Z5075 u91 91),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2762,Z5695,Z2762,Z2762⟩,⟨Z3645,Z6615,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4742 u38 38) u76 76) u102 102),Z7353,(R u15 Z763 15)⟩,⟨Z2153,Z5189,Z2153,Z2153⟩,⟨(R u113 Z2958 113),Z5872,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3854,(R Z6756 u82 82),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z6793 u88 88),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),Z4767,Z7416,(R Z964 u91 91)⟩,⟨(R u108 Z2178 108),Z5219,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3013 u90 90),Z6004,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4118 u76 76),(R Z6932 u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4899,Z7617,(R (R Z1180 u88 88) u95 95)⟩,⟨Z2378,(R (R Z5385 u38 38) u102 102),Z2378,Z2378⟩,⟨(R u63 Z3235 63),Z6168,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4282 u103 103),(R Z7088 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1659,(R Z4998 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2573 113),Z5505,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,Z6412,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4606 u38 38) u102 102),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u79 Z659 79)⟩,⟨Z2039,Z5100,Z2039,Z2039⟩,⟨(R Z2805 u102 102),(R (R Z5800 u38 38) u102 102),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3701,Z6667,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3988,Z6844,(R u1 Z42 1)⟩,⟨(R Z996 u28 28),Z4793,(R Z7486 u116 116),(R Z996 u28 28)⟩,⟨(R u108 Z2269 108),(R (R Z5282 u38 38) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3073,Z6044,Z3073,Z3073⟩⟩,⟨⟨Z268,(R (R Z4154 u38 38) u102 102),Z6969,Z268⟩,⟨Z1235,(R Z4918 u76 76),(R Z7751 u116 116),Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5401,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6219 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4334 u38 38) u102 102),Z7133,(R u65 Z452 65)⟩,⟨(R Z1763 u102 102),(R (R Z5033 u76 76) u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2645 u116 116),(R (R Z5628 u91 91) u103 103),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3546,Z6547,Z3546,Z3546⟩⟩,⟨⟨Z706,Z4652,(R Z7258 u82 82),Z706⟩,⟨Z2089,Z5136,Z2089,Z2089⟩,⟨Z2877,(R (R Z5816 u38 38) u102 102),Z2877,Z2877⟩,⟨Z3749,Z6713,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,Z6873,(R u65 Z115 65)⟩,⟨Z1074,(R Z4831 u91 91),(R Z7532 u88 88),Z1074⟩,⟨Z2315,Z5311,Z2315,Z2315⟩,⟨(R u127 Z3151 127),(R Z6091 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4186,Z7033,(R Z298 u102 102)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z4940 u76 76),Z7783,(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u49 Z2514 49),(R (R (R Z5434 u38 38) u91 91) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,Z6280,Z3380,Z3380⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4448 u91 91),Z7159,(R (R Z509 u76 76) u90 90)⟩,⟨(R u36 Z1825 36),(R Z5053 u76 76),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2719 49),(R Z5652 u91 91),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z6587,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z737 15),Z4720,(R Z7282 u82 82),(R u15 Z737 15)⟩,⟨Z2130,Z5174,Z2130,Z2130⟩,⟨(R u49 Z2920 49),Z5851,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,Z6739,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R (R Z4086 u38 38) u76 76) u102 102),Z6899,(R u36 Z159 36)⟩,⟨Z1112,(R (R Z4870 u38 38) u102 102),(R Z7555 u88 88),Z1112⟩,⟨Z2349,(R Z5347 u91 91),Z2349,Z2349⟩,⟨(R Z3200 u30 30),Z6135,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z357,Z4238,(R Z7054 u88 88),Z357⟩,⟨(R u94 Z1480 94),(R Z4963 u76 76),(R Z7830 u116 116),(R u94 Z1480 94)⟩,⟨(R u113 Z2537 113),(R (R Z5476 u38 38) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z6351 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4496,(R (R Z7185 u82 82) u116 116),(R (R Z590 u28 28) u44 44)⟩,⟨Z1897,Z5081,Z1897,Z1897⟩,⟨(R Z2774 u38 38),Z5703,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3656,Z6623,Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4747 u76 76),Z7363,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2159 u44 44),Z5193,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u26 Z2972 26),Z5955,(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3861,(R (R Z6761 u82 82) u116 116),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,Z6769,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4752,Z7382,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2166 108),Z5201,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u26 Z2983 26),(R Z5964 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4100 u76 76),(R Z6904 u82 82),(R Z188 u76 76)⟩,⟨Z1135,(R Z4879 u103 103),(R (R Z7564 u88 88) u116 116),Z1135⟩,⟨Z2358,(R (R Z5354 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u94 Z3210 94),Z6144,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z372,Z4252,(R Z7065 u116 116),Z372⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R (R Z4983 u76 76) u91 91) u103 103),(R Z7849 u116 116),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u49 Z2542 49),(R Z5481 u103 103),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z6371 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),Z4510,(R Z7192 u82 82),(R u15 Z622 15)⟩,⟨Z1978,Z5086,Z1978,Z1978⟩,⟨(R Z2779 u38 38),(R (R (R Z5789 u38 38) u102 102) u103 103),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3666,Z6639,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3895,(R Z6802 u88 88),(R u65 Z30 65)⟩,⟨Z970,(R Z4776 u103 103),Z7446,Z970⟩,⟨Z2189,(R Z5243 u91 91),Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R Z6019 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4125,Z6944,(R u65 Z232 65)⟩,⟨Z1189,(R Z4904 u76 76),(R Z7631 u116 116),Z1189⟩,⟨Z2387,(R Z5390 u103 103),Z2387,Z2387⟩,⟨(R u63 Z3242 63),(R (R Z6179 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4297,(R Z7094 u88 88),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),(R Z5592 u91 91),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3510,Z6435,Z3510,Z3510⟩⟩,⟨⟨Z684,(R (R Z4616 u38 38) u102 102),(R Z7220 u82 82),Z684⟩,⟨Z2050,(R Z5120 u91 91),Z2050,Z2050⟩,⟨(R u127 Z2834 127),(R (R Z5805 u38 38) u102 102),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3710,(R Z6692 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4014 u38 38) u102 102),Z6849,(R u65 Z63 65)⟩,⟨Z1038,Z4798,(R Z7497 u88 88),Z1038⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5291 u103 103),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6064,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z273 u38 38),Z4166,Z6999,(R Z273 u38 38)⟩,⟨Z1280,(R (R Z4924 u76 76) u91 91),(R Z7763 u116 116),Z1280⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5407,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z6228 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z472,Z4352,Z7138,Z472⟩,⟨(R u36 Z1774 36),(R Z5039 u76 76),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u36 Z2661 36),(R Z5636 u91 91),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3569,(R Z6560 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u94 Z717 94),Z4676,(R (R Z7269 u82 82) u116 116),(R u94 Z717 94)⟩,⟨Z2105,(R (R Z5160 u38 38) u102 102),Z2105,Z2105⟩,⟨Z2882,(R Z5827 u103 103),Z2882,Z2882⟩,⟨Z3761,Z6721,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4050 u76 76),Z6883,(R u65 Z127 65)⟩,⟨Z1080,(R Z4836 u91 91),(R Z7539 u88 88),Z1080⟩,⟨Z2328,Z5320,Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z6103 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4202 u91 91),(R Z7038 u82 82),(R u15 Z315 15)⟩,⟨(R Z1366 u28 28),(R Z4947 u76 76),(R Z7795 u116 116),(R Z1366 u28 28)⟩,⟨(R u113 Z2526 113),(R Z5440 u91 91),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,(R Z6296 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z519 15),(R Z4460 u91 91),Z7169,(R u15 Z519 15)⟩,⟨(R u36 Z1837 36),Z5058,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2738 113),(R (R Z5678 u38 38) u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,Z6596,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z750 79),Z4732,(R (R Z7291 u82 82) u116 116),(R u79 Z750 79)⟩,⟨Z2136,Z5179,Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z5860,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3827,Z6747,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R Z6779 u88 88),(R u1 Z18 1)⟩,⟨Z917,(R (R Z4759 u38 38) u102 102),(R Z7396 u116 116),Z917⟩,⟨Z2171,Z5205,Z2171,Z2171⟩,⟨Z2994,Z5980,Z2994,Z2994⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4109 u76 76),(R Z6913 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z1167,Z4887,Z7596,Z1167⟩,⟨Z2367,Z5359,Z2367,Z2367⟩,⟨(R u94 Z3221 94),Z6156,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z380,(R Z4264 u91 91),Z7075,Z380⟩,⟨(R u96 (R u94 Z1540 94) 96),(R (R Z4988 u76 76) u91 91),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u49 Z2546 49),Z5488,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z6380 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4593 u38 38) u102 102),(R Z7200 u82 82),(R u79 Z645 79)⟩,⟨Z2001,(R (R Z5093 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2792,(R (R (R Z5793 u38 38) u102 102) u103 103),Z2792,Z2792⟩,⟨Z3682,Z6647,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z35,(R Z3974 u76 76),Z6809,Z35⟩,⟨Z976,Z4783,Z7459,Z976⟩,⟨(R u108 Z2218 108),Z5255,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3045 127),Z6027,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4132,(R Z6950 u88 88),(R u65 Z239 65)⟩,⟨Z1198,(R Z4909 u76 76),Z7737,Z1198⟩,⟨(R Z2396 u102 102),(R Z5394 u103 103),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3255 127),(R Z6199 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4302,Z7101,(R u65 Z437 65)⟩,⟨Z1712,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2609 49),(R (R (R Z5618 u38 38) u91 91) u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3525,Z6447,Z3525,Z3525⟩⟩,⟨⟨(R Z695 u30 30),(R Z4634 u103 103),(R Z7248 u82 82),(R Z695 u30 30)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5124 u91 91),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u127 Z2850 127),(R (R Z5809 u38 38) u102 102),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,Z6700,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R Z6860 u116 116),(R u65 Z70 65)⟩,⟨Z1051,Z4809,(R Z7522 u88 88),Z1051⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5299,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6072,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z284,Z4173,Z7008,Z284⟩,⟨(R Z1286 u90 90),(R Z4930 u76 76),Z7768,(R Z1286 u90 90)⟩,⟨(R Z2477 u44 44),Z5412,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,Z6255,Z3325,Z3325⟩⟩,⟨⟨(R u26 Z478 26),Z4368,Z7144,(R u26 Z478 26)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5045 u76 76),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u36 Z2666 36),(R Z5642 u91 91),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3577,Z6568,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z728 15),Z4706,(R Z7274 u82 82),(R u15 Z728 15)⟩,⟨Z2110,(R (R Z5164 u38 38) u102 102),Z2110,Z2110⟩,⟨Z2888,(R Z5834 u103 103),Z2888,Z2888⟩,⟨Z3765,Z6729,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z141,(R Z4058 u76 76),Z6888,Z141⟩,⟨Z1088,Z4844,(R Z7546 u88 88),Z1088⟩,⟨Z2340,Z5325,Z2340,Z2340⟩,⟨Z3175,Z6112,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4220 u38 38) u102 102),(R Z7044 u82 82),(R u79 Z331 79)⟩,⟨Z1467,(R Z4951 u76 76),Z7814,Z1467⟩,⟨(R u113 Z2530 113),Z5450,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,Z6323,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4478 u38 38) u102 102),(R Z7173 u82 82),(R u79 Z551 79)⟩,⟨Z1871,Z5070,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z5686 u103 103),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,Z6604,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z759 15),(R Z4736 u76 76),(R (R Z7317 u88 88) u116 116),(R u15 Z759 15)⟩,⟨Z2144,Z5184,Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z5869,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3831,(R Z6751 u82 82),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R Z6790 u116 116),(R u65 Z22 65)⟩,⟨Z941,Z4764,(R (R Z7408 u88 88) u116 116),Z941⟩,⟨(R u108 Z2175 108),(R Z5214 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3005,Z5999,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z201 1),(R Z4114 u76 76),Z6922,(R u1 Z201 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4896,Z7611,(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2373 u38 38),(R (R (R Z5382 u38 38) u102 102) u103 103),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),Z6164,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4278 u38 38) u102 102),(R Z7085 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4994 u76 76) u103 103),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z5502,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R (R Z6392 u88 88) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4600 u38 38) u102 102),(R (R Z7206 u82 82) u88 88),(R u79 Z656 79)⟩,⟨(R u36 Z2036 36),Z5097,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2802 u102 102),(R (R Z5797 u38 38) u102 102),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3688,Z6660,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3982,Z6840,(R u1 Z39 1)⟩,⟨Z983,(R (R Z4790 u38 38) u102 102),Z7472,Z983⟩,⟨(R u108 Z2225 108),(R (R Z5279 u38 38) u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3061 127),(R Z6035 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z258,Z4142,(R Z6957 u88 88),Z258⟩,⟨(R Z1206 u32 32),(R Z4915 u76 76),(R Z7745 u116 116),(R Z1206 u32 32)⟩,⟨(R Z2400 u102 102),Z5398,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3265 63),(R Z6207 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4308,Z7128,(R u65 Z447 65)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5030 u76 76) u103 103),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2634 113),(R (R (R Z5622 u38 38) u91 91) u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,Z6539,Z3540,Z3540⟩⟩,⟨⟨(R u94 Z703 94),(R Z4644 u103 103),(R (R Z7254 u82 82) u116 116),(R u94 Z703 94)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5130 u103 103),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2871,(R (R Z5813 u38 38) u102 102),Z2871,Z2871⟩,⟨Z3742,(R Z6708 u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,Z6867,(R u1 Z92 1)⟩,⟨Z1070,(R Z4826 u91 91),(R (R Z7528 u88 88) u116 116),Z1070⟩,⟨Z2303,Z5308,Z2303,Z2303⟩,⟨(R u63 Z3128 63),Z6080,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4178,Z7020,(R Z295 u102 102)⟩,⟨(R u26 Z1308 26),(R Z4936 u76 76),Z7778,(R u26 Z1308 26)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5416,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3373,Z6264,Z3373,Z3373⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4436 u38 38) u91 91) u102 102),(R Z7155 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨(R u36 Z1821 36),(R Z5050 u76 76),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2706 49),(R Z5649 u91 91),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,Z6576,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z732 15),Z4714,(R Z7279 u82 82),(R u15 Z732 15)⟩,⟨Z2116,(R Z5169 u103 103),Z2116,Z2116⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z5843,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩,⟨Z3774,(R Z6734 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4072 u76 76) u91 91),Z6894,(R u36 Z154 36)⟩,⟨(R Z1101 u30 30),Z4848,(R Z7551 u88 88),(R Z1101 u30 30)⟩,⟨Z2345,(R (R Z5344 u91 91) u103 103),Z2345,Z2345⟩,⟨Z3189,Z6120,Z3189,Z3189⟩⟩,⟨⟨(R Z349 u103 103),Z4230,(R (R Z7050 u82 82) u116 116),(R Z349 u103 103)⟩,⟨(R Z1471 u30 30),(R (R Z4958 u76 76) u103 103),(R Z7820 u116 116),(R Z1471 u30 30)⟩,⟨(R u113 Z2534 113),(R (R (R Z5473 u38 38) u102 102) u103 103),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,Z6344,Z3439,Z3439⟩⟩,⟨⟨(R Z587 u44 44),Z4488,(R Z7179 u82 82),(R Z587 u44 44)⟩,⟨(R Z1893 u38 38),Z5076,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z5698,Z2764,Z2764⟩,⟨Z3649,Z6616,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4743 u76 76) u103 103),Z7356,(R u15 Z765 15)⟩,⟨Z2154,Z5190,Z2154,Z2154⟩,⟨Z2961,(R Z5886 u82 82),Z2961,Z2961⟩,⟨Z3858,(R Z6757 u82 82),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R Z6796 u88 88),(R u65 Z26 65)⟩,⟨(R Z965 u91 91),Z4768,(R Z7420 u116 116),(R Z965 u91 91)⟩,⟨Z2180,Z5220,Z2180,Z2180⟩,⟨(R Z3014 u90 90),Z6007,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4119 u76 76),Z6936,(R u65 Z221 65)⟩,⟨Z1183,Z4900,Z7622,Z1183⟩,⟨Z2380,(R (R Z5386 u38 38) u102 102),Z2380,Z2380⟩,⟨(R u63 Z3237 63),(R Z6171 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4284 u103 103),(R Z7089 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z5506,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,Z6416,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4608 u38 38) u102 102),(R (R Z7213 u82 82) u88 88),(R u79 Z660 79)⟩,⟨Z2040,Z5101,Z2040,Z2040⟩,⟨Z2806,(R (R Z5801 u38 38) u102 102),Z2806,Z2806⟩,⟨Z3703,Z6668,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u91 91),(R Z6845 u116 116),(R u1 Z43 1)⟩,⟨(R u92 Z1004 92),Z4794,(R Z7487 u116 116),(R u92 Z1004 92)⟩,⟨(R u108 Z2271 108),(R (R Z5283 u38 38) u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3092 u44 44),(R Z6047 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4156 u38 38) u102 102),Z6970,(R Z269 u38 38)⟩,⟨(R u26 Z1236 26),(R Z4919 u76 76),Z7753,(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5402,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6220 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z455,(R (R Z4336 u38 38) u102 102),(R Z7134 u116 116),Z455⟩,⟨Z1765,(R (R Z5034 u76 76) u103 103),Z1765,Z1765⟩,⟨(R u36 Z2653 36),(R (R Z5629 u91 91) u103 103),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3547,Z6548,Z3547,Z3547⟩⟩,⟨⟨(R u94 Z707 94),Z4656,(R (R Z7262 u82 82) u116 116),(R u94 Z707 94)⟩,⟨Z2095,Z5137,Z2095,Z2095⟩,⟨Z2878,(R Z5817 u103 103),Z2878,Z2878⟩,⟨Z3756,(R Z6714 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4042,(R Z6878 u116 116),(R u65 Z116 65)⟩,⟨Z1075,(R Z4832 u91 91),(R Z7535 u88 88),Z1075⟩,⟨Z2318,(R Z5314 u91 91),Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z6092 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4188,(R Z7034 u116 116),(R Z299 u102 102)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R Z4943 u38 38) u76 76) u102 102),Z7786,(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R u49 Z2515 49),(R (R Z5435 u91 91) u103 103),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R Z6283 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z510 u90 90),(R Z4452 u91 91),Z7161,(R Z510 u90 90)⟩,⟨(R u36 Z1828 36),(R Z5054 u76 76),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z5672 u38 38) u102 102) u103 103),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,Z6588,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z739 15),Z4722,(R (R Z7287 u82 82) u116 116),(R u15 Z739 15)⟩,⟨Z2131,Z5175,Z2131,Z2131⟩,⟨(R u49 Z2921 49),Z5852,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3814,Z6742,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4088 u38 38) u76 76) u102 102),Z6900,(R u36 Z160 36)⟩,⟨(R u94 Z1122 94),(R (R Z4872 u38 38) u102 102),(R Z7556 u88 88),(R u94 Z1122 94)⟩,⟨Z2351,(R Z5348 u91 91),Z2351,Z2351⟩,⟨(R Z3201 u30 30),Z6136,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z359,Z4240,Z7055,Z359⟩,⟨(R u94 Z1481 94),(R Z4964 u76 76),(R Z7831 u116 116),(R u94 Z1481 94)⟩,⟨(R u113 Z2538 113),(R (R Z5477 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,(R Z6363 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4498,(R Z7186 u82 82),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1918 u102 102) u103 103),Z5082,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2775,Z5704,Z2775,Z2775⟩,⟨Z3658,Z6624,Z3658,Z3658⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4748 u76 76),(R Z7367 u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2162 u44 44),(R Z5195 u91 91),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2977,Z5956,Z2977,Z2977⟩,⟨Z3862,(R Z6762 u82 82),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3869,Z6770,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4753,(R Z7385 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2167,Z5202,Z2167,Z2167⟩,⟨(R u26 Z2984 26),Z5968,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4104 u76 76),(R Z6907 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1153,(R Z4881 u103 103),(R (R Z7565 u88 88) u116 116),Z1153⟩,⟨Z2360,Z5356,Z2360,Z2360⟩,⟨Z3211,Z6147,Z3211,Z3211⟩⟩,⟨⟨Z375,Z4253,Z7067,Z375⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z4984 u76 76) u91 91),(R Z7850 u116 116),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2543 49),(R Z5484 u103 103),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,(R Z6372 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z630 15),Z4512,(R Z7193 u82 82),(R u15 Z630 15)⟩,⟨Z1980,Z5087,Z1980,Z1980⟩,⟨Z2781,(R (R (R Z5790 u38 38) u102 102) u103 103),Z2781,Z2781⟩,⟨Z3668,Z6640,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3907,(R (R Z6803 u88 88) u116 116),(R u65 Z31 65)⟩,⟨Z971,Z4780,(R Z7450 u116 116),Z971⟩,⟨(R Z2212 u44 44),(R Z5246 u91 91),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6020 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4126,Z6945,(R u65 Z233 65)⟩,⟨Z1192,(R Z4905 u76 76),Z7632,Z1192⟩,⟨Z2390,(R Z5391 u103 103),Z2390,Z2390⟩,⟨(R u63 Z3247 63),(R Z6184 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4298,Z7097,(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5594 u91 91),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,Z6436,Z3517,Z3517⟩⟩,⟨⟨Z689,(R (R Z4618 u38 38) u102 102),(R (R Z7224 u82 82) u116 116),Z689⟩,⟨(R Z2054 u38 38),(R Z5121 u91 91),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z5806 u38 38) u102 102),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3716,Z6695,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4016 u38 38) u102 102),(R Z6853 u116 116),(R u65 Z65 65)⟩,⟨Z1044,(R Z4800 u91 91),(R (R Z7498 u88 88) u116 116),Z1044⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5294,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6067,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z275,Z4169,Z7000,Z275⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4925 u76 76),Z7765,(R (R Z1282 u90 90) u91 91)⟩,⟨Z2454,Z5408,Z2454,Z2454⟩,⟨Z3321,(R Z6231 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z473 26),Z4356,Z7139,(R u26 Z473 26)⟩,⟨Z1783,(R Z5040 u76 76),Z1783,Z1783⟩,⟨(R u36 Z2663 36),(R Z5637 u91 91),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3572,Z6563,Z3572,Z3572⟩⟩,⟨⟨(R Z719 u80 80),Z4694,(R Z7270 u82 82),(R Z719 u80 80)⟩,⟨Z2107,(R (R Z5161 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2883,(R Z5828 u103 103),Z2883,Z2883⟩,⟨Z3762,Z6722,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4052 u76 76),(R Z6884 u82 82),(R u65 Z128 65)⟩,⟨Z1082,(R Z4837 u91 91),(R (R Z7543 u88 88) u116 116),Z1082⟩,⟨Z2329,Z5321,Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z6104 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4204 u91 91),(R (R Z7039 u82 82) u88 88),(R u15 Z318 15)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R Z4948 u76 76),Z7796,(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u113 Z2527 113),(R Z5441 u91 91),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3399,Z6311,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z524 15),(R Z4464 u91 91),(R Z7170 u116 116),(R u15 Z524 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z5064 u38 38) u102 102),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2739 113),(R (R Z5679 u38 38) u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z6599,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z751 79),(R Z4733 u76 76),(R Z7292 u82 82),(R u79 Z751 79)⟩,⟨Z2141,Z5180,Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z5861,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3828,(R Z6748 u82 82),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,Z6783,(R u65 Z19 65)⟩,⟨Z922,(R Z4760 u103 103),(R Z7401 u88 88),Z922⟩,⟨Z2172,Z5206,Z2172,Z2172⟩,⟨Z2997,Z5991,Z2997,Z2997⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4110 u76 76),(R (R Z6914 u82 82) u116 116),(R (R Z193 u76 76) u100 100)⟩,⟨Z1168,Z4888,Z7601,Z1168⟩,⟨(R Z2369 u38 38),Z5360,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3222 94),(R Z6159 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z383,Z4266,Z7080,Z383⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z4989 u76 76) u91 91),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u49 Z2547 49),Z5492,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z6387 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4594 u38 38) u102 102),(R Z7201 u82 82),(R u79 Z646 79)⟩,⟨Z2002,(R Z5094 u103 103),Z2002,Z2002⟩,⟨Z2794,(R (R (R Z5794 u38 38) u102 102) u103 103),Z2794,Z2794⟩,⟨Z3683,Z6648,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u76 76),(R Z6815 u116 116),(R u1 Z36 1)⟩,⟨Z977,Z4784,(R Z7465 u116 116),Z977⟩,⟨(R u108 Z2219 108),Z5257,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3049 127),Z6028,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z244,(R Z4138 u91 91),(R Z6952 u88 88),Z244⟩,⟨Z1201,(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z7738 u116 116),Z1201⟩,⟨Z2397,(R Z5395 u103 103),Z2397,Z2397⟩,⟨(R u127 Z3257 127),(R Z6200 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4303,(R Z7104 u116 116),(R u65 Z440 65)⟩,⟨(R Z1737 u38 38),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),(R (R (R Z5619 u38 38) u91 91) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3530,Z6448,Z3530,Z3530⟩⟩,⟨⟨(R Z696 u30 30),(R Z4636 u103 103),(R Z7250 u82 82),(R Z696 u30 30)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z5125 u91 91),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R Z2855 u103 103),(R (R Z5810 u38 38) u102 102),(R Z2855 u103 103),(R Z2855 u103 103)⟩,⟨Z3724,(R Z6703 u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4028,Z6862,(R Z87 u82 82)⟩,⟨Z1057,Z4810,(R Z7524 u88 88),Z1057⟩,⟨Z2295,Z5300,Z2295,Z2295⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6075,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨Z285,Z4174,Z7015,Z285⟩,⟨(R u26 Z1296 26),(R Z4933 u76 76),(R Z7773 u116 116),(R u26 Z1296 26)⟩,⟨Z2478,Z5413,Z2478,Z2478⟩,⟨Z3326,Z6256,Z3326,Z3326⟩⟩,⟨⟨Z481,(R Z4422 u91 91),(R Z7149 u116 116),Z481⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5046 u76 76),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u36 Z2667 36),(R Z5643 u91 91),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3578,Z6571,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z729 15),Z4708,(R (R Z7275 u82 82) u116 116),(R u15 Z729 15)⟩,⟨Z2112,(R Z5165 u103 103),Z2112,Z2112⟩,⟨(R (R Z2906 u116 116) u128 128),(R Z5835 u103 103),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩,⟨Z3767,Z6730,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z146,(R Z4060 u76 76),Z6891,Z146⟩,⟨Z1089,Z4845,(R Z7548 u88 88),Z1089⟩,⟨Z2342,Z5326,Z2342,Z2342⟩,⟨Z3177,(R Z6115 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z334 79),(R Z4222 u103 103),(R Z7046 u82 82),(R u79 Z334 79)⟩,⟨(R Z1468 u30 30),(R (R Z4953 u76 76) u91 91),(R Z7815 u116 116),(R Z1468 u30 30)⟩,⟨(R u113 Z2531 113),Z5451,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z6335,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4480 u38 38) u102 102),(R (R Z7174 u82 82) u88 88),(R u79 Z556 79)⟩,⟨Z1885,Z5072,Z1885,Z1885⟩,⟨Z2753,Z5690,Z2753,Z2753⟩,⟨Z3642,Z6607,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4738 u76 76) u91 91),(R Z7329 u116 116),(R u15 Z760 15)⟩,⟨Z2145,Z5187,Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z5870,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3832,(R Z6754 u82 82),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z6791,(R u65 Z23 65)⟩,⟨Z949,Z4765,(R Z7409 u88 88),Z949⟩,⟨(R u108 Z2176 108),Z5215,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3008,Z6000,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z211 1),(R Z4116 u76 76),(R Z6929 u116 116),(R u1 Z211 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4897,Z7614,(R (R Z1177 u88 88) u95 95)⟩,⟨Z2375,(R (R Z5383 u38 38) u102 102),Z2375,Z2375⟩,⟨(R u63 Z3233 63),Z6165,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4279 u38 38) u102 102),(R Z7086 u88 88),(R Z401 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4995 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z5503,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R Z6395 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4602 u38 38) u102 102),(R (R Z7208 u82 82) u88 88),(R u79 Z657 79)⟩,⟨(R u36 Z2037 36),Z5098,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2803 u102 102),(R (R Z5798 u38 38) u102 102),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3692,(R Z6663 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,Z6841,(R u1 Z40 1)⟩,⟨Z986,(R Z4791 u103 103),Z7473,Z986⟩,⟨Z2229,(R (R Z5280 u38 38) u102 102),Z2229,Z2229⟩,⟨(R Z3068 u91 91),(R Z6036 u82 82),(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨Z259,Z4143,(R Z6958 u88 88),Z259⟩,⟨(R Z1207 u32 32),(R Z4916 u76 76),Z7747,(R Z1207 u32 32)⟩,⟨Z2401,Z5399,Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z6211 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4310,Z7130,(R u65 Z449 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5031 u76 76) u103 103),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2635 113),(R (R (R Z5623 u38 38) u91 91) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z6540,Z3542,Z3542⟩⟩,⟨⟨Z704,(R Z4646 u103 103),(R Z7255 u82 82),Z704⟩,⟨Z2083,Z5134,Z2083,Z2083⟩,⟨Z2872,(R (R Z5814 u38 38) u102 102),Z2872,Z2872⟩,⟨Z3745,Z6711,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4036,Z6868,(R u1 Z100 1)⟩,⟨Z1071,(R (R (R Z4829 u38 38) u91 91) u102 102),(R Z7529 u88 88),Z1071⟩,⟨Z2304,Z5309,Z2304,Z2304⟩,⟨(R u63 Z3140 63),Z6087,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4182,Z7021,(R Z296 u102 102)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z4937 u76 76),(R Z7779 u116 116),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u49 Z2509 49),Z5417,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,Z6267,Z3375,Z3375⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4440 u91 91) u103 103),Z7156,(R Z507 u76 76)⟩,⟨(R u36 Z1822 36),(R Z5051 u76 76),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2707 49),(R Z5650 u91 91),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,Z6579,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z734 15),Z4716,(R (R Z7280 u82 82) u116 116),(R u15 Z734 15)⟩,⟨Z2121,(R Z5170 u103 103),Z2121,Z2121⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z5849,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩,⟨Z3794,Z6735,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4074 u76 76),Z6897,(R u36 Z156 36)⟩,⟨(R u94 Z1110 94),(R (R (R Z4868 u38 38) u102 102) u103 103),(R Z7553 u88 88),(R u94 Z1110 94)⟩,⟨Z2347,(R Z5345 u91 91),Z2347,Z2347⟩,⟨Z3194,Z6131,Z3194,Z3194⟩⟩,⟨⟨Z353,Z4232,(R Z7051 u82 82),Z353⟩,⟨(R u94 Z1478 94),(R Z4959 u76 76),(R Z7827 u116 116),(R u94 Z1478 94)⟩,⟨(R u113 Z2535 113),(R (R Z5474 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3445,Z6347,Z3445,Z3445⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4490,(R Z7180 u82 82),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1894 u38 38),(R (R Z5079 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,Z5700,Z2768,Z2768⟩,⟨Z3652,(R Z6619 u116 116),Z3652,Z3652⟩⟩,⟨⟨(R u15 Z767 15),(R Z4744 u76 76),(R Z7359 u116 116),(R u15 Z767 15)⟩,⟨Z2155,Z5191,Z2155,Z2155⟩,⟨Z2965,Z5914,Z2965,Z2965⟩,⟨Z3859,(R Z6758 u82 82),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R Z6797 u88 88),(R u65 Z27 65)⟩,⟨Z966,Z4769,Z7421,Z966⟩,⟨Z2181,Z5221,Z2181,Z2181⟩,⟨(R Z3015 u90 90),Z6008,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4120 u76 76),Z6937,(R u65 Z225 65)⟩,⟨Z1185,Z4901,(R Z7627 u116 116),Z1185⟩,⟨Z2381,(R (R Z5387 u38 38) u102 102),Z2381,Z2381⟩,⟨(R u63 Z3238 63),(R Z6172 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z406,Z4288,(R Z7091 u88 88),Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5507,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3501,Z6420,Z3501,Z3501⟩⟩,⟨⟨Z669,(R (R Z4610 u38 38) u102 102),(R (R Z7214 u82 82) u88 88),Z669⟩,⟨(R u36 Z2047 36),(R Z5115 u91 91),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2814 63),(R (R Z5802 u38 38) u102 102),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,Z6671,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4000 u91 91),Z6846,(R u1 Z44 1)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4795,Z7488,(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2274 108),(R (R Z5284 u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3093 u28 28),(R Z6048 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4158 u103 103),Z6992,(R Z270 u38 38)⟩,⟨(R u26 Z1238 26),(R Z4920 u76 76),Z7755,(R u26 Z1238 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5404,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z6223 u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z459,(R Z4340 u103 103),Z7135,Z459⟩,⟨(R u36 Z1770 36),(R (R Z5035 u76 76) u103 103),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2655 36),(R (R Z5630 u91 91) u103 103),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3563,Z6555,Z3563,Z3563⟩⟩,⟨⟨(R u94 Z714 94),Z4664,(R Z7263 u82 82),(R u94 Z714 94)⟩,⟨Z2096,(R (R (R Z5157 u38 38) u102 102) u103 103),Z2096,Z2096⟩,⟨Z2879,(R Z5818 u103 103),Z2879,Z2879⟩,⟨Z3758,Z6716,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,Z6880,(R u65 Z117 65)⟩,⟨Z1076,(R Z4833 u91 91),(R (R Z7536 u88 88) u116 116),Z1076⟩,⟨Z2319,Z5315,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6095,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,Z4190,(R Z7035 u116 116),Z300⟩,⟨Z1356,(R (R Z4944 u76 76) u103 103),(R Z7791 u116 116),Z1356⟩,⟨(R u49 Z2518 49),(R Z5436 u91 91),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,(R Z6284 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4454 u91 91),Z7162,(R (R Z511 u76 76) u90 90)⟩,⟨(R u36 Z1830 36),(R Z5055 u76 76),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2731 113),(R (R Z5675 u38 38) u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R Z6591 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z741 15),Z4724,(R Z7288 u82 82),(R u15 Z741 15)⟩,⟨Z2133,Z5176,Z2133,Z2133⟩,⟨(R u49 Z2927 49),Z5857,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3817,Z6744,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4092 u76 76) u103 103),(R Z6901 u82 82),(R u36 Z161 36)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4873 u38 38) u102 102),(R (R Z7561 u88 88) u116 116),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2352,(R Z5349 u91 91),Z2352,Z2352⟩,⟨(R Z3202 u30 30),Z6139,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z365,Z4242,Z7058,Z365⟩,⟨(R u94 Z1482 94),(R Z4965 u76 76),(R Z7837 u116 116),(R u94 Z1482 94)⟩,⟨(R u113 Z2539 113),(R (R Z5478 u38 38) u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3455,(R Z6364 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z618,Z4500,(R Z7187 u82 82),Z618⟩,⟨(R (R Z1919 u102 102) u103 103),Z5083,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2776 u38 38),Z5705,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3661,Z6628,Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4749 u76 76),Z7369,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2163 108),Z5196,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u26 Z2978 26),Z5959,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3863,(R Z6763 u82 82),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R Z6776 u116 116),(R u1 Z9 1)⟩,⟨(R u26 Z875 26),(R Z4755 u91 91),Z7387,(R u26 Z875 26)⟩,⟨Z2169,Z5203,Z2169,Z2169⟩,⟨Z2986,Z5972,Z2986,Z2986⟩⟩,⟨⟨(R Z190 u100 100),(R Z4106 u76 76),(R Z6908 u82 82),(R Z190 u100 100)⟩,⟨Z1154,(R Z4882 u103 103),(R Z7566 u88 88),Z1154⟩,⟨Z2361,Z5357,Z2361,Z2361⟩,⟨(R u94 Z3212 94),Z6148,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z377,Z4255,Z7069,Z377⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z4985 u76 76) u91 91),Z7851,(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2544 49),(R Z5486 u103 103),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z6375 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4590 u38 38) u102 102) u103 103),(R Z7195 u82 82),(R u15 Z634 15)⟩,⟨Z1989,(R Z5089 u91 91),Z1989,Z1989⟩,⟨Z2783,(R (R (R Z5791 u38 38) u102 102) u103 103),Z2783,Z2783⟩,⟨Z3670,(R Z6643 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3911,(R Z6804 u88 88),(R u65 Z32 65)⟩,⟨Z973,Z4781,Z7454,Z973⟩,⟨(R Z2214 u44 44),(R (R Z5249 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),Z6023,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4127,(R Z6946 u88 88),(R u65 Z237 65)⟩,⟨Z1194,(R Z4906 u76 76),Z7734,Z1194⟩,⟨Z2393,(R Z5392 u103 103),Z2393,Z2393⟩,⟨(R u127 Z3253 127),(R Z6195 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4299,Z7098,(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5595 u91 91),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3519,(R Z6440 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4620 u38 38) u102 102),(R Z7225 u82 82),(R Z692 u30 30)⟩,⟨Z2076,(R Z5122 u91 91),Z2076,Z2076⟩,⟨(R u127 Z2841 127),(R (R Z5807 u38 38) u102 102),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3719,Z6696,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4018 u103 103),Z6854,(R u65 Z66 65)⟩,⟨Z1046,Z4801,(R Z7499 u88 88),Z1046⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5295,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3100 108),Z6068,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z276,Z4170,(R Z7006 u116 116),Z276⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R (R Z4928 u38 38) u76 76) u102 102),(R Z7766 u116 116),(R (R Z1283 u90 90) u91 91)⟩,⟨(R Z2475 u44 44),Z5410,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3323,(R Z6232 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z475 26),Z4364,(R Z7142 u116 116),(R u26 Z475 26)⟩,⟨Z1791,(R Z5041 u76 76),Z1791,Z1791⟩,⟨(R u36 Z2664 36),(R Z5639 u91 91),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3574,Z6564,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z726 15),Z4696,(R Z7271 u82 82),(R u15 Z726 15)⟩,⟨Z2108,(R (R Z5162 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2884,(R Z5831 u103 103),Z2884,Z2884⟩,⟨Z3763,Z6724,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4054 u76 76),Z6886,(R u65 Z129 65)⟩,⟨Z1083,(R (R Z4840 u38 38) u102 102),(R Z7544 u88 88),Z1083⟩,⟨Z2331,Z5323,Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z6108,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4206,(R Z7040 u82 82),(R u15 Z320 15)⟩,⟨(R u92 (R (R (R Z1444 u76 76) u90 90) u91 91) 92),(R Z4949 u76 76),(R Z7800 u116 116),(R u92 (R (R (R Z1444 u76 76) u90 90) u91 91) 92)⟩,⟨(R u113 Z2528 113),(R Z5442 u91 91),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,Z6312,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z525 15),(R Z4466 u91 91),(R Z7171 u116 116),(R u15 Z525 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5066,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2743 113),(R Z5683 u103 103),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,Z6600,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z755 79),(R Z4734 u76 76),(R Z7304 u116 116),(R u79 Z755 79)⟩,⟨Z2142,Z5181,Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z5865,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,(R Z6749 u82 82),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,Z6784,(R u65 Z20 65)⟩,⟨Z934,Z4761,(R Z7402 u88 88),Z934⟩,⟨(R u108 Z2173 108),Z5207,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3002,Z5992,Z3002,Z3002⟩⟩,⟨⟨Z194,(R Z4111 u76 76),(R Z6915 u82 82),Z194⟩,⟨Z1171,Z4892,Z7604,Z1171⟩,⟨(R Z2370 u38 38),Z5361,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3223 94),(R Z6160 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z386,Z4268,Z7081,Z386⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z4990 u76 76) u91 91),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2548 49),Z5493,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,(R Z6388 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4596 u38 38) u102 102),(R (R Z7202 u82 82) u88 88),(R u79 Z647 79)⟩,⟨Z2030,Z5095,Z2030,Z2030⟩,⟨(R Z2800 u102 102),(R (R (R Z5795 u38 38) u102 102) u103 103),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3684,Z6649,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3978,Z6817,(R u1 Z37 1)⟩,⟨Z980,(R Z4786 u91 91),Z7470,Z980⟩,⟨(R u108 Z2223 108),(R (R (R Z5277 u38 38) u102 102) u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3050 127),Z6031,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,(R Z4140 u91 91),(R Z6955 u88 88),Z247⟩,⟨(R Z1203 u32 32),(R (R Z4913 u76 76) u103 103),Z7739,(R Z1203 u32 32)⟩,⟨(R Z2398 u102 102),(R Z5396 u103 103),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3260 127),(R Z6203 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4304,Z7105,(R u65 Z441 65)⟩,⟨Z1758,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1758,Z1758⟩,⟨(R u113 Z2632 113),(R (R (R Z5620 u38 38) u91 91) u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z6535,Z3536,Z3536⟩⟩,⟨⟨(R Z697 u30 30),(R Z4638 u103 103),(R Z7251 u82 82),(R Z697 u30 30)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5126 u91 91),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2859,(R (R Z5811 u38 38) u102 102),Z2859,Z2859⟩,⟨Z3735,(R Z6704 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z6865,Z88⟩,⟨Z1063,Z4811,(R Z7525 u88 88),Z1063⟩,⟨Z2300,Z5304,Z2300,Z2300⟩,⟨Z3124,Z6076,Z3124,Z3124⟩⟩,⟨⟨Z287,Z4175,Z7018,Z287⟩,⟨(R u26 Z1297 26),(R Z4934 u76 76),Z7774,(R u26 Z1297 26)⟩,⟨(R Z2479 u44 44),Z5414,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3328,Z6259,Z3328,Z3328⟩⟩,⟨⟨Z492,(R Z4424 u91 91),Z7151,Z492⟩,⟨(R Z1817 u103 103),(R Z5047 u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2669,(R Z5647 u91 91),Z2669,Z2669⟩,⟨Z3579,Z6572,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z730 15),Z4710,(R Z7276 u82 82),(R u15 Z730 15)⟩,⟨Z2113,(R Z5167 u103 103),Z2113,Z2113⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z5836 u103 103),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩,⟨Z3769,(R Z6731 u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4064 u76 76),Z6892,(R u36 Z148 36)⟩,⟨Z1092,Z4846,(R (R Z7549 u88 88) u116 116),Z1092⟩,⟨Z2343,(R Z5340 u91 91),Z2343,Z2343⟩,⟨Z3183,(R Z6116 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z340 79),(R Z4224 u103 103),(R Z7047 u82 82),(R u79 Z340 79)⟩,⟨(R Z1469 u30 30),(R Z4954 u76 76),(R Z7816 u116 116),(R Z1469 u30 30)⟩,⟨(R u113 Z2532 113),Z5452,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3436,Z6336,Z3436,Z3436⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4482 u103 103),(R Z7175 u82 82),(R (R Z562 u76 76) u91 91)⟩,⟨Z1886,Z5073,Z1886,Z1886⟩,⟨Z2755,Z5691,Z2755,Z2755⟩,⟨Z3644,Z6608,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z762 15),(R Z4739 u76 76),Z7331,(R u15 Z762 15)⟩,⟨Z2146,Z5188,Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z5871,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3847,(R Z6755 u82 82),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z6792,(R u65 Z24 65)⟩,⟨Z950,Z4766,(R Z7410 u88 88),Z950⟩,⟨(R u108 Z2177 108),Z5218,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3012,Z6003,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z212 1),(R Z4117 u76 76),Z6930,(R u1 Z212 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4898,Z7616,(R (R Z1179 u88 88) u95 95)⟩,⟨Z2377,(R (R Z5384 u38 38) u102 102),Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z6167,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4280 u38 38) u102 102),(R Z7087 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4996 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z5504,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R Z6399 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4604 u38 38) u102 102),(R (R Z7211 u82 82) u88 88),(R u79 Z658 79)⟩,⟨Z2038,Z5099,Z2038,Z2038⟩,⟨(R Z2804 u102 102),(R (R Z5799 u38 38) u102 102),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3697,(R Z6664 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3986,Z6842,(R u1 Z41 1)⟩,⟨Z989,Z4792,(R Z7483 u116 116),Z989⟩,⟨Z2241,(R (R Z5281 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3071,Z6040,Z3071,Z3071⟩⟩,⟨⟨Z261,Z4144,Z6961,Z261⟩,⟨(R Z1208 u32 32),(R Z4917 u76 76),Z7750,(R Z1208 u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5400,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6212 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4312,Z7131,(R u65 Z450 65)⟩,⟨(R Z1762 u100 100),(R (R Z5032 u76 76) u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2636 113),(R (R (R Z5624 u38 38) u91 91) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3545,Z6543,Z3545,Z3545⟩⟩,⟨⟨(R u94 Z705 94),(R Z4648 u103 103),(R Z7256 u82 82),(R u94 Z705 94)⟩,⟨Z2084,Z5135,Z2084,Z2084⟩,⟨Z2875,(R (R Z5815 u38 38) u102 102),Z2875,Z2875⟩,⟨Z3746,Z6712,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4038,Z6870,(R u1 Z104 1)⟩,⟨Z1072,(R (R Z4830 u91 91) u103 103),(R Z7530 u88 88),Z1072⟩,⟨Z2312,Z5310,Z2312,Z2312⟩,⟨Z3149,Z6088,Z3149,Z3149⟩⟩,⟨⟨(R Z297 u102 102),Z4184,Z7026,(R Z297 u102 102)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R Z4939 u76 76) u91 91),Z7781,(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R u49 Z2510 49),(R Z5431 u91 91),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z6272,Z3378,Z3378⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4444 u91 91),Z7157,(R (R Z508 u76 76) u90 90)⟩,⟨(R u36 Z1824 36),(R Z5052 u76 76),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2717 49),(R Z5651 u91 91),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3594,Z6580,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z735 15),Z4718,(R Z7281 u82 82),(R u15 Z735 15)⟩,⟨Z2125,(R Z5171 u103 103),Z2125,Z2125⟩,⟨Z2912,Z5850,Z2912,Z2912⟩,⟨Z3810,Z6738,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z158,(R Z4076 u76 76),(R Z6898 u116 116),Z158⟩,⟨(R u94 Z1111 94),(R (R Z4869 u38 38) u102 102),(R (R Z7554 u88 88) u116 116),(R u94 Z1111 94)⟩,⟨Z2348,(R Z5346 u91 91),Z2348,Z2348⟩,⟨(R Z3199 u30 30),Z6132,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z356,Z4236,(R Z7052 u82 82),Z356⟩,⟨(R u94 Z1479 94),(R Z4962 u76 76),Z7829,(R u94 Z1479 94)⟩,⟨(R u113 Z2536 113),(R (R Z5475 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z6348,Z3451,Z3451⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4494,(R Z7181 u82 82),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1896 u38 38),(R Z5080 u103 103),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2771,Z5702,Z2771,Z2771⟩,⟨Z3654,(R Z6620 u116 116),Z3654,Z3654⟩⟩,⟨⟨Z811,(R Z4746 u76 76),Z7361,Z811⟩,⟨Z2156,Z5192,Z2156,Z2156⟩,⟨(R u26 Z2969 26),(R Z5942 u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3860,(R Z6760 u82 82),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R Z6798 u88 88),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z4772,Z7422,(R Z967 u91 91)⟩,⟨Z2182,(R (R (R Z5238 u38 38) u91 91) u102 102),Z2182,Z2182⟩,⟨(R Z3016 u90 90),Z6015,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z226 65),Z4122,Z6939,(R u65 Z226 65)⟩,⟨Z1186,Z4902,Z7629,Z1186⟩,⟨Z2384,(R (R Z5388 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R Z6175 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4294,(R (R Z7092 u88 88) u116 116),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z5508,Z2594,Z2594⟩,⟨Z3505,Z6423,Z3505,Z3505⟩⟩,⟨⟨Z671,(R (R Z4612 u38 38) u102 102),(R Z7217 u82 82),Z671⟩,⟨(R u36 Z2048 36),(R (R (R Z5118 u38 38) u91 91) u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2815 63),(R (R Z5803 u38 38) u102 102),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3706,Z6672,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,Z6847,(R u1 Z45 1)⟩,⟨Z1023,Z4796,(R Z7491 u88 88),Z1023⟩,⟨(R u108 Z2280 108),(R Z5288 u103 103),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6052,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4160 u103 103),Z6994,(R Z271 u38 38)⟩,⟨(R u26 Z1239 26),(R Z4921 u76 76),(R Z7756 u116 116),(R u26 Z1239 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5405,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R (R Z6224 u82 82) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z465 26),Z4344,Z7136,(R u26 Z465 26)⟩,⟨(R u36 Z1771 36),(R Z5037 u76 76),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2657 36),(R (R Z5631 u91 91) u103 103),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3564,Z6556,Z3564,Z3564⟩⟩,⟨⟨Z715,Z4668,(R Z7264 u82 82),Z715⟩,⟨Z2102,(R (R Z5158 u38 38) u102 102),Z2102,Z2102⟩,⟨Z2880,(R Z5820 u103 103),Z2880,Z2880⟩,⟨Z3759,(R Z6717 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R Z6881 u116 116),(R u65 Z118 65)⟩,⟨Z1077,(R Z4834 u91 91),(R Z7537 u88 88),Z1077⟩,⟨Z2326,(R (R Z5318 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z6096,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4192,Z7036,(R u15 Z308 15)⟩,⟨(R Z1362 u28 28),(R Z4945 u76 76),Z7793,(R Z1362 u28 28)⟩,⟨(R u49 Z2524 49),(R Z5437 u91 91),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3394,Z6288,Z3394,Z3394⟩⟩,⟨⟨Z512,(R Z4456 u91 91),(R Z7167 u116 116),Z512⟩,⟨(R u36 Z1831 36),(R Z5056 u76 76),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2732 113),(R (R Z5676 u38 38) u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z6592 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),Z4726,(R Z7289 u82 82),(R u79 Z747 79)⟩,⟨Z2134,Z5177,Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z5858,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3823,(R Z6745 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z173,(R Z4096 u76 76),(R Z6902 u82 82),Z173⟩,⟨Z1129,(R (R Z4874 u38 38) u102 102),(R Z7562 u88 88),Z1129⟩,⟨Z2354,(R Z5350 u91 91),Z2354,Z2354⟩,⟨(R Z3203 u30 30),Z6140,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z366,Z4244,Z7059,Z366⟩,⟨(R u94 Z1483 94),(R (R Z4979 u76 76) u91 91),Z7839,(R u94 Z1483 94)⟩,⟨(R u113 Z2540 113),(R (R Z5479 u38 38) u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z6367 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z619 15),Z4506,(R (R Z7188 u82 82) u88 88),(R u15 Z619 15)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5084,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z2777 u38 38),Z5706,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3663,Z6631,Z3663,Z3663⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4750 u76 76),(R Z7374 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z2164 108),(R (R Z5199 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u26 Z2980 26),Z5960,(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3864,(R Z6765 u88 88),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39155 ok39155)
