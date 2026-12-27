import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 882803388063301680) (lf 57349)) (node (lf 12953329821) (lf 8855256889685120040976) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 1080963973643862070) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 122608834625596) (lf 16040911055) (lf 16040911055))) (node (node (lf 1188963496839159814) (lf 107212047581200) (lf 1062970465587003452) (lf 1188963496839159814)) (node (lf 15839084684) (lf 954858784151683096) (lf 15839084684) (lf 15839084684)) (node (lf 14832804037) (lf 7896161339924160348238) (lf 14832804037) (lf 14832804037)) (node (lf 16577880279) (lf 1062924286098178056) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244966473436872716) (lf 1116982328255512604) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 7010591510958326464662) (lf 7600842270470639566876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763703452) (lf 945860934504169484) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105583) (lf 828739301277106188) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 1116998271643877440) (lf 10537361555) (lf 10537361555)) (node (lf 106115624272032) (lf 117659019165772) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528037642341) (lf 860288695038050342) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 8707773011286746021908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3359067) (lf 945863679390810160) (lf 1335435)) (node (lf 56628540203047) (lf 981863889644388368) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198023) (lf 1080966172667117626) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 1062972120760156228) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403029131) (lf 1116982327450206224) (lf 8707908146763358076998) (lf 10403029131)) (node (lf 1071961176664227982) (lf 954865381221548056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 860264503768612872) (lf 8120885333) (lf 8120885333)) (node (lf 17249018089) (lf 8117369107938839773192) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013707411) (lf 131952670957680) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 9150449837458353291292) (lf 136901614297257) (lf 136901614297257)) (node (lf 1925349) (lf 860285395295158292) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 8707773006888699510796) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 963886881576763476) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953868503918561476612) (lf 1135043456814514296) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712016101) (lf 105014769352746) (lf 16712016101) (lf 16712016101)) (node (lf 3162407) (lf 127550328537124) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 1062970465587003440) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 9150666003643397701648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102157552558725185994768402) (lf 1116998268757835840) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990835) (lf 1062972121162809418) (lf 1990835) (lf 1990835))) (node (node (lf 10537246859) (lf 105564055535640) (lf 10537246859) (lf 10537246859)) (node (lf 16308953267) (lf 117653516156952) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139091) (lf 882810539452432392) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 7305793433487435923464) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046450943836164) (lf 1135014320159031342) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 9298140883638609985564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 1062954525352886292) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 891794094777827348) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 819734300642705424) (lf 270363) (lf 270363)) (node (lf 15503909063) (lf 9298023799943902789678) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 122608700391472) (lf 16040943819) (lf 16040943819)) (node (lf 3195187) (lf 120952453562404) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 8707755016679445807160) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 100066832859160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820755) (lf 954876376337989708) (lf 6241820755) (lf 6241820755)) (node (lf 2040037) (lf 630578718649188360) (lf 2040037) (lf 2040037))) (node (node (lf 9731956875) (lf 136352529055768) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508503) (lf 1135024762163740696) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369941) (lf 105012755988492) (lf 8389369941) (lf 8389369941)) (node (lf 16980599021) (lf 8559955859918876213260) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282159239) (lf 981891933633462330) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465884) (lf 1135007172930797622) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047274535) (lf 111063492804644) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 891794094777925652) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 837761899331797008) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 9298239972726016966702) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980484331) (lf 1004418177570586674) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 1062977062656868388) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3375437) (lf 882806686598234160) (lf 286727)) (node (lf 319523) (lf 837748700628860944) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 7896161326730020814902) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 127558314950716) (lf 1974385) (lf 1974385))) (node (node (lf 11342520455) (lf 107213659176976) (lf 8117477227315245695044) (lf 11342520455)) (node (lf 61026184060971) (lf 1135002771930857496) (lf 61026184060971) (lf 61026184060971)) (node (lf 990909030104334484) (lf 9150548947436481200212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 828737101985349640) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 95668787241006) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 9297942725255005323292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1044940126306500620) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 8117396131735627300876) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 1135014321366990912) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 138549740404812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621361843598311524) (lf 882810541465698342) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522845) (lf 8707908119275567382548) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 909835981346619440) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 7896134284241535614992) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092016033906830) (lf 9298113878533520130106) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 1004418178912763974) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624270987) (lf 89620666875928) (lf 8560280157574954451026) (lf 13624270987)) (node (lf 62125695688721) (lf 1116994970222805016) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120885273) (lf 105012487553032) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315186360) (lf 7305739390291907379208) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013756563) (lf 819750800632234030) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184553) (lf 963856087936237596) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925351) (lf 122605479100436) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 81367081975828) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 1117010366271782998) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369674949) (lf 8855256906177794457646) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803241) (lf 1004411579963850794) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 909824986230177828) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 8560172053591711318066) (lf 13221601413)) (node (lf 128104447402121) (lf 819740897712504856) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092925651) (lf 7896161332227578953792) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 1044957723190165586) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 5100822552) (lf 10537246853) (lf 10537246853)) (node (lf 133603213598867) (lf 138546787221528) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 909832137216704520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 8560172030501967134728) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14295408787) (lf 878307492667850806) (lf 14295408787) (lf 14295408787)) (node (lf 855786745484361882) (lf 837765199477293102) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 105014769303588) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 1044916484390125588) (lf 3285391) (lf 3285391))) (node (node (lf 10551816850932691550222) (lf 927820693310210064) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630405) (lf 1135002771931103278) (lf 1630405) (lf 1630405)) (node (lf 15772246187) (lf 122609103093808) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 909834881834975268) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 8560280143281303289912) (lf 13355835527)) (node (lf 15772016811) (lf 113260972589080) (lf 15772016811) (lf 15772016811)) (node (lf 51132995624981) (lf 1080980466318344268) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072789) (lf 666607514862911496) (lf 2072789) (lf 2072789))) (node (node (lf 13892706443) (lf 107213659275292) (lf 13892706443) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 1135039055815114776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369885) (lf 860280996711710732) (lf 8389369885) (lf 8389369885)) (node (lf 17249050845) (lf 882782497342259212) (lf 17249050845) (lf 17249050845))) (node (node (lf 1677910037) (lf 1135009371618508858) (lf 1677910037) (lf 1677910037)) (node (lf 516151) (lf 1116994973444538426) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 120959097602084) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 1044916484390223892) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 1080956279210246160) (lf 1318945) (lf 1318945)) (node (lf 99740291233316286277107722) (lf 7822257256844736544822) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135039063399416036) (lf 882810542673657912) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 882796790993518630) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1044936275599491120) (lf 1138821)) (node (lf 1400995) (lf 7822284257551779889168) (lf 1400995) (lf 1400995)) (node (lf 12249052438445024641036) (lf 9298276005921082507318) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 70926084153393) (lf 1004413780731969604) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11342585993) (lf 837759150552727568) (lf 8707809066472044118084) (lf 11342585993)) (node (lf 91277957943850287122169870) (lf 927841584031383576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804116164807) (lf 8855419057754612645974) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 909801896485978120) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 720655664502898824) (lf 102265857007674) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 7084387479601361141788) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 105013292859412) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 1044912086343712780) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 131952334995532) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 1080980470076670036) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 1004413778718703654) (lf 16175145191) (lf 16175145191)) (node (lf 3490079) (lf 97859890708516) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 1062958370958917680) (lf 2483101701)) (node (lf 127004935774343) (lf 8855391997673941401616) (lf 127004935774343) (lf 127004935774343)) (node (lf 1974417) (lf 9150666026733141884986) (lf 1974417) (lf 1974417)) (node (lf 7986896979) (lf 1044957722384859206) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944059559947) (lf 11274838040) (lf 15944059559947) (lf 15944059559947)) (node (lf 1369155863667154960) (lf 954868679756480536) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 991257) (lf 860280996443275272) (lf 991257) (lf 991257)) (node (lf 8389615675) (lf 8560117987306438590472) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 95668450983982) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 1134992876326453276) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990891) (lf 1004411578487455764) (lf 1990891) (lf 1990891)) (node (lf 1056833) (lf 945837291111481364) (lf 1056833) (lf 1056833))) (node (node (lf 121506840682637) (lf 1135026965952036954) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834057990151) (lf 7822257252446690033710) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 1004418177033715754) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 909828284765110308) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 990893079265771576) (lf 1006706695)) (node (lf 127554691580040) (lf 927827290380009496) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953375891) (lf 8855401031261475225664) (lf 120410953375891) (lf 120410953375891)) (node (lf 2040051) (lf 1044957723861254236) (lf 2040051) (lf 2040051))) (node (node (lf 1140973575) (lf 116553870237720) (lf 1140973575) (lf 1140973575)) (node (lf 1466517) (lf 963886874261880856) (lf 1466517) (lf 1466517)) (node (lf 6241869909) (lf 990896930509520904) (lf 6241869909) (lf 6241869909)) (node (lf 70926889492541) (lf 8560199052099731406856) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 954848892909928580) (lf 1116999922186387510) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1080959579355742254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 122607492284452) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 7231952420594004721684) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 1080943082922508304) (lf 1564833) (lf 1564833)) (node (lf 1630345) (lf 8855392014166615818286) (lf 1630345) (lf 1630345)) (node (lf 68727060930661) (lf 122610311200816) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 1062957271447273508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 1044942872669356092) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 131952670539800) (lf 102816082649227) (lf 102816082649227)) (node (lf 5704818709) (lf 1080981565829988428) (lf 5704818709) (lf 5704818709)) (node (lf 8121147479) (lf 7453151213295266594824) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730988573316399126) (lf 864783497901375516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718491165) (lf 860288693293219852) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056891) (lf 1044912086343516172) (lf 1056891) (lf 1056891))) (node (node (lf 3825410069) (lf 107215269232704) (lf 3825410069) (lf 3825410069)) (node (lf 1564855) (lf 954868685393788992) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 129755190755364) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 8117450179329202356244) (lf 3277077) (lf 3277077))) (node (node (lf 270365) (lf 7084333429808762830864) (lf 270365) (lf 270365)) (node (lf 129207314768011) (lf 7822284278442500816950) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 1004418177973239864) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 7231952430489609371686) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 120952453562416) (lf 1138823)) (node (lf 1315106069256880132) (lf 9298023783451228373008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028197556295) (lf 9150449853951027707962) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242032) (lf 1004423676336767044) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5033271307) (lf 927848735286345744) (lf 8117477228414757322822) (lf 5033271307)) (node (lf 131403384971431) (lf 1116992771199516696) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951382) (lf 9298276023513268551766) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259417144) (lf 1062924286098276360) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422773267) (lf 11275624524) (lf 3422773267) (lf 3422773267)) (node (lf 12416639145) (lf 9150422815860589019164) (lf 12416639145) (lf 12416639145)) (node (lf 942187) (lf 860280997248581652) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 8560172032700990390284) (lf 1827007) (lf 1827007))) (node (node (lf 33537319477269) (lf 1117005970372755534) (lf 33537319477269) (lf 33537319477269)) (node (lf 1663171) (lf 1135024765116842070) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 1004423674323501094) (lf 15638257833) (lf 15638257833)) (node (lf 3227941) (lf 108856349163556) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 990907372917112880) (lf 4630618117)) (node (lf 127005875298439) (lf 9150548910053085855760) (lf 127005875298439) (lf 127005875298439)) (node (lf 63227757764691) (lf 954868679756578880) (lf 63227757764691) (lf 63227757764691)) (node (lf 7718199347) (lf 990902981514461258) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797105876965343236) (lf 100066497314840) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289920813158002606098) (lf 1116998268757737496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765561280206010400794) (lf 860285394489851912) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16980599019) (lf 909801896486076424) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182728842672787832836) (lf 1080971124630487086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67623924949035) (lf 8043744272225569259548) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990819) (lf 1004418175557320724) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 8707628896098669903892) (lf 17249018097) (lf 17249018097))) (node (node (lf 990879889489084564) (lf 1135043458626453624) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504384708614) (lf 864786791067549742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 105015708942384) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 1062950674377408548) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764852231) (lf 3539313) (lf 7748515317645549535288) (lf 4764852231)) (node (lf 1400875) (lf 1080949679992307736) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 9298140903429819285568) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980582629) (lf 1062977070374420584) (lf 16980582629) (lf 16980582629))) (node (node (lf 5301723147) (lf 119859854393368) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796967) (lf 1135023662652096536) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 1062954524547579912) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227422780) (lf 8707908112678497615880) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3691175955) (lf 878307492936286266) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 864791195288076342) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 107764957872164) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 8117396136133673811988) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 15637979273) (lf 8855401021365870575662) (lf 15637979273) (lf 15637979273)) (node (lf 13429788193594314408036) (lf 891817741525762098) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440955) (lf 1044946171204288548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 3473791) (lf 990902974870536252) (lf 9739988966106397196292)) (node (lf 1392780) (lf 837765192095219736) (lf 1392780) (lf 1392780)) (node (lf 121510330785941) (lf 1135026961187029068) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130803) (lf 74770012209160) (lf 16712130803) (lf 16712130803))) (node (node (lf 26939175837705) (lf 107212853313564) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669479) (lf 1116985077034582044) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053717661) (lf 891817738975625228) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 909804095509233676) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 963877535526600768) (lf 3959660571) (lf 3959660571)) (node (lf 70922862567473) (lf 1116998271979421760) (lf 70922862567473) (lf 70922862567473)) (node (lf 15503777959) (lf 105014500917286) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 8560181044298291658772) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 9150368766067990708240) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 9150449851752004452406) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 1062954527768805432) (lf 16175194319) (lf 16175194319)) (node (lf 3293509) (lf 882798990016774186) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 1044932977064558640) (lf 155653)) (node (lf 12953329809) (lf 9150404794865009737744) (lf 12953329809) (lf 12953329809)) (node (lf 59929625469003) (lf 1116992771199696950) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911023) (lf 122609640030268) (lf 16040911023) (lf 16040911023))) (node (node (lf 1188963496839159812) (lf 734172510832263184) (lf 1062977062656868412) (lf 1188963496839159812)) (node (lf 1933452) (lf 963865983540641816) (lf 1933452) (lf 1933452)) (node (lf 121510330671253) (lf 9150548944137946316878) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 6789149491433807593480) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244966473436872712) (lf 1116999920441557020) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653869361651925158) (lf 7822203199355556839452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297895580) (lf 1004418175020449804) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105567) (lf 7231952416195958210572) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 1116999922857476160) (lf 10537361547) (lf 10537361547)) (node (lf 140750441922744) (lf 119858042454092) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196226605860044900) (lf 1004403883113906214) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 8707809040083765051412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3391835) (lf 990899676335603760) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1080943082922934288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 1116994970222952506) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 909835989198389318) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 1116999919636250640) (lf 8560280153176907939914) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 963872580610506776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167513) (lf 1004379691844468744) (lf 5839167513) (lf 5839167513)) (node (lf 17249018041) (lf 8707664918298619166728) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161191059) (lf 136350717468792) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 9298023790048298139676) (lf 12953526441) (lf 12953526441)) (node (lf 1990885) (lf 860288693830090772) (lf 1990885) (lf 1990885)) (node (lf 1056893) (lf 8560280119092047478796) (lf 1056893) (lf 1056893))) (node (node (lf 85835946946058649289785356) (lf 1080980469741125716) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940561512599404548) (lf 6863008546213539004462) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835899561) (lf 882810541734133802) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211559) (lf 129749620228132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 1062977062656868400) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9298275985030361579536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 1135012667535753280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 990907379560972370) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720901) (lf 107215269134360) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550824083) (lf 119852807847960) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139083) (lf 1004410478170505224) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 7453367386077380771848) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046451145187332) (lf 837769597188259894) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 9150666010240467468316) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 1062972117538930708) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 909808493555744788) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 837748699420622864) (lf 270359) (lf 270359)) (node (lf 14430036103) (lf 954858784151928878) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 108864469516336) (lf 16040943787) (lf 16040943787)) (node (lf 3227955) (lf 127550328635428) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 8117477220718175928376) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 102265856147480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5704933445) (lf 963883575726948428) (lf 5704933445) (lf 5704933445)) (node (lf 2040021) (lf 8117197971152999383048) (lf 2040021) (lf 2040021))) (node (node (lf 9731956871) (lf 138549404860440) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 1117012562409111576) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 122604942032908) (lf 6241820701) (lf 6241820701)) (node (lf 16980599005) (lf 76969035464716) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642887) (lf 1080966176089964602) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 864793394311331898) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 122609103093796) (lf 7449927751) (lf 7449927751)) (node (lf 3375377) (lf 909808493555843092) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 864783497096069136) (lf 1564815) (lf 1564815)) (node (lf 58829174317131) (lf 9298276001523035996206) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177957) (lf 1004423675128807474) (lf 16175177957) (lf 16175177957)) (node (lf 3375425) (lf 801731996492890150) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 891813885987192880) (lf 155659)) (node (lf 352291) (lf 7896044212248988041232) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 9150539923744552026166) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 891820491177246788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 783715955024183312) (lf 8560199085085080240196) (lf 92918464454789)) (node (lf 61026184060967) (lf 837769590141796376) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 9298122900026426048596) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 74770817613832) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88520417976457) (lf 107214062026798) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 7084369465202851627036) (lf 1515577) (lf 1515577)) (node (lf 193522637176864) (lf 1044957718492545036) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 116553870311459) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 1117005968560816206) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098150) (lf 1004410480183771174) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359007) (lf 91262686642212) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3375457) (lf 945864778902454320) (lf 1089541)) (node (lf 127005338443943) (lf 9150512881256066826256) (lf 127005338443943) (lf 127005338443943)) (node (lf 1974479) (lf 8043744288718243676218) (lf 1974479) (lf 1974479)) (node (lf 17248952553) (lf 990900782491205702) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476885643) (lf 85766403489816) (lf 8707908153360427843666) (lf 11476885643)) (node (lf 62126769446929) (lf 1135009369000722456) (lf 62126769446929) (lf 62126769446929)) (node (lf 991317) (lf 122604673597448) (lf 991317) (lf 991317)) (node (lf 2056315) (lf 7453313342881852227592) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 837765199141748782) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780456) (lf 981870486714155036) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990887) (lf 882810540257738772) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 828743699055018004) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 1117010368419266646) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 9150404811357684154414) (lf 14295801989) (lf 14295801989)) (node (lf 16175145129) (lf 909832139498405930) (lf 16175145129) (lf 16175145129)) (node (lf 3195179) (lf 101159096746020) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 8707746006181656166450) (lf 13221666949)) (node (lf 128105521160329) (lf 837755296490422296) (lf 128105521160329) (lf 128105521160329)) (node (lf 118211795902611) (lf 8855392024062220468288) (lf 118211795902611) (lf 118211795902611)) (node (lf 16309182643) (lf 1062964973599031378) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 13086851096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 963883575726948376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 1004413776705437704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 8707745983091911983112) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 100066497495094) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078634) (lf 864786797241565230) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6778560549) (lf 12818186276) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 1062930883168043028) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 954842291477086224) (lf 1319067) (lf 1319067)) (node (lf 15637995717) (lf 7822347324439237607470) (lf 15637995717) (lf 15637995717)) (node (lf 9224444023324234301610) (lf 115461539381296) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 945863679390810148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 8707854095871248138296) (lf 11208417415)) (node (lf 12550758539) (lf 116559507521560) (lf 12550758539) (lf 12550758539)) (node (lf 46734814781461) (lf 1117009263874179148) (lf 46734814781461) (lf 46734814781461)) (node (lf 1876181) (lf 6789068426640514777096) (lf 1876181) (lf 1876181))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 1135043453861691416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556749) (lf 105012756086796) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224653533) (lf 909804095509135372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759301641) (lf 1135014320964337722) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 1135009371954053178) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 122610311200804) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 1062930883168141332) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 1116985076229275664) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 9150422830154240180278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1004410481391730744) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 891803990382477350) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 1062950674377408560) (lf 1204357)) (node (lf 1466531) (lf 7896071233846752313360) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153036) (lf 864793388137316410) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13577380161132323242088) (lf 945863686705791044) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 756683911430455428) (lf 878304191582781456) (lf 8560280149878373056580) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 954863182198259736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147449) (lf 945830694041813000) (lf 8121147449) (lf 8121147449))) (node (node (lf 1204243) (lf 107214867333178) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 837755297698627612) (lf 66524816023577) (lf 66524816023577)) (node (lf 827459) (lf 122605478903828) (lf 827459) (lf 827459)) (node (lf 2023615) (lf 1062926485121630220) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 136352529055820) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 1117009267095699540) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 945860936248999974) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522847) (lf 101158828245028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 990902974870536240) (lf 4630585349)) (node (lf 100617059360903) (lf 9150539902853831098384) (lf 100617059360903) (lf 100617059360903)) (node (lf 16107815056) (lf 9298239979323086733370) (lf 16107815056) (lf 16107815056)) (node (lf 7986896947) (lf 1062958376529264710) (lf 7986896947) (lf 7986896947))) (node (node (lf 42332338626571) (lf 13087604760) (lf 42332338626571) (lf 42332338626571)) (node (lf 1466419) (lf 963875879145439256) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1004396184519131144) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 8707691939896383438856) (lf 8255332443) (lf 8255332443))) (node (node (lf 15944596496403) (lf 954858789453594670) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064422427) (lf 8043735265026314502172) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925315) (lf 909832138022010900) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 1044916484390027284) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572181645) (lf 1117024659922944112) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 7896044228741662457902) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 1004423674591936554) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 945857082320945188) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 1044936275599523896) (lf 1543577607)) (node (lf 1044936279962468488) (lf 954848888546885656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 9150548936441364922432) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980533461) (lf 1062970465587003455) (lf 16980533461) (lf 16980533461))) (node (node (lf 3154255887) (lf 116561319460888) (lf 3154255887) (lf 3154255887)) (node (lf 1515669) (lf 981901273039798296) (lf 1515669) (lf 1515669)) (node (lf 6241869901) (lf 1004423672310235144) (lf 6241869901) (lf 6241869901)) (node (lf 68726792364093) (lf 8117513223126915891208) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 1116988376374771758) (lf 35738222026781) (lf 35738222026781)) (node (lf 1941733) (lf 105015708942372) (lf 1941733) (lf 1941733)) (node (lf 3227913) (lf 7305739396888977145876) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 1116971880478343184) (lf 1826977) (lf 1826977)) (node (lf 15637995657) (lf 9150539919346505515054) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930637) (lf 127556167467056) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178809) (lf 1044943972181000228) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1062957271447273532) (lf 1122313)) (node (lf 129205167055019) (lf 136350717116440) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995510293) (lf 1117010363385823308) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 7748299118475156291592) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 92369446338588) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766869) (lf 1004403881369075724) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056879) (lf 828739301008605196) (lf 1056879) (lf 1056879))) (node (node (lf 3825410057) (lf 927848738507571264) (lf 3825410057) (lf 3825410057)) (node (lf 1564847) (lf 963875884648546368) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 129757338239012) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 8560172037099036901396) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 783705505100316688) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173398212802) (lf 7896071254737473241142) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 990896933730746424) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 990883183661121574) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 127550328635440) (lf 1204359)) (node (lf 1315106069256880132) (lf 927820693310636048) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1504262753983479878) (lf 9298023806540972556346) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 13577380161132323209264) (lf 1044942878508122180) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 2885902347) (lf 963877532305375248) (lf 8560199086184591867974) (lf 2885902347)) (node (lf 855780147877691534) (lf 1135007169977434136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553853078) (lf 9298276025712291807322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130793) (lf 6789203534629336137736) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570453523) (lf 116561320149076) (lf 5570453523) (lf 5570453523)) (node (lf 16711622839) (lf 864776895462899740) (lf 16711622839) (lf 16711622839)) (node (lf 942115) (lf 1004396185324437524) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 8707745985290935238668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 1135020366734786638) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 1117012565630582874) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 1044940128051331110) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260709) (lf 111055640854564) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 1044950569250865200) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 9298122862643030704144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834460741651) (lf 963875879145537600) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023667) (lf 1004423676739420234) (lf 2023667) (lf 2023667))) (node (node (lf 9887797112474035109892) (lf 107214597963800) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11289920815357025861650) (lf 1135012667535654936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696388745191374874) (lf 860288693024784392) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599003) (lf 990866690986704904) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980732527781374738436) (lf 1116988376039227438) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94902964506261946789871642) (lf 9150548916650155622428) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1597603) (lf 1004423673115541524) (lf 1597603) (lf 1597603)) (node (lf 17249018049) (lf 828743699055116308) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489084556) (lf 702640708586242064) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430101703) (lf 7822284274044454305838) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 12818284592) (lf 16846266603) (lf 16846266603)) (node (lf 3244337) (lf 107756703416356) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 8117450199120411656248) (lf 4764917767)) (node (lf 32438747488267) (lf 1116978477548142616) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206032956583854226) (lf 9150666030031676768320) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980582613) (lf 5460866824533992112136) (lf 16980582613) (lf 16980582613))) (node (node (lf 3154239495) (lf 131952334995480) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508531) (lf 981902372551442456) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398229021) (lf 1062972116733624328) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 666609713886167052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 102265520750650) (lf 5838921751) (lf 5838921751)) (node (lf 1423172670715281436) (lf 100066833039414) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7449944167) (lf 122608700391460) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 8560117993903508357140) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 702640711807500304) (lf 1826971) (lf 1826971)) (node (lf 1908873) (lf 9150548926545760272430) (lf 1908873) (lf 1908873)) (node (lf 13429734148749317144652) (lf 1004411580500721714) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506491) (lf 1062960569982205988) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 1062960569982206012) (lf 9739988966106397196292)) (node (lf 1933482) (lf 864786790262095896) (lf 1933482) (lf 1933482)) (node (lf 14295916741) (lf 1117024657037197388) (lf 14295916741) (lf 14295916741)) (node (lf 16712130791) (lf 828737101985251336) (lf 16712130791) (lf 16712130791))) (node (node (lf 82208726765350394861289480) (lf 927831143905607708) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 100617327796375) (lf 1134999475544096796) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944788) (lf 1004411577950584844) (lf 138553297944788) (lf 138553297944788)) (node (lf 14093889000144529899582) (lf 990868890009862156) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 6107144219) (lf 981891934036115520) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 1135012670488936512) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 122606686961702) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 8707754996888236507156) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 7084369458605781860368) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 9298023804341949300790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 107764957872188) (lf 16175194287) (lf 16175194287)) (node (lf 3342661) (lf 801734196187250730) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 1062947375842476080) (lf 90119)) (node (lf 105563922071696) (lf 9297978747454954586128) (lf 105563922071696) (lf 105563922071696)) (node (lf 51132458688525) (lf 1135007169977614390) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 120959097602108) (lf 16040714415) (lf 16040714415))) (node (node (lf 92918464454791) (lf 878287698908119056) (lf 8117459212916736180292) (lf 92918464454791)) (node (lf 1433647) (lf 1080959575597105176) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 8043744303011894837332) (lf 14832803989) (lf 14832803989)) (node (lf 16577781975) (lf 6789167505832317108232) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244966473436856328) (lf 1134996726765027356) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 9076653869361651925142) (lf 8855220867485170778140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 990896930777956364) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 7453313345080875483148) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 1135012670153392192) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 131952670539852) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860044900) (lf 105014501015590) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473693) (lf 8560280123490093989908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1044942872669356080) (lf 1335443)) (node (lf 10847144912192639614982) (lf 1116971880478769168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893197967) (lf 1135009369000869946) (lf 13893197967) (lf 13893197967)) (node (lf 141303419347177) (lf 1004413780866187334) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624254603) (lf 1134996725959720976) (lf 8707854105766852788298) (lf 13624254603)) (node (lf 35737416622097) (lf 981886979388424216) (lf 35737416622097) (lf 35737416622097)) (node (lf 991319) (lf 860268901815189512) (lf 991319) (lf 991319)) (node (lf 16712016057) (lf 828737102253850632) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013723795) (lf 136352529449080) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 927827290380402716) (lf 16711688377) (lf 16711688377)) (node (lf 1876163) (lf 1004403881905946644) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 8707854071681992327180) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 1117009266760155220) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 7084369475098456277038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241449) (lf 1004410480452206634) (lf 15638241449) (lf 15638241449)) (node (lf 3227943) (lf 97860561813540) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 990889780730888242) (lf 13221568645)) (node (lf 101716168335497) (lf 92369445945368) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 9150512907644345892928) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 1004423677276291154) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 5100560408) (lf 9731940485) (lf 9731940485)) (node (lf 16308986035) (lf 131948912148504) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 891817738707189768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 7748515291257270468616) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 878304194132918326) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 9298239962830412316700) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 105014500835364) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 945837291111579668) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 864770297587499024) (lf 270351) (lf 270351)) (node (lf 15503777927) (lf 1080959575597350958) (lf 15503777927) (lf 15503777927)) (node (lf 16846250187) (lf 122608834625584) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 129749620326436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 8707773031077955321912) (lf 13355786375)) (node (lf 12550791339) (lf 105564391079960) (lf 12550791339) (lf 12550791339)) (node (lf 5704933397) (lf 963886874261880908) (lf 5704933397) (lf 5704933397)) (node (lf 16980418773) (lf 8559919828922833928200) (lf 16980418773) (lf 16980418773))) (node (node (lf 11745239183) (lf 138551552344088) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 1135026961187029016) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369933) (lf 860278797688422412) (lf 8389369933) (lf 8389369933)) (node (lf 139105067180253) (lf 801717702841630732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 1116994973108994106) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 102265856294970) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 115461539381284) (lf 7986798663) (lf 7986798663)) (node (lf 3408145) (lf 945837291111677972) (lf 3408145) (lf 3408145))) (node (node (lf 1826959) (lf 92368641032208) (lf 1826959) (lf 1826959)) (node (lf 43435877294091) (lf 7084387493895012302902) (lf 43435877294091) (lf 43435877294091)) (node (lf 16980517101) (lf 1044940128856637490) (lf 16980517101) (lf 16980517101)) (node (lf 3408193) (lf 828753594659766310) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 909828284765110320) (lf 77978150488493595035746308)) (node (lf 417827) (lf 9150422809263519252496) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 9298113876334496874550) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084186217) (lf 1004411581708681284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731907717) (lf 878297594512916496) (lf 8707773037675025088580) (lf 9731907717)) (node (lf 25841409253391) (lf 864791188308672536) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151175) (lf 9150666041026793046100) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 882780298319101960) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 100066833752118) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558553) (lf 819740899189112860) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 1062954524816015372) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 882782497342455820) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 116559171977292) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 963886879764824148) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 1004411579695415334) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440927) (lf 828753594659684388) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3408225) (lf 990900775847247920) (lf 872488965)) (node (lf 100616656707719) (lf 9298086833846011674640) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695889) (lf 9150548933142830039098) (lf 1695889) (lf 1695889)) (node (lf 1153054011731837160) (lf 1004423676470984774) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624500363) (lf 107212852920344) (lf 8707908158857985982556) (lf 13624500363)) (node (lf 1369129474381430800) (lf 105558217064472) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 696345) (lf 860278797419986952) (lf 696345) (lf 696345)) (node (lf 8389615731) (lf 7748461248061741924360) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 864786796906020910) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 1080949679992700956) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 1004410478975811604) (lf 1892547) (lf 1892547)) (node (lf 1056881) (lf 81367887282196) (lf 1056881) (lf 1056881))) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 7084387489496965791790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016041) (lf 1004413778987139114) (lf 16712016041) (lf 16712016041)) (node (lf 3244331) (lf 882806686598234148) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882786900221427845) (lf 3244397) (lf 8707908135768241799218) (lf 882786900221427845)) (node (lf 101166412513416) (lf 864776894657298456) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605361361107) (lf 9150539929242110165056) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980582643) (lf 1062972121699680338) (lf 16980582643) (lf 16980582643))) (node (node (lf 1171471) (lf 113262784528408) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 1117005965339246616) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956382669815962) (lf 945860934235734024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 8560181037701221892104) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14295474325) (lf 1080963977066709046) (lf 14295474325) (lf 14295474325)) (node (lf 1126004372998078618) (lf 95668786528302) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906709733) (lf 14965669924) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 7231925398996240449556) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 963849490866044944) (lf 1319063) (lf 1319063)) (node (lf 13356277897) (lf 9150512897748741242926) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 122609640030256) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 990899676335603748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 909834881834975292) (lf 13355901063)) (node (lf 15772115115) (lf 117659019165720) (lf 15772115115) (lf 15772115115)) (node (lf 6241820741) (lf 1135023662652096588) (lf 6241820741) (lf 6241820741)) (node (lf 1135043461781422292) (lf 666607515668217864) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 783718704608559132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995575837) (lf 860285394758287372) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980484317) (lf 945832893064970252) (lf 16980484317) (lf 16980484317))) (node (node (lf 31337759285257) (lf 105564055633984) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 105564391178304) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 127556167467044) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 1134999474738790416) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 864791189114060854) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 891817741928415288) (lf 7584211047) (lf 7584211047)) (node (lf 3522881) (lf 1062940778772693030) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 107756703416368) (lf 1335429)) (node (lf 160531180961796) (lf 8855301925681393827856) (lf 160531180961796) (lf 160531180961796)) (node (lf 12249124504285601103884) (lf 7822284280641524072506) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 111225898279995991999184944) (lf 1004418178778546244) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1138699) (lf 864780748316999696) (lf 8707854102468317904964) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 981884780365135896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108007568553951430) (lf 9298140915524447191126) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034793) (lf 990866690986606600) (lf 8658034793) (lf 8658034793))) (node (node (lf 3422724115) (lf 105564391891008) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058262908952) (lf 7822257242551085383708) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 876647) (lf 860278798225293332) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 7453367388276404027404) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 138551552344140) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 1135023665605214292) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 1004418176765280294) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 4026925092) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1044946171204288560) (lf 1409392645)) (node (lf 127005875364007) (lf 8043744265628499492880) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 9298276008120105762874) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 1062972120894373958) (lf 8255332435) (lf 8255332435))) (node (node (lf 42333143965709) (lf 95668450738200) (lf 42333143965709) (lf 42333143965709)) (node (lf 63225878470707) (lf 981890277923356696) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 105012487651336) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 882780298319200264) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496389) (lf 981880387217866798) (lf 15944596496389) (lf 15944596496389)) (node (lf 67624059232299) (lf 9150539909450900865052) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925283) (lf 1004413777510744084) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 1062930883167944724) (lf 17249050865) (lf 17249050865))) (node (node (lf 720662262378037388) (lf 1135039060579942512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 9150422825756193669166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 1044940128319766570) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 990893079265738788) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 7305793459875714990136) (lf 2617319431)) (node (lf 1044936279962468488) (lf 963856087935844376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056162730178) (lf 9298122889031309770816) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2072819) (lf 1062972122370768988) (lf 2072819) (lf 2072819))) (node (node (lf 5301739535) (lf 117658683621400) (lf 5301739535) (lf 5301739535)) (node (lf 12349489300) (lf 1080980466318344216) (lf 12349489300) (lf 12349489300)) (node (lf 8389369947) (lf 1044940126038065160) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227553884) (lf 8560280116893024223240) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 1135002774884286510) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 122607894986788) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 7453313349478921994260) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 1134986279256260624) (lf 1269911) (lf 1269911)) (node (lf 1908933) (lf 9298113871936450363438) (lf 1908933) (lf 1908933)) (node (lf 68726792429645) (lf 882810542271004722) (lf 68726792429645) (lf 68726792429645)) (node (lf 3359035) (lf 945866977925742628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 990900775847247932) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 138549740404760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785989) (lf 1135024762163740748) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986896951) (lf 8117233999950018412552) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175854093) (lf 878307490923020316) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669491) (lf 954855490448949276) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733455517) (lf 882810539720867852) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 882782497342357516) (lf 1007735) (lf 1007735))) (node (node (lf 84626873552489231146975240) (lf 954868679756505152) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581121) (lf 981890283158061120) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 860280998456541222) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 8707745989688981749780) (lf 3326229) (lf 3326229))) (node (node (lf 4362346521) (lf 7822203192758487072784) (lf 4362346521) (lf 4362346521)) (node (lf 981897982089117834) (lf 8043645207327418089526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 1044940129259290680) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 8560172046994641551398) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 891820483057057840) (lf 1597575)) (node (lf 1368103) (lf 954842291477512208) (lf 1368103) (lf 1368103)) (node (lf 1504262753983479822) (lf 954865381221695546) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 13577380161132188991536) (lf 1044957722250641476) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 5033517067) (lf 981891930814890000) (lf 8560280150977884684358) (lf 5033517067)) (node (lf 1071961176664260774) (lf 864793387331960856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 122606687084582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 7231925392399170682888) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 117660831776854) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 7822284264148849655836) (lf 106115288719529) (lf 106115288719529)) (node (lf 106994141370981130044981282) (lf 105013292957716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 8560181039900245147660) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 1135026964140097626) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 1062954526560845862) (lf 16175145189) (lf 16175145189)) (node (lf 3309861) (lf 115454224236580) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 1062964968028782640) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 9150566924451595370512) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63228026216531) (lf 981890277923455040) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056435) (lf 1044946177043005514) (lf 2056435) (lf 2056435))) (node (node (lf 86321394720907) (lf 102265520603160) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550856883) (lf 113254932774936) (lf 12550856883) (lf 12550856883)) (node (lf 12765696388745191309338) (lf 1004403881100640264) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980598971) (lf 1044909887320457224) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046451145187346) (lf 1116999921649516590) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94905178124558541550665770) (lf 8855419025868775440412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8929278100447367282850) (lf 1044940126843371540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 81367887380500) (lf 17248952513) (lf 17248952513))) (node (node (lf 990878240020267148) (lf 92368640606224) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 7896071250339426730030) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 107756703440944) (lf 15906726091) (lf 15906726091)) (node (lf 3326257) (lf 108856349261860) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 8560172056890246201400) (lf 4765048839)) (node (lf 10994520702000933650442) (lf 1134992876326060056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8929206034056095482002) (lf 9298239982621621616704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072825) (lf 630578717843881992) (lf 2072825) (lf 2072825))) (node (node (lf 5301723143) (lf 131954482479128) (lf 5301723143) (lf 5301723143)) (node (lf 31339772698647) (lf 1080981565829988376) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605853) (lf 860268902083624972) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020088513050138345532) (lf 6789068428839538032652) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282159251) (lf 107214866579514) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656265465914) (lf 954863187835650102) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7986815079) (lf 108864469516324) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 8707691946493453205524) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 9150287701274697891856) (lf 1237135) (lf 1237135)) (node (lf 127556637982856) (lf 9298140893534214635566) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788191944845590604) (lf 909832140035276850) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3522875) (lf 1044956066809085988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 1044950569250865212) (lf 1188959098322862084)) (node (lf 15839084684) (lf 95662612267032) (lf 15839084684) (lf 15839084684)) (node (lf 117112149942421) (lf 1135039055815114828) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 74770817515528) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 981891931620196380) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 6862972507520915324956) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510666338460) (lf 909832137485139980) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105595) (lf 1044912086343614476) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 1080969474624847936) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288176160) (lf 113260972589132) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1908841) (lf 860285396503117862) (lf 1908841) (lf 1908841)) (node (lf 3277083) (lf 8117477200926966628372) (lf 3277083) (lf 3277083))) (node (node (lf 532513) (lf 819734302119346192) (lf 532513) (lf 532513)) (node (lf 51132458688581) (lf 954863182198439990) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 122608700391484) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 990885382684377130) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 101159096746032) (lf 155655)) (node (lf 303139) (lf 7084387473004291375120) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 9150512902146787754038) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855513644349823500462) (lf 127556167467068) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731907719) (lf 92369916657680) (lf 8560181070686570725444) (lf 9731907719)) (node (lf 26941189349415) (lf 1116988373152940056) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295802005) (lf 8855401042256591503444) (lf 14295802005) (lf 14295802005)) (node (lf 16577781943) (lf 8117333079141820743688) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724190736521) (lf 1135014318951071772) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 9150368772665060474908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 1004423672578670604) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7748461250260765179916) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 1135012667535679552) (lf 14698127515) (lf 14698127515)) (node (lf 140750441922720) (lf 136350717116492) (lf 140750441922720) (lf 140750441922720)) (node (lf 1621357445551800420) (lf 122606687060006) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490077) (lf 8707854076080038838292) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1062957271447273520) (lf 1597587)) (node (lf 100617059377319) (lf 1134986279256686608) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714439) (lf 8043708259921224646714) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 945864786217418822) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476787339) (lf 1135014318145765392) (lf 8707908148962381332554) (lf 11476787339)) (node (lf 62126769446959) (lf 1080966172666970136) (lf 62126769446959) (lf 62126769446959)) (node (lf 712729) (lf 1004384089891045384) (lf 712729) (lf 712729)) (node (lf 141303956185273) (lf 7231952413996934955016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 138549740724348) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 954848888547278876) (lf 16711622825) (lf 16711622825)) (node (lf 1876131) (lf 105013293056020) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 8707908114877520871436) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 1117009268907638868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943859833552900) (lf 7822239238048180518958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712081641) (lf 891817740988891178) (lf 16712081641) (lf 16712081641)) (node (lf 3309863) (lf 882803388063301668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 8117450195821876772914) (lf 10000375941)) (node (lf 128105521160359) (lf 783712100156669976) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 9298086860234290741312) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 1044950575089516626) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537279629) (lf 10939367448) (lf 10537279629) (lf 10537279629)) (node (lf 133602945163411) (lf 136347495530520) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 1004411577682149384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 8117450172732132589576) (lf 16846119099) (lf 16846119099))) (node (node (lf 117108525670547) (lf 864791194952532022) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260044443) (lf 9298275991627431346204) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 122606686879780) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 990873288056373268) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 79169937670160) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 1116988373153185838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 111063492804656) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 891820483057057828) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 8707809059874974351416) (lf 11208351879)) (node (lf 11745452171) (lf 11274911768) (lf 11745452171) (lf 11745452171)) (node (lf 51132995625029) (lf 981901273039798348) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072805) (lf 666607514057605128) (lf 2072805) (lf 2072805))) (node (node (lf 11745222795) (lf 92369916755996) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 1117024657037197336) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241755165) (lf 1004393985764278284) (lf 6241755165) (lf 6241755165)) (node (lf 17249050861) (lf 828739301008506892) (lf 17249050861) (lf 17249050861))) (node (node (lf 963870385950048390) (lf 1116999922454822970) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 954865386858905658) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 122609640030244) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 990873288056471572) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 954855489643642896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 837769591349788726) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 1062954527366152242) (lf 16980484325) (lf 16980484325)) (node (lf 3440961) (lf 91263492030502) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 990893079265738800) (lf 1106053)) (node (lf 1368227) (lf 864770298393133072) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 9150666024534118629430) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722695729) (lf 909834889686761540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342520453) (lf 878301992559493136) (lf 8560235113882099269700) (lf 11342520453)) (node (lf 61026049810471) (lf 100060658843672) (lf 61026049810471) (lf 61026049810471)) (node (lf 7986667591) (lf 9298276022413756923988) (lf 7986667591) (lf 7986667591)) (node (lf 8121147497) (lf 891787497708060680) (lf 8121147497) (lf 8121147497))) (node (node (lf 10805715085) (lf 107214598897718) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023607) (lf 9150404801462079504412) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 1062972117002059788) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 909804095509331980) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 117653516156963) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 981901278274338900) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 909832139229970470) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 93461709930532) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1044943972181000240) (lf 1409359877)) (node (lf 127005875314855) (lf 7896161305839299887120) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174932113) (lf 9150566947541339553850) (lf 16174932113) (lf 16174932113)) (node (lf 1990771) (lf 1044943978019749958) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 11274575896) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154990) (lf 927847081589604376) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8120868889) (lf 1004393985495842824) (lf 8120868889) (lf 8120868889)) (node (lf 8389615707) (lf 8117396129536604045320) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 1116978477548535836) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 891817739512496148) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 882786895388770324) (lf 8657969217) (lf 8657969217))) (node (node (lf 88521223348365) (lf 1117012567442522202) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 837765193303277614) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 945860936517435434) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260715) (lf 891813885987192868) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3285391) (lf 882806686598266936) (lf 1105927)) (node (lf 127555698237606) (lf 85767007469592) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410819158163) (lf 9298113881832055013440) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712098005) (lf 1044956072647655516) (lf 16712098005) (lf 16712098005))) (node (node (lf 1140973579) (lf 116553869975576) (lf 1140973579) (lf 1140973579)) (node (lf 1515699) (lf 1135020364117164056) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 1004418174752014344) (lf 1810525) (lf 1810525)) (node (lf 68727732019261) (lf 8117477194329896861704) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14295408773) (lf 1116992774085738550) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998013082) (lf 954858789789138990) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1908965) (lf 105015306240036) (lf 1908965) (lf 1908965)) (node (lf 3178761) (lf 828743699323617300) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 981863889643962384) (lf 1319055) (lf 1319055)) (node (lf 1908935) (lf 9298086850338686091310) (lf 1908935) (lf 1908935)) (node (lf 62129722712141) (lf 120959097602096) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506487) (lf 1044942872669356068) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 990899676335603772) (lf 13356032135)) (node (lf 15771984011) (lf 119858042454040) (lf 15771984011) (lf 15771984011)) (node (lf 6241820693) (lf 981902372551442508) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 878301993364799516) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 837761900137103388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 1004400582834143244) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606910172) (lf 990868890009763852) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1677893641) (lf 105558217089088) (lf 1677893641) (lf 1677893641)) (node (lf 1564859) (lf 927847087629516864) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 127558314950692) (lf 15638257831) (lf 15638257831)) (node (lf 3195157) (lf 7453367392674450538516) (lf 3195157) (lf 3195157))) (node (node (lf 4362346525) (lf 6715398548333900709904) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 7600923349557583544374) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 1004411580903374904) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 801731997163995174) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 108856349261872) (lf 1597573)) (node (lf 160535408844834) (lf 9150449830861283524624) (lf 160535408844834) (lf 160535408844834)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 990899682979577924) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2885787659) (lf 878307490117713936) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 96218744414351) (lf 1080963973643681816) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 9150666042126304673878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032761) (lf 1044909887320358920) (lf 8121032761) (lf 8121032761))) (node (node (lf 5570207763) (lf 107215269986368) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 8855274910680699322396) (lf 12953526455) (lf 12953526455)) (node (lf 942183) (lf 1004393986301149204) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 8117450174931155845132) (lf 1958079) (lf 1958079))) (node (node (lf 33537051025429) (lf 963883583041880142) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630403) (lf 1117010366607327318) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 990896932522786854) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 107756703318052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 1062960569982206000) (lf 2483134469)) (node (lf 127005338427527) (lf 8855401004873196158992) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033618231379) (lf 927847081589702720) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 1004418179181199434) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 107214061027352) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289668611578869858322) (lf 1080969471201902616) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 50033349713947) (lf 122604673695752) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 891787497708158984) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190542357) (lf 1080959579020197934) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 9298113862040845713436) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 945860935041040404) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 6789149498030877360148) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 1135043456478969976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 9297996778346138517550) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 105015306240048) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 1044936275599491108) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 7453367412465659838520) (lf 4764803079)) (node (lf 127555698237576) (lf 981870486713761816) (lf 127555698237576) (lf 127555698237576)) (node (lf 8043744303020015894674) (lf 9150566950839874437184) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990869) (lf 1062977068226936936) (lf 1990869) (lf 1990869))) (node (node (lf 3154239499) (lf 117660831105048) (lf 3154239499) (lf 3154239499)) (node (lf 1499191) (lf 1117009263874179096) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1044957718224109576) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227553852) (lf 8707854069482969071624) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5838675991) (lf 864793393975787578) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 837769597523804214) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876165) (lf 12818284580) (lf 1876165) (lf 1876165)) (node (lf 3293449) (lf 7748461254658811691028) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 756690508969115664) (lf 1269903) (lf 1269903)) (node (lf 1613961) (lf 8043744282121173909550) (lf 1613961) (lf 1613961)) (node (lf 110016824881924623630630988) (lf 1004410480989077554) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391803) (lf 990902974870536228) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 1044943972181000252) (lf 13745036271621)) (node (lf 15906201741) (lf 819750793317302296) (lf 15906201741) (lf 15906201741)) (node (lf 14832804051) (lf 1080983764853276748) (lf 14832804051) (lf 14832804051)) (node (lf 7986667575) (lf 8707529810309797806088) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854089) (lf 89620667269148) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107859607) (lf 1080956280015552540) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 1004410478438940684) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 891789696731316236) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 35738222010417) (lf 1080969474960392256) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577781927) (lf 1004396186532397094) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 8117459186528457113620) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 7895990169053459496976) (lf 270361) (lf 270361)) (node (lf 1053955576127045770) (lf 8855301946572114755638) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 1044957721445335096) (lf 16175194343) (lf 16175194343)) (node (lf 3260741) (lf 93462515286058) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 909834881834975280) (lf 1204363)) (node (lf 30239724199943) (lf 963849490866470928) (lf 30239724199943) (lf 30239724199943)) (node (lf 1504262753983447054) (lf 963872580610654266) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 132507192107241) (lf 1062957277017636932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722763) (lf 1080971122617221136) (lf 8707854103567829532742) (lf 9597722763)) (node (lf 1071961176664260750) (lf 102259682131992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 712789) (lf 127558314950719) (lf 712789) (lf 712789)) (node (lf 136905775456441) (lf 7453286321284087955464) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 119858043052122) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 8855301932278463594524) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892581) (lf 122605479002132) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 8117477196528920117260) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 963886879429279828) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940565911115702338) (lf 1117024660258488432) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 132506789388457) (lf 1062972118746890278) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326245) (lf 120952453464100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 1044956066809086000) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 9298140877041540218896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618214931) (lf 1080969471202000960) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990867) (lf 1044957722653294666) (lf 1990867) (lf 1990867))) (node (node (lf 9731940491) (lf 107214866432024) (lf 9731940491) (lf 9731940491)) (node (lf 12282388627) (lf 116553870311448) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439179) (lf 105012487749640) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1062924286098374664) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981044251920580612) (lf 1135002774548742190) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 9150566931048665137180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1044957719029415956) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 882786895388868628) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 990879889489035404) (lf 783705503086870544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893165191) (lf 9150449847353957941294) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 107764957872176) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 115454224334884) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 8707746009480191049784) (lf 9597689991)) (node (lf 10994736881380318601250) (lf 95668786282520) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1744981) (lf 9298276011418640646208) (lf 1744981) (lf 1744981)) (node (lf 16711983317) (lf 6789032397843495747592) (lf 16711983317) (lf 16711983317))) (node (node (lf 5301985295) (lf 136350381572120) (lf 5301985295) (lf 5301985295)) (node (lf 65424767508519) (lf 1117010363385823256) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820749) (lf 1004384090159480844) (lf 6241820749) (lf 6241820749)) (node (lf 14020102025498287898684) (lf 666609714691473420) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14429642899) (lf 927848738104918074) (lf 14429642899) (lf 14429642899)) (node (lf 1423205656064114716) (lf 1116992774421282870) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047274567) (lf 122608834625572) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 882786895388966932) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 783718703803252752) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 9150666020136072118318) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 945860937054306354) (lf 16175177963) (lf 16175177963)) (node (lf 3277117) (lf 1062970465587003428) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1188963496369373188) (lf 89619861536784) (lf 1044956066809086012) (lf 1188963496369373188)) (node (lf 15839084684) (lf 927837185984806936) (lf 15839084684) (lf 15839084684)) (node (lf 14295916693) (lf 1135043453861691468) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 882780298319003656) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035244958226898321416) (lf 1080953531236483100) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135801968418967) (lf 7084333436405832597532) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553297944732) (lf 1004413776973873164) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 1062926485121531916) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 1080971125838446656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 96718788228421268019740704) (lf 116559507521612) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66528037642343) (lf 1004400584578973734) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 8560199058696801173524) (lf 3375389) (lf 3375389))) (node (node (lf 10805813393) (lf 7822239221555506102288) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710789) (lf 963870381587398710) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 108864469516348) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 97860561813552) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p34477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1a8434b86de0d2a1a4c36f069109061078240847b083c11e4243841e090a22ec39b08b9115e1cd84568477083c11d449d8a0e127224dc50709351266283849886030dc4180430586e20c12865c0e721950b2e10982ca84eb084413a43c7872e0f1a1fbc39907ed0fe61cc83f888b70e6c22d44958a0e125224bc507092d0e0e1b6838287030db41c044cd8a0a1332264c5050991131e28284c68997141426550c1873243028cbc3972379462e1cd918a8a7714ec8cb51098402458a882c507220943de1b89108a1c7083c87b485d8096438a3bcc85d0ef1473e14d80eb01ca024a8e6c1410cea0e923e6c85d0f99472e2fd862ca39309941a451c7830a06d28e2c1152355470e1008386a38315541d651bf80c601bc1ee51bd80de15e41e351bb81d6039c01443a5871a0e928dcc52d003a08fa22cc39b08b11e263f78788a36f1af41a551b58bee17d429e51b3a36629941878a60a3670c4c1888b58a35f22cc18989169cc7031c0de4e5ba35e398c0cf81a11cb5398e73a819b1cc546c62b785aea35f39b4730819d1d7546b60318043012546ae1c6803d027e19d41d244598c9611628cad19514e5466e8cd8902a353060c06081b4a34f141c34283c109354696283832d231a1a1424d4459825a11628d1c4e309be2cba890c7352242462429e51a187ba10841e3519f958e02d44e9519d95720d4c554519b93060d4c4b351998732172429e51978a5a0074120434d86de0d328cacb79061a2d7a8c9c12308b5464600d8092a31f06341a7518d80c609028c5c5050a0e11528c4c5770ae61c6a8c3c26506950ae610682b8a30b0ddc50b8c5b23070aa45df51818736048c22c517f8d7a0d328becc41165e0d4c61151218e6a44821c2c737070945ee1cd8458a2f3157c02b858900fe45de424875790521d5a403c20f0ade08f23d9c8070f6545d60698292869f0dbc1a7517386de1af41a742a186e60a828b8c36d04020e028b6c5430b113c9614e8f218c0617fc29e43a1871a0e8278dc20b012e098a78bcf211e363c5c1ff8f249e373c848b683fd1e3545be2a183a4a2db100c790cf211e3e102478a516b9e7605bc74451698e0e1bf43544c7798ee135463e51678e421b6241dc405080242523fcc0390f491eb6105809d04c51e962a383a68eeb20a43fc4773a20204fa3b3c8290ee519d63fd837d8fc21dd2196c57906f905660fd872d0be20dac069832d105620c443988550f161ecc438876710a6459414981010206186430d82590ac2015404b802d0b6a150413187b10f5a20a442d874b10761e94006851d044a056433a81c90df605dc355834ea2cb17c41b582a901a60a428b1c737070d4586392837aa2bf1cb4285515d84060e1a85bc0c7018242dc0338028a2b700c410c51598f7e1db28abc6b90e661c6a8aac3970a12141c1e346a782e605bc7a8469f8d3e1a9c38d5153813a09823dfc8610f7d454629e864d0bd1453e096845c85db0da4176514d8ea21fca8a5c49f094e2afa893c365224d452601983a2a28f0e5c03480ef078d451624f84a715b10b1e01490d1058e0c128a1c0a507e945060c3818307e944fe28390d3005206040f3513d90e61eca89dc50b034a44e6416878190d21e0235cc6b90d6e14f211fc20f047d44de05283f686fb083c1be438986da0e2289ac54f0d4a16ba899c6bb09ee1bba898c17b097944be05283f8a25b07f4893912b8a1644a63f58833906a20ca893c1fd06fd449602390e70051448e1b786c5224317d438d511f8a0a0dbc363871a837f03941018110837b06f40e581bea23b159c02e83b8a23702ac297852d0a5209d40c48028a233086488bc07d222b1e5c3a8c8630ea1444e08680ca8a031b2c28051118d7a1c6a887c84d0f31086e1038037043544362d985da8ee306540a047498fee1d243b88140a2170e8c2ee87f5109b216c42651098d1205941825107833a02ea882c68902ca1262881c14122031e6c87fc84f0ee143f634d86a10e3543ee0e781cd05421c3c18350f98bf60a82879c39921e543de2b7824705ee01ac12050f58b66100c2ee50f38b9202b41fb50f18d8a0d2a877c53d0c0e18f438d50ed8a2a161a873c11f023a079a3d0d0e70f410a7e1b9829ea1d714243028428a16f06ac0d780c103ce047410780cb005206ac0d790b6a1d3210c2c448039052200a403c87310a11ff643088068e871d0c3fe50e790c2210a871c39521c51ea643087a8a1cb100c811481b8e92206a422c55f076d1d163a288448f8b1d243e247ff8e8a1ffa3d1c8630f45438e2ab848707590a6e1b9829a8f571e8c43187aaa1c321843d047d38f4221843e950df8f86437642d87aca1b715842c450d9820a435e41890d590aa1d9a869c15f02c600a2868c16102ba00a21c3c36d070d433e35d81870991433606982a502050df6037824081170d941be4085810a022c01450cb8e0a1c04133829ea19312b4255849f15bd431e0e681d503754316862905b0802418a862c4050816415a861cac7094e31ca860c183030e0fe285fd0bf20ca103482b50bf880e100482f50bd881a41b285dc20f003a14b41214219840e086249cc7050dfa06141a6488d911a25fc44b82a9125d22364468939054a227a446c2a70556223285cc067216f01ac0f350b5854e0aac4fc50b380920eb2858c38d08e20e82857c1fd06f5) (ReplayFast.packedGroup 6 0x126a3e8c7d110e14a8e06a80d3179946be39191aea54346ec150529f87360e64263529d8bd6489a94dc0ef05414a660c281b8902b1e2c40a4c2f8d621abc6175291863a0e2437f870125211e263c481a8a52f1e1c3ed520182f21ac490081a8a27720c437b913aa52b099c14f529386ce1f543a6833f02a60acc182528f844e0a7414d870f251d4a4611382a1251f0774183528d888e4412945c26523b303bc8ec52898ec21fea943c589250b1d143f952838e1a1bba940c049238149fe362826d069d49561b79254a4fb010c8c38028a4f7461c04951e983fa47a293cc191069947768ee841ca4ef04dc0d24823904620b293ac7870fd549ce06a8100a4e348941d2476b8bde03543b5526f8ba64902936d23304ca0e1c0e581cf245d49ae3849204a4d31cf48ae517384ca45ca933c259245705e491541838302060c01452658b9a0a0a915c3572455498e10191628f1b43543c6480f9046203a428c8510c31498637f87070ddd497e77d8ef507fa3be292ec401204d496e340871aa4b30f8492bc5f308394956360834d24a7191438d52518402493e39e8386a49b1624925c7450f2d43068608428a46306149185249807202ea923d2470816101480f5247a046100481952458b8e09d2921c6c5069d490606985f10ed548fe132920503ae45ca91ec17906a606a291dc3590e4a022a8eed1dd020148e60f69211a46a0d5c908523781a60a94080523589d21c8c285523384ca1bf4380834f03ae48120acc2a902b148c6132922fa40a1c241a7522d82f248ae3588340a453089c18381dd21f11d6e05d85890e8a1d6a913c0cd038e1872912c79f0ff5488e89e8762a4431ad41f084bca43f4344183521d81be107a90dc6c70999486610e82eea42f178c29e5215818a02fc0145213899a132c2238502a4231ac42748723105a213c36c520f855647a28f3c5ef23cd483615280d32411482e02380caa413022c8f78100a40f0394902c265053d480e2e9872109e205ec35783e10db621b425e52018db61e263c4886ea3ff05f435a8340a3fb05f425e51fb80c608fa8d7d1af0a1547e62b7823ea3ef061c265486d8fc221b2148d13d052147d60c886c70995069e09b81a6a3e71c3c24d461d8682096414f46178c3a1bcc30b51f18e5e022a8f7c7690fd547b6072829ea3d71cc404551e98e6244ac04551e781aa10728f2c8530c35478e0d491390a1521663f68858a3c3142c8efc83310ad47764068762a3b717ec14f51d98c0a0a7a8ebc5f305251e1608290d50f09472640d87f6a35f1b6c8d2c84f105946868e990d7020546561008388a30f017c03081e6a2eb15342d750d9a1b2474a8b7c1c9107d1dae08086190ed621628b0c0190125454e2a691b0a2a30eec24d51498d5e44c289dc8530c3144b62fd829c82b30dbc0ac5121841e448285bc047216d442e1cc91a0858f0dc416350fb8aa64542866c38d22153c961b98f24a16307c489d50af8062446243ec20f234921ee1b2912c90f30dbc8e4483b880e20ea3fcc40d0ff121de019916e90eb46bc492487386d645d2434c373230d219e8d9919490c70d948b047a5871a1e92430c38d2291216e2db915290ab074487d4845871e211241ac54504310ade10682b6842b081c10a437f86ca0dfa148c36b0521097e105825e84c7082c1314261841609821f5c39107d520a60fc90cc87670e3c1d943b9871e0ee2177c36905dd0896104822484470824111429386d60a4a178c36905e10bae1b482ea85d30da4174433d86ce0cf214ac36b0529085e103821684bb082c12e42bb841a0aea413c365215d0dee1b2837a87470e341d147ef807a42c21cfc38d073d0e9e1c683a688870e4c22143b5871e0ed21dbc38f076d11061c984408f171fbc3c547ed8fde1fb23eec7ef0fb91f463f787d08f6f1fbc3db476b8fde1daa0e4c83503911e1e41a8786902720d440947e1906a209a3b4c8350ed11dee41a877a801b1f8400647bd8fc21ef23cfc7e10f3d1d863f087608eb31f843ac47c98fc21f223a5c8290e951d7e414875e903b20a440e485390aa214a408c8551021213e4348866904721a4411480b90d2202a3ebc8690fad20e643988388e9b21cc3a6482190e62082406c87310191f5643987d48f9721cc3e5417f909e05fa3efc84f0fbd1eee42d87ba8ebb216c3ae47b990c61ee23c9c8610f251d064308740902f218440b46fb90f21bea438c87d0df5210643a86fa907f21ec37d483d90ee1bea41cc8710df5147641e851c8f2720e428e4791908214723c7c83f0a3907263c881c88f1b1e3c0e4478b8f2607223bec78d03911d363c581c882ff1df40bf400d8e9a00323a5c74b00191d1e3a3800c8e831d0400651d58096120c1d6433b86ce0cea19fc367067d0d061b3834087d30e441f44445872611128e0c395238146de1b791b6870b0db41c2518d841e4632859c395216546661089198a2ff0dbc8bf51938736464a8e9c1fb22bd449e39891268f5b16dc3d65141873245028a1c3992285453e325914ea25f0e6489751d18a92086a89bc399226d44761c7911ca1f30dcc87c50f186de43c2867c4f7219d0a761b9829c85470dcc15144298a1210a28dec3992165131628284c4875b0e541d643fb87320fea1fac39907e90fce1cc83f286070dc4181430786e20c1a184c371061111561cd845486a3)) (q (ReplayFast.packedGroup 6 0x366c2a29313007608643ce819f06ae365c06b846b1b124d862ab9360a6bf093c5b153139a2a0b4c989535388023622989c2b11b36360434b9312a69f2e941888a7aa6274c4c1b7836d26a62d8a989c2d11afa35141588d9b0a8a085c6c287970e8a1c5c382836d065e35d4108934f0cba19443309353122e35e49898b770b0a18b42ef85590a794c4e304860f262636729a9c2b1049d4d3e158836d049e2de24c3c19f1b090ac61588d450a964d4a4bac46f1b2d0ac66a282b1007608643ce935f269e035a06dc4711b11035e3b3935d1a8a00ec103836f06c60dc41b9836d027e05040f580db189e30545dd8bf112ea19740bc8155189a035c97240db8ece351401d935d028204fc0f5820706de0d8c1b8837306da198c3348c5f130e306c5fd8bc125ca05e40aa80d78f9e072406d80d70e954d7e9af934f8a9e3514158803b04321e743b3935d08be11c46c4934f027242cc9b153658c7e19b29a7c16f08e24d3a9b1cce526ca0ac29afc54f1a8a0ac401d82190f3a1dd43b3935d02824d7c9b1936799ca4d960cd8d84a6c7351410c879d0eea4d841d28d88a6c31204859535f8562351401d8d9709e20e9c9a9535d822e04546c993591af94d6e0b78caca6b30dbc1b89357825a192c16553558b7a17a2158c2b11a294d4e1ea8d8885630ac41688d7ca69f4d3c65653458b6a4d146ba5351909a1762158c3db05614d3e1ec8d8885630ac46bc534d98b60c445fb47d18f6e21c2158cd45195a00c46c2836f03c60d8c0e8837106e60db410a87990f764d34672811101f2278c50389fb13e20ac412683310be20c9c4e28a170ce64b9439387d0a69b35146568031042a1e6c3ef87950f523614023934d1aea09ec197854d06b61eb41ae81951b1e1b2c05285bd226e17a421780caa69b36146a28cad006208543cc884d06de0dcc1b682770146367413a8549268a14a4290934d26a24d3c5b1535196f6176432e86090b5d4d3e1b683570da62bc40d98d96a69b0b4c126534b9b0a0ddc6bc53498c1e176a9a3c09701754d161b783730b6216cc13a80ad1b1d3c6e2da8f1aa6871d743cc53318aaa4cc29a0c13f220220d299fc55f00ae0ee299ec03b267704fc8808218a6731c1438986a8a66f157c8b653358c72046c22153338aae4cc602283aca65f18fc8c9532d86e20dcc995c06304754ab62f892aca6530d9c3588838a64f1f2c3f153258e5e07e41559208a64700fc990c39f244b489410c531f8422083c14e531d88a61272929c7390b5218b2324c64924a51b6e35886daa63700a48dd9294a63300ec10a53178ca619947905315853e0a84134822b0a794c4e2df85e8a6230754266525781be495a28ec81b0a394c3e37f870f0c594c3654e8663096230620e0c8330fc2142c0e084bca61701fc984d11504314c1e0c886c70991038607080e3005147be8f7837e867f05e4358833ea60b1a1c18453038e461354285530183f649ca976c67702b60bba59dc329185906fe10180e5037e4bcc14f47d98f9a1f620dfc203186249a407281bf25ea0a6497480af24c62cec97681f114ea29c439184e925fe48049028a62a5ff174c53346fb8c26214c37d52ed840630c459d81bf25d2031c522523584060e02916c54b074946968d286de98630c94616c73b07112cee98084b125da1c8c0fb820301ca06fc05192f5043a4ba412c8211015e49a406380c524da4aac1c383810dfe0c5c29d832d185a2c3c0aa850b105e1f34177867725d62cea616d2ab03ee30c461685d3184605e41ab922c985b1c8c0fb920117d64ac40aa882f0f9a0bbc33b92eb185948061ab9200986330c41ab92fea45b48d4916530184060c2c1c052ff968630c4274922d02f248d297ec12b00514bb60df92fd018e4bb297ec2030e3a0e1a976c20301ca4bd410e92ed25f70c5c1c052f98962129c64c52f7a1a200a415f8304a5eb0a84979c701070d4bc60c492ef85860d32976d2e901ca080c1c3870105420cb429d838106161cec37f81f7037e028c1089263018a12c45a38c1118fe0554273850b105e1f34177867719324bae869849aa5d3080c964c323070144960518211224906fe0df809125914b9e15982f0a5cb0c440aa92e38ce60bba970c4770999309e35886af184d4b7e1b386b10bde20e296ec16509394b6e26a8a5ca5b30d5c8d752d78d5e46ba964c1bf22ba1cf407287010542080c964926304d20e0418b918d0a3e17a414150a59e2e20ec844840d21494b5625890c2825704ac09381e69683139427384d316814b4e2238494a5a34b4427284e9149d4b4656484e714b94b3e0a681b4a59b139427384df166d4b2e0aa815717fd4b2614f829b0e02180c1c48323062e4632963c185069d4b1657584d515c54a5e1e683cb04a14a1e94383a2a3d707f48f551fd8d6a47f291ad297035144ee27885d30e4207c491a913b235d4b0e0f68721016a49ba428c83910a14afe05a92bea583035495fc1ed246a4af686b8100a2e706148b952bb84ca0d3a3b5c72d03f61daa95cc0eb04660a823c6c78d02014ade22384988f0b07b43c281a28f0705e41b381ed0f06068c07a80f90efa1de40ba47838f061dfc3bc874d01ee05d295ac05504494a6e302929aa5670a6c0ee8308a56307c491a52af8d5e1b6a956c2a90c314aae27484e5165d4aa60ae8300a54f204441852a582ca) (q (ReplayFast.packedGroup 6 0x4d7a9a9ce4325aa2b02861c3d70e2636040ef849b26a60c9c861535b87aa332406b804f00c64d7c6c08cc519aa157c65485450b12210c3a1847b26b60ee29afc0b31992035c6c08cc50e26077c24d84b108f62b049adc48d19994d4e66a870506e21c4c1b686a919761a5c6ce4d899c8612c45604cc98166035c6c48cc8a49b003c1d64ddd85560aa45dc4d9d958e36166c28c029b1321741ea8d81249a37749ac935302de36749ac8e2f1aba389c23286411b1136769ac8057091a01fc7238d9d1ac94d4e69b848d1a5d37766ee924d806200bc6884ddd9b020f549a9848d09164d6c69e8d110abe15146ee84a924994d763cf88349bbb37748bc84a1157d4d6e02b816f00fe1d443cb935b042a35b29adc8351aca18fc23d917b00260eb29a9c7050e2638bc6978d5d1bb200bc0b78d0114ce128456383270d514d060b78d0093e7283c4f982a71445390e24584a52185361618683111881345629582ca99930dc4059871301ae36040ef849b06e62b040b78173199236141d68c65001e12bc68a823a9b0b1c4c06b8d8103be126c6648ac11b3612c468ac32718e5332642e8d228167035c05983d707aa1c4c6c081df0936117c42e93411c86335423d84811b0a33343318ca5022e1234668855f26a632e431c844310321ffc1d984171a2a332425a8adb0962324a9a9ccd1194a07440ec82cf197632fc0dc869702e2067c52d4e43816621741ea866308be11ec2408d8526a600bc02b816f00fe1d3c3a188171c86391c24681170772145c2214e438abe0ee42468e43094a4cca9a9c0571a7a34dc2af848d077220143cf93211a214d2e40d8800a68b1514926d24d10694d0606b8d811c5e33146978d81005e117c32b8d891ab94cce2698ae2a64300c441a531390961e7c10b4ddf9472129c4e94d9b86e20db46cd4ddd80ae157c03f874f0e860ee4246847b1a6d36be06f81c89b57270418789c49b3b1d443cb88349b37198c1954d938eae363e0b7807e9b130dbc1b8816f1a02376416581132681340608a9340816736040ef836f06e21c4c1b983ad001e0044009802b00960114024823b048614a429585590b3209d46c483f707f2105c21684b3093645ec0598cdd1a0233e4650816f091a119456840b38e26077c24d917b06de0dc41658d8f071e02cc69e8ca51a2234646908d370a8a015c103809702361d2c10c40b3871e45ec05980971b26366c65440b3871e45ec6588daf1b26123423280b3145d366e1c78097042a364c3ca8ccd0e8612341d94d8f9c5e34bc6ae8dd91c4e151408a863908ca0864222881d0f3936261b783710596077c3898d891b1e0e4404c8d9b1b3a364c7178da71aba37642a2820b0b6e086424d879522f61e4c31c8e269b3b0e441b783710596077c3898ca91962335465c82070b6e151424d821922f61e546cb8ccc9b370e441b783710596077c3898d3d1a2234646908545040e16dc24d821922f61e5469b8d978c721e4a6c9c05706de0dc41658d931a92353c10581150e8205bc3a7807e9b27015c1b783710596081c6c987430e820ee408b8115091645ec6ef4d938f2a4c626c7cd331c4636ac6648d611bba0e3c105809700ae04543a593189b13342466e8cf919da33f46508ce119d20e3c106811500ae027441a874b8e961e726c2c70d03b211ec24084c89b030dc41b98d7d8af201bc1214d1586e20dcc1f983f50a5200641214ce58b7a44ba158c0190195035e1588d1519ca035a6bcc03f0a964c826a2c17300fd3396169934b1b0132b604c879d0ebe02ea588c42121e5261e2a2803f08c625d69388218907b12fc89742b1856225d49ae883d1a8a00ec4c3879d0ece04e415884711b124d849b3483d8562117c238816f1b124ccc65642b19b0a33949ae82b11b2e261c3ca87bf1a8a00ec3ce8767028204fc5888d791b3a4d143cc884d01ae0dbc1b1837306a60d642ec872f1b1e36041678d7d056e18e431b863302aa364c17784770f9a2ec42f8883c9b1f4d744c38d4500761e743b380da99cb4d744c387950f7e351401d879d0ece050409f819501ae0dbc1b88d8506a6066c15d8ce51afa0b3c3208d81059605b4009801f222632b26bccd4500764d741588d97130e1e743b3813f02821e543df80d706de1bb40b88d81059e36146be835306b20aec614863908ee364a6bac62f05752c466a2803b26ba261c3ce8767027e152c2a28d891b360f649ad42b1a6ba351401d898705621e724c3d3191a8911a63ce821885631d9c4c3814081b705c409f40d79b0a35141588d9b0a8a4c4c01d82190f3a1d7c3b3935d02620dbc0e881d906e60db406b8d7d01b633940da819b16220504197845f1aea11a42df82750022025405680bb0aa6363c1d6935288d30a0c06dc0d71afa35141588d9b0a8a4c4c01d82190f3221341b7837301b60cbc6ba8277014609d46ce8d790b6217243078d8f0bb6100c1ff936281b74c4c06b8d7d1a8a0ac46cd8545007608643cd87df0f2a1efc9ae836f06da0aec1ad8639033e364c6cb847726c2036c60a40d785620dbc1b682cf26b2364c23480d726bd11a66a282b11b360b3c6c08545262600ec10c879d0ece4d7409881d103b20dc41b68ce5036a066c585813906224ce459040d79a8a0ac46cd8545262600ec10c879d0ece4d7406b814108d611a49b1cd8926c2365a06bcd450562) (ReplayFast.packedGroup 6 0x161c6cb8cc10062369a6cbc0d7016634546cb4da781ae02cc61e8439042e1e743ab87950e861c9c6c08e0b0abe173402b807d076e17bc3d98dd90262369a6ecc6091b8e1bb470b8dfb03a207641b98d2b0372067c2378b029b8f154c33685310bd1369e0598d2b05a6365e34b8de899f3035c0598c3d0872360401f82190f3a1e6c3ba87df074a0e8c6cb8cf91b4e371c69782d126fa37646ff8e2b065e13b4275835e9b8f154c23584731c4e38ac31f932c9b2f035c0598c3d007e08643ce8775074a11c406b80b3087230f4666855f007e08643ce8775074a1d5c3ca87431b2e371c6528d150d2e348a6e3c2d326fa11b434b8df29b2f015c71184a307711ece15492ad0f6621ca61ec4391ab2365c6b68e4b187a36046ae855f1b8e344401e93790ff60df43ac937f1ad211cc8ee8586a7030aac1548bbaa3bb35a4688836f06e20dcc9c082430a56355c0cf91dd02814e066b48d1103a207641b9804f00c632a403e8d570372352c0cf82a916054dfe21c8d591b2e35b47258c3d1b0235742af85530dda19b429885e90c12161a6e3c4391ab2365c6b68e4b187a371a8c0cd811a2a0f726e3c2d31aa636046e38d5c987b36046ae8d6d0abe210c42487430eea4de4688937f187a35a26fcc5bd226d30f66c08d5d06e20dcc85d820f0aa60b4c6a98d57187a0e941d1846707fa102c6b28d6119c218fc09185bd014a011c29e8029009e37e261ecd811aba1c340ec837106e60db4000803900660ee46708ca90916018c6a5824306ee14ac6fc91811ac213346b283fd096a30f29bfc8490eea4de4688937d8aa60dc41b982d30dda19b4295823d0486018c12b5379807a0e9423584731aca35a431f935d8aa64cb6376866c9c9736046ae837106e6117c7258ca900c6090c28f8529265a210c42487430eea0e941cf8001007233846fc8d6107fa35a4242803d1a214cb62af85870c1219a42f451dd822604541658d4e9c97157c02b845f071a21dc3f8874307721fcc3a287fb0eb200cc9be93369b2f36046ae8d6d06e20dcc99c8d15064e32a411d823d0f1e006400d85290a56353c331836f06e609d46a4820d00ae157c1c68e4b0fe21d0c1db83b9082e122c1fb917b1ac235942db8d969c970e3443b82d31c6711c46884ccd807e333410c4e2380ae01fa6f3c03b02da4c2a6e5c0f900f933e613b937319f210047114d15848a4cb2666c7970e8a4cda3c7c36f06e20dcc11d823d0036345221cc36f06e21e3c7198de70872006c650c641059510e66f3837106e6090c2ac84391b9635622e7c60f1b7d10e61b7837106e6090c29582cb02424d646c08ca10872357471385cf1a5d32866b88e4b1a82173e01f883508d649c221cc36f06e20dcc121852b0596048400f85590a524d6421c8d651a2211ac01e83a50fe61d142c3860f1a9510e61c68207007e20d43ca879d0f2e47743a187750e8a4dd41d283a30b0e33342e783f719421e4c20b84390765379e6c08dd51bb2353c6f3803f106a157c3cb87450b0e183c6db4e339c3635b46f2803f26b20b447238d3d08d625d26e1c77507491e3e159878f1c3635b46e18e3319a9395e05182749c6735b401f8e5704321e743ba886107fe38f49b9827a9bf314a42ac9137082e0eda6e1c03f1cae0dc41b990bb041e077c0ec8063048614a410c879d0eea0e8c204840d07fe393c6848e3d00820294086912f0052032c25f81b3025d336604b80b88f1f1e3c6e1937b19b2372e70f8dbf0c1e36869b1821699b3360401f8da119b238cc99682451bf220d43cb87451b8f1a5c99b4da1807e4dec9ba8ccd26e6371c2da8da10c1e4d9a6e3d375199a4d7431786391941333601f937b1b8d328601f837106e6372c66682190f3a1dd41d183a50812103422f8cd126f232826e5c03f26f60dc41b98063048614a410c879d0f2e1dd43a285870c1e372c1d18409081a373c41e8ceaa6bb00fc1c6937b041a4d743c8537b9b020dc41b985590abe090c0318cc4a6eb0ffc9b4c03f04321e743ba83a29b871e3c6c0837106e635646548d5d1ae2018c2af8d4b0486183c29585871086211c4268dc31ac244361ff910c9b870e3410693731a9216d43c985db0c724dec6b2478f9b021e3c7058d5d1c6600fc6c082190f3a1e5c3ab87750e8a0e949b4860f1b854da61b883730b0e16342ac8243009e12bc03f478fa6d635646b893690f1e35829b4c0330abe015c1ff83a30fe21fec3f987430eb24da23c7c0330abe015c1c7820d26e635242da937510921e3c2c4862f0c7235949bd83a30fe21fec3a1875907724df6254807ea6f70dc41b98409081a35a4670847726f312fc052845b07f2006c9bbc52904854dd6019855f00ae200c3ab8775077201fc25183a4a3bb00cc3ce877510c210341ff91dca6d7157c02b803126d547762af80570f2a1e743cb87430eae1d14422807f00fa161c0f980d50c1e182c8ee537386de0dcc9b8c5c9015a09d26e3c2190f2e371c3a2936f8c1e161a9b6d35d0ff54dae10c87950f3a1e5c3a1875726d31d141dc807f09521622059c55701654d9e41a9363a496161a9afc5b50f254d6e2af85892187212c664c79f264102ce06b80b31992430c3898d8103be126c1b88373075a003c009804b008a090c6528cc50a5645ec666848d08ca3192861c0d706e20dcc9ad823b07aa332405990c307ae)))) (q (q (ReplayFast.packedGroup 6 0x32946b08d711a9616c41ff8377074e1fec3fa837d109a05042ee8d1586ae4c3460a4bb986de0dcc1b68bb906aa2eba289d0e10445036e129935906de0dc46ac864105960b440898d651a2211ac01e85430a8e144428980b304120b3c6b68ce11ae2354c2c28d4901b61db440b8445096633946b0809d0e82015402e8ca907a63572129d35904a6152c70982cf05a237a4695803b08d24c643ce876719a3119406d425384a60b4466884711b4d1dc63b88cfd8026007c0654cf182de4cea66ac3a52392110a668c03f04321e743ba93591a6e118c1d24469822611a2666c35717c9094e16882531c3633d46958ccd01e600ec05982cf1bd208643ce875719a204346604cd180aa05b403c4ccd80764d64709811706de0dc410c879d0ece33346d180a3194a14c41658013019606542328140999b02cc6df803b04321e543d4820904b20a1c42d8e0f014a0e646df935904261c341b781d906e20dcc1b6854f0c820b3c6fd827b059637a467285bd00260ddc264853d01962d2c3768597198b13d43364cb9861e0c4c53b4ca586de0dcc72b425385a2094c9ac8ca51a6e118c658c03f24e220d2652c253187b00fc41a8bf38f3a1dd42e7c4710749094e10b8cf50f2a43841298cc117e6387c2e780b30afa087438b870506da0b3c6fd8de90c5a36fc127837716ed2fce2c28da3016615846df8287044601741e88e0a84a71e548708cf50166158402a822304a6387c2c28da3142b0a1c6df458586de0dcc2df8e5684a702cc2b080730f2e1d1412985cf0b09094e2be80b3043a0dc41b682cf04a646cc6f44a07842e176e88785da93e301f48bb85868f6733a49b98cfc8f63183c2c246fb8abe161a21dccc100ae382a1b0c7b10ebe4d1a198c2a9055629ea12dc63f22f503de08b813e81af0dbc1b983788167035c1b88373016603dc403824904b610ec3d98331007e00cc654433186e20dcc2b782430032003c403824906da2fcc6a5854f05a2353c6ab837706620d8407980cb03661bec5dc82a90b5630fa1b0c37106e6201c124856f0486003c6ab82d11a9e32a400c804f06de0db403e87550eb21f7c3fd836113e2304c430832f0a8e352413b8d7093e30dc41b9854f0ade090c00d800f018e1bec24281508df70dc41b990bb041e1c340ec8d6908120ff46b88d6119ca16f426484398c7e14f21b0c36d0196283c0ca81b3029a0d846b484eb14210cc66a58377195215f41b781e306c607441b8837306da044421c8ce113f627c45038a0f05b616ac2d68331081a461450a87270be21bea5f9c54b06e20dcc2b78243009e201c12482190f3a1d5c5f98d4519692fce2a582190f361f7c3ce87750eae0dc41b9856f0486013c61e807f0f361f7c3ce877517e530f60b98bf386e20dcc403824905a232e42b78243003600640078cbf06ee32fc1b78373074a0e8c22f8151032a0d6c1b0832f09d632c46688275036616fc14147b384b60dc41b98807049236047058d59198200c43d982148ac714c413a443b84b60dc41b9856f0486013c4038249087635646608d2b006205b403f87510f2e085221dc37106e6201c124856f0486006c0278d810876152c01f8563194a34bc10c87b38f3a1d5c2b2c1731c45158e01f854b04321e743b3875708e205c409f811508d201fc65c446986de0dc4650443b86e20dcc40382491b0235746548d11006605b4711875521fe10ec238813e8877045408b8d4f26b2359221ccd4b01f233821dac033074a453403e4379850609e42df827484b70dc41b9856f04860064027800f100e091c1248d811aa637a465d854b007e08643ce875700fa096c07980cb06e20dcc4038247049232ec6a9803f1b02152c10c879d0eae1dd41d2825b06f206cc2368df286f30dc41b98807048e092465d8d53007e152c2b78243009e348c6c9846884b737b46dc8cf100ae372a07bc0b301ee055e0ab85450a8635620abce1b0a9635b207bc0b301ae360421c8c3d040e1ecc70d8e2f007e331468a8cd500ae08643ca879d0eae1dd403f807d074a374c0f987430f52035c6c08e2f0166386c68a8cd500ae0c2c1c6836f06c60dc41b680f701f2342413b8db51c0e055c12d832716b22d8c0aa8ccc82af07cc1b182a506f2216c71e85bd226e105c1db83b50a2a158c2b2815704be0cd4199916e84b7035c6c081df06de0dc4389837306da365c5f2832f1bca4d645d2825b093a391c3a0843b17e5365e1b7836306da055466684af18313336197833305d21f343be4cc59bea00fc6c08e2f06de0db410c879d0eae331466a80571bce01f469e82d11bca381c6e9825701f20ddc6848b6304ee333267cc25710cd331601f82190f3a1dd41b8837300c6090c28f852b26723312666c32f1b6933161d2845f08da4cb472747b381ae02cc61e843919f21a346ec85530cba1ecc1b88373007e086466687970e8a33140398d970ab2095c11e4cc59b020dc41b9937b198a16140318609048637fe29485e89bb3035c05991809b2f00fc10c87970e8a45b267cc0d7016630f421c8cf908be365c6d3c03f12e9365e2a986690f67035c6c080b31c16157c10385cd06e20dcc10b87950f3a1e5c3d487570e8a16242c386090e4e17a429485bd0b7e090c7078da3009e018c42d8cc10be200c43d9807c99f3035c0598c3d2626035c0598c3d1b0233e4705855f0b12) (ReplayFast.packedGroup 6 0x115a6aec63f2315355e0da84fc88af048c22b4d4f8736453a6a4c2d70571350667d919719cd34f601f8ce29a6f14142848d338b7a0fca693c5430a0e142499b8cfb232e436c6734d238d8e06441a74d2186b20d5c54e4d19a48e497a68acedb1e86100479f4d11841e093a686d2db14ad342639c86a89a0b1cd48884ced873e4a142c34ce98962377a40ec05d044511160a08445102e1db23e3c81d0f8d33862218cdd800e0ee2652c435099e3292654c6bb0989329626284b5080a319a5f4c19b176f440c10c4bad89622afa53bc529047d28562e483f890bf492c10c47b38132101c05c47b189f6061c28146d189f6140c31bc18709990ede2af8057076d18ce17982408b0b158495a44698abe162221dc68925b90d8e135818d06910d7601d832f022a098c3d787a90f8a1e5415d851104310d6e01f922c82af117c4ba400b82da055c00582b788be1f220abc00b02da036c6ea80b31a560adc16c8de9263237ec6ea8d2b022a00ec22f87950f3a1e5c40b87670e8a050409f819f1c2e366c08a845f016611dc7098639088605bc2548cc10496055c86d8e1a856f00ec6fd8215022a117c3ca879d0f7e1d9c15c81410c72067c70984771c2d0ad600f82748333046c0cc425f8a96097601f8218833318e4222400b82da002c0cc8dfa844336bc41f41999a4e026e01f854b17e60862005c16d01b6002c67a8ced19ba00fc2a5811504321e543ce879b0f321e5c3cf87bf0ece1dd43ef884d0e8a0b540cc82bb0a2e18bc04d8d0d04421a34352916d1a1108862a9935d0cda3414365819f06bd026e3df87a901361ecc1ff8471074d066608a819908e205020ccc32f0f6633a408a838d06e20dcc1b6819f06ae0d4c682817f1a1a1bb45fd8bc1056a04620bfc3ff0b66177208cc0b304120dbc1b98221043e1e443a085b1012a09d2005c16d01b6002c695803b1baa02cc16a819904ba387c2a482190f2a1e743cd87990f2e1ea43df8767109a1d1404d8da3194a14842988dbf0cda1a343528e1b0ac21ec204dc7df061604540598363065e16d40bf82bb056e097c13186d10d9e18cc1718287051e0a3404d883f10be07240f5811884bb16142a98da3065e36fc08a80b306de0dcc143931916921e5419387bf1aea19b20cccd2b01660dbc0e881d906e61b2c0cc8e1f0b0a1bb46d18e1703720cbc0cf8a1515f9066601d854904321e543ce879b0f321ea43df87570fbe21340bf8da3194a16c46df85d90c1e386c1e783db0876363c660417f822a02cc1b1832f0b6a097c13182bb06ba0d7c15b85d9051e0a3404d86330c6e1cbc0cc82e322dd002e01f854b05aa08643ce87750016173c690400b807e152c10c8799109a1e543df87a90f9211c40058d1926e616146528d331a8216c429085311a3a0ffc2ee93490d9634f4352866c80170cbc0bf825f04ba146400582ba82ff11a40594119865e1f7c1ad81f50e4a0dfc3f587e3039220e408c809b0d5e05fa42fc36f06da04e41ac8a9c8f93152c6d34469850e3472129c7ed10bd05b606d8d5919c205b46a9825305a63442129cd571a9e094c0ca803d022a11c40a0876d21fe1efc3fb84691a920cbc15d85110749094e23882528f871cac1bf4253822a355c059836f06e611a46a4832f04a618e46b28d4b050e2ec457e8477033e35a23d2c5cd04f5094e6ab811508d23524197803d071a02cc104836f06e20dcc15d87c70f861f243b390dd04a605043d68d65033e35846b484bf08ee33948978be9176235c42d882210a8e1e42234d3730b0a32946b08d710b620ffc2a38d1484a7355c3fd881f08861114259825308d235c42a383a488d312cc3768ce51ad212d46b0425381660dbc1b9836d04a635c42c28d491a960cbc1438bb715fa0d645d642538f4a0ffc6b09143084212346ae416d99c205b471984691a9e02cc16c825308c635923c2c5210a6219b2129c45f04a618fc091845b1ae206cc25f8d6107fe355c1b7837106da2c345f6835317cd11a66a785851a9202cc16c836f06e20db46ab8d4b065e0ddc5f2425388da35a20b6cd4f01660b64670870d03b205b428885471ae2094c3c28a771a2211a46918d65090a046c6b484c9057233943e38d61103a12d42224a77822a00f409f915905711e162c28d4901660b641b7837106da0c4c3c28be484a716146a482530f0b0cbc6ab425386de0dc45f5866317d105b66a780b305b20dbc1b8836d02da094c3c28bf117d20c4c605865d1aae0d5460647859a9e05b4688825301660b6423f8d650c72046c0b982b919521f1c40e8443091a0f446ae42539a2202cc16c8253023611a46b242539a2202cc16c8ce11ada29dc69b8d65006618e415c87c7103a1114691836f06e20db40a6825315162a344e08a4902fa0d4c3c24d6d861602cc10e8371021a09345304d3781660b6453b8d650c720ae46e187c69a470dc45494a7781660b64234c37108fe2a4a0b6cd4f19c205b405982d91a9605c4129c37106e60db45468a77054a27020b6cd4f01660b64185821d06e20434654824d02da298206dd35904a6036c6ac8ce11aca0b441678d111aa6355c234846b1a46352469b8d4b01660dbc1b9836d050e0ddc5d68bbb15fe0d5c3348bc09a6f3444697c03d032a473268ac03d06de0db41d387fb0fea0df442681410bba0d6468a4d23807a0dbc1b693730b0a)) (q (ReplayFast.packedGroup 6 0x17346d3c0af05051406282879d0f321d7c42680bb0bba06542804d81890a34f471b879d0eea36046ab8e109b030e4c23187f89adf158402a82229a7f10047104d3d88f2115a68fc5610abe345e6a391971abd342e20083a299c34a241d145d782d234d42eb80af1b86329469684010132141c670868d08ee34e42468e2f15813386696803902ae150c1d187f30e8a1fec3b08c830a12160c30480b9886603cc05c4ca58902355a2ebcd310bae0f2469645d782d237cc0ab8d35080200e42a1816908be0e9c67086cb0bae1bb46a145d78fea213420085430b6632942eb4ce182d202bc0e981db0a0a06d427f4ca58c1e347a641c5070a1215842af8d17232e34c240ac8150839146628c851519c12cfe28385090ac2157c599cd8b232e38324c5c5070a0a14246498c8307c231ca21fc3d719a510f602591c087cf141c28485610abe0ec66cc91971c5905a60b48b3310ba342c6528e19080200e40ab85431aba391404c83910a0e14142848cd718ca319c630898b074e10f421f83e70fe21d043c9804f07622cfa66bcd5d08c63912652cd0b194a11b420280af19ad32962028d5d015e1c2c0e981db0a0a385425a8ca509c606ec5954d0b9aba02bc71b8e3b1c22102c2338cd783a6076c2828c6709ae06ec5934b339aba02bc0e981db0a0a34ec69a81b71a7212d466b84611665335e69a8d3b1aba34e438584e3194905a60ab81691a7634d404c84051a2600dc64f879d0ebe02ec0d08d28993f151410d4c75a692347a59fc55922aa38b20b4c47f090e117c0ab81691ab635ac6b38d630a8600e46e58975896a1fc440b819905a235420b4c15708be121c23f80af0a0e074c0ed8505037605a470a8e111c3237f425a81a11672198c59f4169806e15144ba41579c9638746b7854b02d2342c01c81571bc9318e8e481988e931d241d047ef86fa050221bc5050a12450a0b4ce4b1c3a379422f84370a0a14246d38e51090a11dc69f8e49007a05bc08b8cd71a7a06548a18e3f0fde05a41e88e31131e1db40a0498f8e86205c22184410a2e0f841d941699bca369c7288d3d0fde142428291431c7e13e47258e1d090a34fc01e84771c9210dc64f85071c9e31bc63a898f18c61fc425b81688fdf37946d38e51086e121469f816f19ae11dc3f74d3d9b4e39447258e1d1bca10dc85d8e591a7a196c6c08e2e9a7b369c69e8e50a177141437684fe9b4f392c70e8da71c9e1fec3cf8d6f007e392c70e854b0431393e7258e1d1bca117c72783a09b4f392c70e83fd1b4d392e6f28437090e392a723c4b10a0e129c6444d57a6c2074c0ed850510ba355a6f2cde51c3a391c42e8d3e9c8f379470e8e47086d37966ae8e4908c63792727c03f1add379621b85070a0a129c6428e4f1916135427d8e5082d307dc1c9811702d237943c588372605393e21b84a70a0e12c432e8c889c9734fc723c3d702de335a719c4b1190538be28392d48e8f206c3a34e2b80ca4552713c47b1ab91fbe3f78e489ac314146b04e098dda141424284fa9c0f15548ea4df788020e9a6f9c0af1b87074c0ed85051aad2cfe28284a5167d11f623e84569b27141c282850907ea0fcc00f853108b934f628284fe959f1c0c38886a8954b141428480ad0b920fea3f7c48d07a238c221bc4370d962a9428284fb09fe117c0ca8acf0902121423b8e1d1a7e392401e87ef022e364a567c505154a10dc36584fb1a7a2b3c69b8e3f0cc6295e2828a5707c2370a52bc50914ad2b3e5528505086e1b2c27d8d3d1bee396221bcaa51a7a2b3c72c84371be637de6c08e1d08ea392424683c91c6137ce21b8d3d1592196c7214437959e2a9469e85051be62b0c55f84371aba39226f9ce591b0238746f68e3f080e4d846854ded8a0a14241fa83f3002214841d64d819b020ffc71f4de581b203743a04acf8a0a142469b8e3f1bca2b9456783e1159137963768aa494af12945664a518a0a14245278a5707c22942569c5ef01aa45ba552ce510a0a2b4c6868aa503a6076c16981b89bb3141c2828d4e9b97102c1d34dc3894a2b8a6cbcd9714ad2b4e5528e5103a6076c16981b915a536d60a681b89b2f134c5274aa59ca214145528ad31a1b343426b84e915c92b4e28286690caa462c724846115a6135c5294aa59bee394438581e10e06074c0ed87110a0a38241c481bb037205341688457060a0d347248aa50dde339471f8461096a2b4a552c5051b2e2ad4552835515c9365e28284d509a22aec54d8ad9061e198c9624d3d8a0e141469e8adb1b2e394426a866915c1365e6cb8e1d0a12141c565850515b62b041f08da79b0238fa6cbc4811a7935b6202819d165134f66cb8d3d1ca2141c28284df09a231ba69ec50509fa141c0e981db0a0a142456d8acb158235b469e83e11a16396471f840d07e638740da852123a9365e2838ad09aeb35d42854d938cea04ea6c0c5050a12450c69b8d0b081a39626b8cd7106fd35d68ef861a9ae347943f44d3d8a12141c565850515b634dc69e4d6d8a12141c565850515b6450c69ecac107c238fa693c02d01f233ce984808284bb342c12e8d270d2e0b4c6794d2784ba35a468585431a4e21243ba8d3d074935a622f846308ae340a12ecd0b19be00f42a18471074a1fec3cf825d19c5359628385050226045c08a8d0319de192c22e4d618dda13ea22bc5070a0a) (q (ReplayFast.packedGroup 6 0x33c46738c3d1b3211b46ae8d95091a12d46424cf194a2362c1fd857d0bae364428380bb080218cc6788d5d1b2933c62468c64987b29446c5854307f60ebc2be83dd07ce1414284810d086613f4304819503661fd4319803d074a1fec3f9837d0e8a160c2588d3f0276045c6ca4a5194a2339c61e93611b3130f65288ce7009230f4657c557075930f62eb8d9107ae121c65783fb0a0e14142be87f502de11ec6ca848d096a2b6a528c5d71b22074c0ed857d015e02ec0988ca51b3206dc1eb819d195e05bc52845d78afa30f469b8d9f0a82175c2408dec8a3b147422145d7954a35dc69b8d9f0b6a10dc6738097017600d42eb8d8a987b15f421b8ce7017636645528d770c6630f46c58543007a0e9421b87fb19ce1d84205819d268d30f60988d9903a6076c282843719ce06dc0ce83d7195e2cce0b78d96959f01040228cf68c671194319845f12eb35742388e148c67329431948778f2e08623e2c8030f3918ce22f8d5d08de119472243fb87f6115e28385091a2d0fee56789751a820e4c1fd8d1f006215f431987f508ae1f14243846726da21da567c5070a1237148cb8d7a8f8b15f431983fb0fea115c12e85070a121f148cb885d07b91f162be87150e0618b41288d9f0c1e2e42319c63307f6347c3e280310a8a33c24bac3fb1a3e00c428385050afa0e6c8a789751aba346c22f93410fe9119e28385091665115e2be80bb159e1fd428385050a12117c22b8d41187a465c6c68e0d08ce11847164d8d8afa21743fa4c3d8afa1fd422f84571a8202ec567850517e6362c23384611b312fce22f8b3f8aae42ca3e2c117022a2cfc6a0864b12e918ce22f84650f890fee1e883d71c1a357c2a286330a5215f45f98acf07f6389461e87f504ba346c71a8d4107fe118c9914c3d87a230f46af4bf3807e15142be80bb17e6327a6c1c5451b41358601d8218967f141c2828113022e11746a046339c56357c59f89750afa18cc6a4c2d10fe9334602080a3222518ce59f89751bb235043198cdd0076151410c879d0ece31d608b8cd0967f38ac6c680630e2a07940f0871105662cfc1828243053e31d4641c13105a931d66af8545041a0f9c2be80bb0fea2b3c68d8d410c722a947128391042e1e543c985b304ee38d259fce2b1abe2cfc61ec54507ae30f47064b3f9b1a09142be80bb0fea31d456746339c5618ca4bac5070a12360a3e2cd5d1a8118ce6c6824500c618ca1f3c3e71ac2157c2b0850d0a2e156428385050f8a35041cd914f1a36357423d863f19062cfc22e803d0226006c1d291ab22aa1fc40b78d8d198e376c3df8974930f00ec09f47c5930e10d41f38d610abe1584286855903c2076c16982cf0f8a320c097803b022e37bc99d49759a9225d26f7c03b072a1c540f2816f1a3e0f340228d8d1c02083c122806323f62fa40148acf01460a7a4c3cb3f130e1f12230c1b309f90f9e2af856108be35741f38d4108c62cfa1f3c45f0abe15842be8d5d1a82119423080bb07ce4d845674d618abe15842be8d6101762b3c6f78d411be6118423183e726c22cfa6f9c5610abe33742be8d610f8a1fd434b87110e061aa42868cb1167e121c6f94def8afa358468d87f49ac315842af8cdd0d2e1c442be87030d52141c282850902e223846b08117022a35048a78d839bb6465c6bf4d618abe158466e81710e2215f438186a90d2e141c56f849f0a0a2b8c28691ab167e390c2698ca507cd350628385091b2a465c7144d1f8a0e14246639197195d337628385091bde465c6c1479199921e42567c5070a1235024bac24523191f1628385091a3d09763fa80bb02ae141468d825d1ace338c672885d1c12358c6ad8d6b0a860ff42338975073d1e8e4c7874319b91e6e3ac880484bb09743fa82d3159d097612e8d610fea055c42e85451a362cfc70a8d8b05a637ac1688dd70c72046c16c82b90f821f143d1879b044a000410c4d8180aa4c2a6b0c7f51a3609746b0885d1c2935862848507232e09746b087f50176360442e8deb10ba38342828ce51c22055c7048e19096a141c2828697091a324a12ec1570a8a1fd468d80bb0a0a00fc12e821919ca1e743ba83a3074a38242318e4507fa38da6b0c2d30fe9346e23f845699bf097467b4c75821a46b23fac0bb02ae337c68987f51a86151463a8d2d007e4db42828ce51a6a0e8c1d283fd08be358469d4c758a0a339469a85451906141c940936108f634ec69c84b507ae0f246538d3100ae12341dc8adb0e8612c487447f598ea1fd21fdc5050a1202941fd4c758b6616d469a8aa51a351fd60ab8d131c5e34e46ae8d3f08f6117c6968d3b081215141cf87f5109a31d2717cd130176337c0ab8e2f1a5a4d8469d84371a6a100c25a85070a0a31bc24683c91a6138be28285091c5e450c69a4e2f8a8a4dd270ec1fb21b1372e105854126bd370e72084b51c99360642e8cf69aaf134c64d4d3f88ee35722ebc40d219a1b2c6e54501a50a0e8a241c055215d02ee05d8d3701762a940b4c0af04f902ee0ab850502d2175c6e18545006e382464f879d0ebe120c2808e4109fa02640ca80bb1aae34fa280c1570a8a00dc64f85011b01120e3ce877508be120c1d28e111c42140620385b3013212142804df39c8e2b5a6f2d2850749372e28284fb09fe117c0ca83a7251202ea6e1c1690bae370c7048d729b87) (ReplayFast.packedGroup 6 0x3f6e55c84ad189938067008fdb1fa20ff47ef507980de08fa73fc06b1cfd1e862b08d6f0f42161a727c72b03ea393a836c4b109562b52789c7010e1e1aa2787c3d109353c36339815522dd200e031806106111eae8df824084471eac11147a78f4e200c88e4e7f85ee090272cc05707693946254911c9c9f4b94993837a9c971fc4724c7430771391e0178e7e9c8704940f34e3f83ba0442718d129104d38be10183889c5704ac22e47b38ebe1eca700ce011f9a100c7e44e0187fe10247eb4df3806637ca6fbc191099937ce03e8861a29a21826f7c18506993786072829a9bb720c442986129b5f0a643034da19e1e0ffc7864d9f88023c4a6cbc1cb03ae04426cac1ff0369108e21191369b230aa42c34d8d841e42da503c549140d362e98f931a9b133c8498a4d7f855249026bdc1f924110b1e29b82c699231a046484cb18a8632c25f4c03717d135de2a0936e9ae7135496b4d01807634026b6c1f924191d860fd87608b07135c2c14d69807237da682c36f1a0905fe2a3817e9abb0dac6d74d4981be49626a3c17d244135060fc92369a3f07ec90749698a9625a24c5c1611315175e22f85d69a2f1a0498e433f86ae0cfa3fcc1ef24750e361c687f890b7082c42d48278e62209a685c47f265d261628290ce92d300fc1d14905930a342c4b483531209342e1aa835911e126164ab898506ae23ca678c015002e46d2677c54310c1339e2a58473264533562da8260993b12fc1fc4c918a7214dc86980290786126a637c689254930f62b4856b0e352b3e27a8ace976f09946914b398146027c14f4b338a164a9c20f4acf888e26a252bc72d0ba646949584a51803e004c08781b1019526a60c384c880d301a40f3498b845a0c1a4bac11500b1235e2b0822291ab235446b853c90f707bc0fc81f51375206625884a514aa135c56d47ff8d1a36223fbc4a713511e8e3d1840907fe41e23d1d06f080641b23cdc5c9015a13dc1fc47718bfa14f23b0c2a901a64af48e946b38e6221ea319c6410cd918760bb81d70c39175e23289748b0705ec21fc1f103510e7e0f7923c80b71d0c3c983e3076d00260048e27073e016c6528e4480b70e7c1fd805b00120f9c2be848d0a0e074c0ed8ca510ba1fd40db8583087e0f5c669816f14a9160e3fa850707ae334c0b78ac0887f341c01a80b5087e015c0b783b90f3601ea1cfc3fb00b600240e981db099e0e7c246885d036e146623085070a0a139c26b8c6e88c3141c2828b2909a62ce21cfc4cf00b6002471381d303b615f468180bb026206dc0ce850507ae2ccc667405b80120f5c2be80090aae389c1fd936110ba016c1cf84610fea01241d68505199e05bc28c8ac31c86196c28ec4d5159114662be800907f6389c9b0885d0fea0e7c667802f02de016c23084371c6e295c3468d670a8a45e2230c7f50a0e14141eb8461199d0e7e2ab8e2726c2217402d87f500920eb421b848d07ae141c282839f199611860b78ac109a62b6a1cfc5070a0a12d46378adb09ca12c464a865b1315016e3fa84370a0e14142848e451c7612341eb8cd302de2b0456d83e1159500261cf857d00b61fd468d80bb0012150c1fd846119de340c6718d690c72046c246803f19a911861cf857d00b61fd468d83fb04ba00242a183e7086e146401f922508c114661c78d511ace35cc6b1820d091a18e408d84630b66147225bc8170885118628283a508be1184231846d1c890e7e2be8d4900b700242a18633007a0e943fd879f00b60e7c6ec84b7022e20d46b344b78c66150c8d5439f80b6002431985432356044c1cf8419822e04546f043e9894a2e321cfc5070a0a02e631f845c80b700243198543007a0e943f9874507ce12c48b6400987f60ebc2be83dd00b6141c28280b91c2a34fc31f845d1ab6044c0098e190c66151401d933b0a8a0024031863302e237ac1228093021a33dc0ce80588173016c31981171ab6151401d80b917d237f205cc05b1ab62b3c67b800900c6043405c8171012609146f540b98076151408b86332675016e1fd87150e06141c282857d01761fd412e8cf71a36388470a848d00b6121470c84371c2212d46e0862d0c1e324202dce210e2a1c0c283857d1b8218b43078add095a321a02cc03b176d002628280090a0e0e6c8a78d7f187a117c1fd8a511b16150c2be80590bae11fc3fa863f08ba04541f38d91075e0f7469f805b1b320ff48d5854309524a1a02dcd9907fa117c1d287fb0ec20df43f8874307720014003805b220e1dc4673405b9b32141c0e981db021a339c0db8d6c80b300fc6a34009987a117c5288d8b0a860fec1f38d95091a002440c881b0ffe1fdc1dc8001074900261fd8d95091a30f422f857d0bae36440048ce70176045c22184410c621acc25b83fb0bae36441f38a511b16150c2be80bb006a342c3f88743076610641dc805900b61fcc3a287fb0ec2100404c8c9d0a1202e428383e70c1210c42c18a1f0d2a07ec8b7400987f6123461e845f14a2362c2a1857d0bae36441f3800907fe367c3d187f1074a00f412e400987f60ebc2be8a5107ba04342468c3d08be362c2a185d71b2232741c783e70a0e14241cf87f10fe61d0c3fe874507720ecc28c8009000a016c02c84190f260fa431886b3096e10cc50f860903f6160c0e48695107d30f65288d8b0bae36441fd85070a0a))))) (q (q (q (ReplayFast.packedGroup 6 0xa25decc41054a2f1a22ccc970e0248f422c918313a51166380923d08b2325c85a90ef1aba4ef45de87230bf24a8c0fb85eb0e1e4efc06480c1094e2f6c1528c45188248346294bdb8e4617ac3878bcd178e2f6c906c4e5241a4baa9dfc701247a325c85a90ef1aba4ef45de87230bf24a8c0fb89fb015e0ac4955938700e6437686e850a977b2f8c1528c5e88b3325c380923d216a17dc4fd87170e2a1c3c45189f91142116412b824f0082018c121898b0182028404f820503ce05946ef4459914622849de8a430bf228ac06f8701247a285c398836b03ee17d405787090bd61c3c1858319140605545de80c901820fdc51284e50a1649e44158837075e20343a687ed1a9205dc1bd8a3d06aa13342658a0d09ea0d349758458a77b195433391b4977b27742568a330bf228ac45088a303ee1c249d68bbd0cd646d29ddc3bb18dd4ee6096845a974b2e945fb49fb8e0248f44fd53b3a76609ea99dc7090e1e280615e933b069927ee64b85ab146d27be4fd89ef140136ae9dc8dab06260c444fd53b9942e274c1868a02974b0aa45d252798e462cca877c983054a24f26aec981054a24ea628c7170e2a1c04387827b042219543b885c321dd2ea61528ba893df0a9c4f74bd9978a0a9461f4bbd86160c6432a8a03148605541ac88630fd61e1c6ae839f02f6283493c8a3c946f42d4509c4b1066127de51b8a1313ed28de51b82a9054a314251bcbbd05562f62509ca13054e28da8c1cab9054a2a1a85ad3b9216a316c1528bdea16b42d48c153b9a7722902198d3bb0662271415389bea7772adc4e882a515094ee685a8a16a76f09ec1c380a303964e5a9dac4a717b54ece05180caa763005401080caa75f0efc03842b1801e0ac29d6ca4309d22772224c70f092a497c2244a9d828a06d214ac0df05292926526830f14912a2e54e830f15154eae4a4830f11754ea64c1830d12a1325e0488c96a74f0af41b153a584b209e29d1c6ed1b8d4e862a985e8a2531c5c38a812522514e56397837aa70726cc4c082a712754dd6395837a9c871c5c384871504f6390c9c54c97992e18849ba4b1386aa2c4a6abd2ab18fe4aac6ab5379824605429bacc9726bf16e4216936f0c0d0ba60aa82e8a16f4de485b4c9788621c0464b8e2f18ed325e216935f25b64c6c38b87090e2a1c043878c9704a2083c8c4853d0b8609f406280bf25d6434c9ca4c97885a4b6c38b87090e2a1c043878c3d079e4dd4303849b018a02fc29a90d298ef31dc64b93798962129456e4c9798ee325c9c14c7798ee12c42528ab3054e2a0a63bd383094e4de259ecb3d18ed4e7e1538bc6a73b174c6b9539b8ba646ba9ccc54b09052c8e58d85d31645038e0718070a72f1c241a6938aa72b01bc1078571072e1c5c38a870f085a181c8cb85c3093209f4084810f025648529c9c55f1aed4e4602b90aea69b2a5c1878ab6981f303c9a6538f8a92379a88bc031222e085259ec4e709a62cf29c6c1fd03e207dc526498b93164bda9c5c5c304e94e260ff80c7022138fe0e68e3ea7074e0c573535f8a3e4d7a9c3c25104ae0c649a3538598ba2c7c1ab8c16a7072ae41538a86a6ff0a9c53e537d93160b1a975d25f25d54dee108827ca6f32f6c1538c52a6eb1c5c38487150e0230f430385c304f94dbe2b4857304a14d7e29086069be7151c6f952fd8e2e1c543878071093a0e6c97e52db8a5a4b6a9a3c7170e121c543809346a6b317041fb53518142027c0f3534989ce2dfa9a3d18904854d0e2528ad0a6830af48bf933b83aa0c127efc39b1fbd4cbe00f8150889311248da532d9fbe1262993c06102cd37be1628deea6470c2c126494991860c444a452b38422083c10992b2a63b083c126531b8a5614c4303478382aa1e0a98ac1cd093149e61629278a627112424c530983960e1a96ec49508f60f7296dc5330c0d4b5e1dd8494a5ab0af41a652c58122095295ec20f04260c0a95ac5690b5d4a96018911726411dc63008770a5230b141a64d9fa0f6367c8394f839f06118c7ba52898e2e1c548738150a50f06148bf52718632089c938444d889a1312942c04702a149c61608302a4bf0e6c1cb8494a4b305941849105248f084c1cd864b0a790c7618e9291044e2152920c7010e1e16b4354523d86460e0a91dd105065548de35a817d09754896273850aa44308441078de0a41f112424a520d875e2cca904c53d089244128c0c49b230212528f2d2a71a9147762588ba0901f351c4078d48867b1ac419e51d589622e1a8e4c4f723ed470615e90f6a34b059418447938f261d3a8c6c227049d462e2538b96a30b1e9c40e4e438312390c1a64c0f86260c34607518182be116a8bcc22722ef0c64127516d857a45fc0ea8308a2b312c4532514f8e6244ac413514d83aa132a717c3231c5d01e69848078a28f157c9a24c87894e321a679c03119e544a609481e6a17f42fc7858f0307fe3c12889ced91da2101c73251118322062422d510f80624c8402b911690bf217c37d5107a6261bea881c165060d144e2898794a1d34d443cc50dda1ae03f240ec567103921de8538f270802425a3dcc7b910ed436e0f7835910c5336601b8cd92686086286cd2e109fd433e0bd8789255d43364108d46a177465c8a3829aa16f2b9c64bc4a7192d41b653884ad17213f7e2258028991b41b457384ad1919) (ReplayFast.packedGroup 6 0x46e65338b8706262db28bdc867202215147c94e438656219c7448fe509063e4a6fbd1a31bed38c608b846b235537de13d85c304221c0438486ef018a031c05f8f211c6214f413a93590ae204240878e43244a13f48bd8df698a315cc13d82992372314253fd36f1bc229fa9b7c35d0cba4ad432a820f0ae6468c8774a7f87ba10b453f4079806201e29b6c5470a863f82996c5450a92152c84b52fd8ae608fa96dc04708f24de2953c16f1e8d4a4e184832a9aeb1cb46ba5225a1a64bf24cfd0c9133d2a461878a90934b1524857499f934a12944cf4bdb84262f6a910c64b277138be01d8e6e88b3152410c44139d7e420c7e2907300664db4677435d88621c04717845901e61c24387835d24421ef413d86ef0cd21974267809114820c2c92f8fdb0826432425888d29fb71acc4a4435d812211649b7827b085a170c303409d813a0d72718c6670caa1dc25f7c42d25b52c3e953925694930c445f7485790ae2c3a4a4cfdb09624a4a42bc313149120664a4922488b34cb40728e31265a181440c827921e60a6407285fb0e0238bc2e680f30e1e02440888e3f04a207a42be85ad07aa0f3c24d845908264d4c85b8d190c2e133c42b93a99066457a393c72f06fd11662fd85eb26a642dc393861310ae20cc25884a508b14e1e20093818a964da25fcc30f06262a3a40cd32d2442181430185fb0e0238bc2dc85cd01e61c3c89b809104ee37841138bf9072e0e548d1857d0b5a091c92f8819082648949c048198e1e497c2f590b70e4e184c42b883310324e34285481987361c2426784c5103125269d5831312914e0674490091f26402c2a5805721920ed29afc72f0c314cb62f2932ca3bf477c30b532d81224d7a090c12102a14ace4c092a389622302949c4ab156122e6189830f117149d63c381a28c2b1cbc30a4c899912129c56b52678dea0d02906c4b109564d0a8d1c397072a0f728cdc267017e09f2436c4d910d930d613282c5236d2c3e587830d14b514fe132827a882714fc20984491302260c3de44138a7e11242098c3522570394718c0912711104e29f8449082638c4451870f25661ef2718c4491bbf089c6b9c31901220932209c53f0892104c61ac9d31146228425693171465104e209853e94830a6412644138826112491092250f79104e22480e5244207f430286030e121cc4520827b053609e42e68229015e031405f841317f2240c4b3919b24ea264a5fcc65521dd104e9068d23005226bc4c9899909a60f842858413101620b2520c09114811ef633387bc9483112413282990e6248840fe86030e121c0412885a51482209c3f588330a16133c8d186ef0caa19a44d390ee9483466c3dec6551e4114fe29f8449044e1c3c18c824d220602446ef455da56e13fa29fc4490bf61c2489585cd0a7e274c5208a17148636ac0fb872f0aba1ef450689dd84ca4b1a3dec1f70d620d546b991af147a13846748acf1465157652193ad13ba142c1ac8e308a7f44ac2e684490bf60a142f580e5186a2ae45fc8c5f055a316c39181550f7a212c04893890bf22c8429f854d2562094412b882f1062087418587cd10a60bbc309855d0b1130d622480e5244217ec3848091271217e4292854d04a2095c14c8229061609e40579215241a2c6461a520d83120d3a5f5caa9061a2faa895c4490bf61c2489589d31482285c5218dab03ee1cbc90693950fd633a425688331466142c98193ad159e28f2906c35504f60994506512b88924834048926704a130d60fe8c350e4a4aac8958862986b31fc5a38c3524eb209c2739275073d483622480e50bf617ac2be920d18be316c391809127122c8462092b10ba6376a906c449012248341269267853209ea912d3a911c1483622485fb0bfe181491080e501220c2c1238de104ca099c906810f050548369c48b1903fa15f42f5870f02220f541e780c5226e4bac85b9353272a1cbc3f587e91066214c30987a3099e142a58cd20d06aa0d6458c520d968e0d4c61a51e395ae0c34605518395d60c346084bbd977a2892894c4e50a1542962d5824ea11b48ac3ed883325613c5e0fd912890773c5c852883b081e102c846486d8e4a0d546a3886d0db544a605a84e723c529561088278844b0174112444994aa11243108282992f4a4c4154c4b829a06f20d3c4ef034d2e963ea926694ff15c43034a55992e1c0491e8a3693df2e944f74a318082032a509d3811426312a4ecc1f503d62762509c2a517a127ee5088a31054e27d22fcc5b90bd11126380923d089111669128a548893112450985f908b21c2438089fb0192030425884a5095629fc2f286ef09f22a041528ab094ff07ec2f5870f14fe0a9406988c115762ab45578ab309ca44a253fc1fb0bd61c3c45a8a8914fa29fc54184e501aa44a697583af24f127ee22c84b10892284c4fd8c9703f617e439480af27620ac49c38073008244a406590d5004620c49de92d10a1544a60fd80fd096203540698a7e910312c44404b3385aa195c0a8444988b2325c38784490192030425884a50956220443f89cd2252272a224ca130bf211643948c970bd64e3425884a5095627244df887f137627344e580df138e139c59983af0cd61122509c701247a284a894d2eb21a60f0c99650ef8b7235762f3853c9753213c36a4ba5974a0aac5d44a13992e284c22c4bdba252)) (q (ReplayFast.packedGroup 6 0x12341dc42238446152c66b851326d2141428491431c76189c1ff8e548a27335c304851319a6152c0ab83e719b34d8c9904cd78a26334c1d8854b007e142488c84328a27152c01f822307b6055c1f382190f2e1d142c38609071b142408684328447088c669838d07ae38621c6cd07006e152c10c879d0eea144c6b4838d1c75144e22f8cd6871b0e3469b8e548447341c6e880f9044638b488781570a2638ec9c38aa587aa3862289c3b10a0a142455285131b6633642a48d331ca9088e1d880370a0e14248cb8d991bb238ec5528db3050e088a6ecc3c9270e38621d8c5070a12015402b83b08a2700dc28285091a6e0fcc6c983f51caa14a47228095003210348aa83930a263864716880507aa055c28ac48d267d144e103800d0a26046c69d82d11bc5144e08b81151bc63764722450f8aaa4d52130c0490195088e04b82228317062c09742238a26143c286822304c1144e10c85130f2a14543d48260a6b715149ad45138a2608629fcc73d0c594fde33e84948c9f197c327853ca7eb0dcc301871aa7b707fc06381baa5a718fc23d866c97eb063c969478980824f6a36cc7890db12ad639c87350cd92a5655a8313061e2a5255acab506222fd23b9d319007604543b953f3895e2b829f8c4af15814fbe31e863f13514fb60c886c706991a6633e915084a7094c34c53eb8a4e14e433653e98a9e19b29efc3990aa64f7a9f3d3c50c7e18ec0ef8498a5a7062c01443f1888e2fbc96984970e0e1a140ea90d30a7a0fc426653e583ae133290dc19124351afe35f86c30a794e7e9cf8c7a802b00540128150a65f004499746818ad61a0429e53e38092029406553e18b7616f426253df8b7a14f29eec01b02a14f6e0528028a7b3048c01442b98c720ae29ebc737070544660799118999333244024d1f89d20d6468f514f83fa453a9eac3710cfe1c6a9e9c66f0e1e0bbc10e82a0a42f177c90b4a15815a285285cd0b904854f46342849aa79f090417c871a9f0f3e1c7ba83fd1f014f2687993c907ed4f3632386430e354f2e340871b0c8e12729e4c0e7053d0abe64f87990f760aba3dcc7b9055d4f1e2b78240a78b18f431d871aa78705140a591baa3af037c8eb53c18cf619e429e4d5d8bc235729dfc5ad064e095a9dcc73b064a46528f7c1f923dd4eb62d38d08a3df47bc0814b5185561c9a35bc6bb0d6e1c1c32d865923020f0435c43ef87de10a2509c313224d020e33e849a8103020c000808093bf277c5a889e9054a2dda4fdca1313f54db62ba871a93bf4db415582a713bd4db65a582a913c54d0e98f80292376018c150531396f227ac1558b9ea5fb083c15152ef83f24d7a05cc0b909114b6e0fc808a8fa30dac2f987d1052544068f78100a07300ec10c91010271115631f84549943328416a4f47a04640e42358f46a587073c0eb80c71b2a2a740a580e0a4e33a542018e90a44b1c2437e862ca43b16442ce86b88b3f395c13d45938b36163c35c41438b26167c35c40098012055a09ec1172679000e0a180030279483e2a685290b761a7c2d751e1840e01543a5c74b04292bde5768af7054e2bc28e7c35515dd4726056937125de00a28d1caf116f60d5c5b14b4586aa2d128c9c72d0e4631728c7c02f0b9d453615492c2a20709ac8c745738b8615ca877c54b26d941e60d992da93b307cc4ec4def8d024c4a68bc73724793146341927097df1a049074bdb8be648725adc6c11bdd29fe35d91c892371a2488145c18af241e2211c5c10845042e0af8d16820f0a9c5a6408794fe021c8f0408d96b631ea043ca7f0bca246c32e8669010e043452a842d0dda1954628827921e6042c083808d0bce0eb468c935282171c24387849b229a4602083c66918ee43249a189a70f79021e8c98655072e15c48778a550cd2179453f808d010e246c1ae8107021602fc06382772346473c16a8bef17b5464e1ae8a7f010e4bf414c810d04f12d6e2588ac492370d7453f891b0bf6464c934870f0bca09ec141865d16b6028c0ea92248fef4eb43fb88dea75b12c425288d4a68712c49a1491b94fe246c8f05289a6c20a0a8f0c10d050530d65798b6506a62db24cfcc351e41246e93186ed14fe1734185835d0bd619a432e82d30656398c9c68c8d12920f4463790c9133e37dc63b891b0f79236e25688daa347010c944519380c64bf2721c1d509912d265a48aed06a62d2a53fc43114fd36be072811096b72d6c1954c87a33a296a30ac6150e4d2b766438ad5093e2b72643c4ad190d186639691e10c3129fe53f82830bce16e46d7926314fe0d74384870f085a197495a8e431b2e38fc52a827921e6195433486ed0996468c3de84272326127463b5193a3264ee416a518b94e229941538a5ea2f745ec53984a514d945ee258918a9c870d742f38daf0cba4ad421685b924c629fc7214df79bee1c9a721c0f30e1e38fc13c8573060e45ec72153ab857a46da6edc72d1bb6142a6d7ca7f0506197453f82790b7210b42b99263059e29fc71f835d0e1e4a4a2b9c5731b5d2d6e167830890b3299c5b6830d16b5181e3598b6c884f15c421386068c2b216430a535fa3e237de42c935e98a3080c1c24a7f886229fc333835d0caa19a432e92b518a237da53fc35d0b72179c13b86690cba4a0495a8a7ea6df2d3c5b882a717212e065c084a714cd4896167939704f5) (q (ReplayFast.packedGroup 6 0x2b1c89f8d8b09ca2b7c0a2850b229e056c33b882f06161f3497382d48c3b173456384e5235d05f66cc8a5b15d6368c21f8ab91b6607f4391850b10561f540ff858301ca0a7c12c837311c2237c9038267018e4e2455486b1068218740be8ae30a0a2a7493e8d949b67160c1aa920715513666575858301ca375414f443f95d61c8c9368aa91b6620ac41687d50f02213c6cc8a5b09d20d5c0bc922b0db610fc6e8c25902d317340b44db39b66366452d4db3a5622baa6d3c6490595335e29185e8933f0aac9af47f98cce267a2c1ccd715d6368c2c185fb15ce1cb438085eb1b4e186428585cd106220dc86a87ed0ff236cc55c47f999ae2bac2c185fb15ce1c248f887f906aa296c4ee8aa89b67335c57585830c0a2b3438091c322ba296c4e98dd502d24c026d3c1f103fa296c8e18ab899af160c2fd8ae70bd636cc66b85cd0c3207ec0fe89d324c62ae266bcda714b636cc2fd8ae70c0a2b3439687010bd644cc5718ac7038a45cc55441c587c21ad40be8d4719ae20940e28811083936ce6d38a5b0e121c0447088df099e1bbc2a993171e422b5c9f784d115c5369e0f885830bf62b9c396870911c2237c6d9850b106e1fb46d38ab923e2467443486410cce3c826d3c5fb15ce181456681f10e5a36cc285883121aa160c2f586190b9a498c4e98da7260136ce2738ac68b07160c6e88aea8b0717ec57387010b06274c1558ab9247a29ca2c1ca730bf62b9c6d98a5b1baa378495888370fda20b4427878109d207c4396822711a22aa49368ab906b2218c2c1827891a313a44684dd584b209948468aa89b6717ec57387090e02470c4ee8ab9155207f41558db306aa1ac44e991af018e49926e8c5fb15ce021c6dfc9d305562ae468b8a729b6717ec57382ab13a629cc6d1835d15d5368e2728ac69b3345c41918a729ad712046574d59958e2ae40fe8d5922be20c4429882d0f0235aa2c1cab9015e031c42b839f873e160c5548bb715c535ae55c82a7150e0394433872f0616024412b9389085a15f442b8acd0bde184c2e6853f155235a614180af073d356655c84cf09be139c99991e310ae061c0a681ff037134ee6078ae6888b045c5f485110889041602193d881ff03fc0e281049a670da40aa878a9a5707541a64d0781aa4c9267ac4d307c2335e2858823097933061ff90e498e70c9456a43298e760ca41c148cf919e2b5c56cc73b064a0e0a467c8cf14d52b5639e838295431b0494848cf864631cc4e58cc114a61ca49eb8ad909d248f439e8ad523a620b442788cf154223461ab908d0db609643d248cf98e6272c46888cf24da05645404c73840631ca618c2031861334e02a8543076933368ef91d299830804639c381064629aa3ecc7d905dd2fde7ae846b20bd2ee64b8896d0051232e46588c700510ae608d82b89747151410b45a38b2e168c29e4b598e0e0d32083cb6d020e2e125a4caa526f52c8e2a5854520b92c262a68afd0bd12c1658284a127e52c1664584a915b12bfe57f8b0518e6128c5634b0589424fc257fcabf18ca12a46354afd8a5214842d74aa58a6a149c2f44a078a6614942f4481d84224bf23d9d10506591d7e63785c11235177633f8304855b0afc180421fa36a18b208cc21f04f635646df811919ea0ab407c8cc10bba0dcc1b793711c1e087c70f84070b6602cc8e885db0f2a183c8708e1b103a2a922eec37306de4dc4707821f1c3e046467a84070b6636fc15682a91ab2176e2a485db23a10ab608c8cf506e60dbc9b88e0f043e387c6ac91d1006e1ecc3ce4119843e387c1b9836f26e2383c2d98391015e036c6fd8d59001637542a482170f2a1e7c3df82ad0bba100c70b81b319a2330401890791c2618e408c45dd9b7e087c70f8549042e1e64426836f06da281c2ee82a70d961b4c70b81b31646144e1ab8c12855b35646fd821f1c3e152410b8799109a0dcc1b793711c1e16cc1568bb90bb90ab60598d591bf602bc10f8e1f0a92085c3ca90e1103a382c005837306de4dc4707821d06da100c70b81b3169233441e78250843f37ec6df836f06e60ab428985bf04ee09d467a8afd1ab200dc10a87950f3a1d7c1678dd505a6087a08cc11b02320ae210fc37306de144c9b88e0f01320e44059820903a20dc41b68d2b2352066c08a80b70e820a9410f8b0a95fb0dbc1b98dbf055a144c2df8275003e09dc67a8371194236fc0598d59006e37ec6f482150f3a1d7c1bb836f06e6144c9b88e0f01320dc41b68afd016e068470b82d11baa0b6466680b306e20db416c86ed17f52bf66fd8de91b7e0ddc059821d06e20db415482d11baa0b645ac8bf70c4e093a156cdbf016635646fd821d06de0dcc1b68ba31b464dc42df82771c1e09d467a8099055a0b4c6f4837716961eee12683db049d0ab601b836f03a20dcc1b68d2b2352066c10a8aff15fa0d541568b090556179458242ad8f321eec3ce875f055a0d4c05b4ba381660dbc1b8837304b209e405780db001637541978ba305b20b4c6f44aa587a6382a289c0b3050e368a23ecf8308e2119484843b1964e13a463642239ad6144c0ab847d0446386428483d70866334c07983b12549144e1118aa488fb11f42a485451caa189c0ab447d8c12088c70c847d07aa055a23ec2231c320f9c2c3884310961d0c3cf82192642000401d8cd31a760f3423e8e2d1c8a) (ReplayFast.packedGroup 6 0x220444281f1281a226428588330bde0e5c1cd926d11260d9c44e883f0ce619c4447843b113522761cc839b0d561ac435a88a7113a1cdc98484cca113072c1c44881a7722204451499584024bea47cc71d132a23e2662c14d091130b61008c2c870b08041c24995a4a2504247cc71d0046005c06588f8930b135c4d848f9850623e4a068985132932a61cc839b19512656503873d0bf649b41b98537003a14cc296924f15aa072c0e781d3253e43e436493ce92bb1ac41ab91ae91f3331493683950732422441d827f132a23e4a0a895ca113281c78fc73d24793316a068283130b179421949798e6e4c248bf48fd89d2135447e471d8e3a17eca08471d912e25c429b852507320e6c0fd8f1f099e1c744bd921b12b225e44c487230a1620b43c089851752331447a4ba9816a2aa24c2d4110b4e504478f84cf112e07ec4bc89890e46142c416884f07360e6438e897b2436256439c89850b9a472a4c2c6b10da925e61cd83990e3a25ec90d89590a0a3c7c267889712e250441b98735130a1aec27988f50e3625dc05a817912f2260c39490b1026e230a4bcc67d093e25e238ecf1f099e225c0fd94110e3a17342f289890e464c0c3578917975220b238ec9711e3e133c44b81fb2822245c38e850b211220aa38ec71d0e52472c2d38982a11350344b988211a8e2564132827e922f225c0fd89712822008c00b891701953c7e44b81fb281a25cc4b89411050a008c1ca801707323c7c065940912f6134c1f090332112505c48bd0cd239616ac48b50cd89a650344b9871d0dfa142c4ee882b219a2562a0bc6090c4e428c7eb8543007e1ee278fd40d12e618241428395073220ec3138d19282e25ec26983e11e3e428c1578fd6a82f0e641cd921b28124a7c262895911ea075c35d91db1312505612c908ca82750244bd5173a81a25cc1cd898522e625ec4ac84d303891b6e1ab86daa82310cca06c6052819503e4ac86af243625eaa06c397073203bc214490b83aa07340dc488991120a94485540b8cfa497aa04c187253d269e25884a72812269c33e89a0a813129c92f89a0a1d703bc8755407857a1772a02c31f0705500e28f852b0b1e087aa00c181028a06e29ffc20103714ff62e98618a7f70c5c56a53f38636470297ed2fd17091bae37586e50e3515762ae8502a4b7154c92d5363a6c627929f8c1b5030a0de29ecc3550db546be27481f1235d4e1e9c38eeb00723f229c3c037007e3c529c2c4c10d9138e620584011c712f6e27284df17292d2e5a58bdb16dd368e16582d488730e5c1e084391b454dee2dc85bb0e354da61dd917aa6c72db41528b4ca6b313845c44909922a221c1528908a667297c15489bca65b12c453a53259c760e1a97ac1cd03ba4bd26ffc51f1bfd4c560098092a5fb2db415589e4a4b30f043449258a5cf2de45b4835517414a9632a8dc6a523099413c525b9e4214f42df829e968b12ac5a252098e661aa2619c5b90b7e47b25a2ca6b09622e4a58bd385168a2c5c1ac8c32968b0d4c5a251dfa5364d648ef520188e23e228f8c9f7216a12a419851e3839e1c0414f51dfa1e60a728d2c26904f5467e4de8a65055629c28cec15f1b4543be31f845a9fa34cb48778fd10a823f3a89fc64d0cb214f2899c4b1173d446685a8331095e27ea872d29b21e5433e1558b70a1232be42588a449f072d4c15489ea972f12ac24f8b969e3747545334e5582be12625eccbd914451ece29887b29c8b0e5c1e092089c77073c1504e2d857e43da70fc63305a9114e1cb83c102be1264229853c9c3712c44de4e198962299a70bc6ff2629384e0a280ca9c1f03049974e0b8bf611226fdc2831bd3028c13d4ab1850a1702467c8cf1561378e2f2827a9bb3118c3e44dd58b820cb48ec90f7232d36fe37693a09b6703941504da38cfa1262411c17b104536660f884d70a1512ee41081c70975351639a91ca94ef1a248d2436186c23c6a3d9c2691e49146e02a8d4489871ecc8cb403588ca00d2221d0f304f9109623b8d9881630fe40588a768727171426183f8816328548ec83f4815302a421283f4806b05bc08b8393006a015c24684430a36145c1dc880506fa1d64006813b016201ea221c16f022e00d402b848d0886207c1be8759027602d403d4cc999920eda6ccc63f1ab312fc22d4ba589e2480455485cd0efe2e9413d4aa982f20d5c0d44a9d89ba433a411c1f109ae457c41184ba953306e49b081b4904f217408c4583850e35ba21fc4bf1a1505f62c1882702fa498c5399207087e467454c443f82fa10fc573882724c62ae4563858301ca0a8453982271ab2453c2738a99a256296a413c43f15ce36fc0be461d80124f122eac50724b510fe539817d073f1cd42f285ab239505f6575843f157205f42ea8a5b09d20d64958882d0f02467c1cf45d5887e2ae453981fd15d6160c4708195104e073c150920504522aa435883550c3a0a0c0d881af01922b1c6c584e5022646bc7e08f670baa40e2413c43f157229cc57588e111be2a640eb8827278606d2413c17d13a6033421f8ab914e60aac57381fd15d61c8c0578ac709ca142c86e85ab106e01cc3f681e503ae160c47088df04a2095c1158297061609ec41392170c520d5492a8aa8953307f4391858306e6238446f82a1053e481410e82270452099c5548a990d620d5430e82830192)))) (q (q (ReplayFast.packedGroup 6 0x1c1c266940b099e240c4d78999111a20ac4108d47069a259a447c88f0cc614dc29285330a5a2262176c5370a4a14cc29682ed113e228c44cc8991355228e331888e913f127c25388d3113b1294253866311c1226e2f88618913312c446a4897893e224e4d388d2911f14dc29285330a5a1f864d084ad11a9106e2f882a70c310bc605a876085db133c1cb8399073610ec92f8497281619bc37f87070e1e054c0ea81cd03ba1334214848b0c6e0bb43e782f1135e26643f0890313260f8420d47e1a8160e5c1cd849703ba0e6492f870f085226640ea8707099a26bc33781530c6e0bb43e788130fc2133c4c98d491a8e24f44ee8966911b12b40fb89a709f24c0c4dc42f1872e0e6c24b81cd03aa12c425588d305e24b3c45642f1899e06541784885933a35244d8480f87c2452231bc3970736502c21d88bb09622542245c30b101d106e41987e10c6d0bc625883970736125c0ee839924be1c3c21481d50e0e13340a9866f281610ec2458027003a008c00b88d91176238446688ad119607c40bd872907c2142c67a882f10561bdc3e6880d05e235248c2841a90c3076c38d483b8cfe0c0a3d6c11b065e0aec86f87ac903306141a4480f871220623eec08723d91cee39d83828e3b0af418183010e0e34aa2b3c86100fd08962b382248db7134c4074637a2621bc46cc431f863e262431b866912ed18de31b84ab130518de18f865d13110c7e31b831f11ea133c26a94128c6f18dc2e68723063e23d40e2892f0e3a1b6c31b85cd0d960714011853307320e6c27d921b04ea09ea36dc637063e23d40e2892f0fba13d44b8897b0ba625fc41d8897085e25cc8f286da907718dc18f88f50fba25c42e9897f09ea25ec39181c5125e07ec442850a8fbb18dc2e68723063e23d40e2892f0e3b502438e897b015e20ec44b81fb0ec2142c4bf882b101a1f744b84885905620343eecd49085625ca36dc4e50e461f74285463792e2139439186370db621d648b850a8db71b6c4bf87dd83f610c444b46db8d96182450382830fba133c36d883b863e031c47a47dd8c120c7c47a86cb281225ec26a86db140e031c38e46db838a24bc2f88609112e22340fd86188c6f0e641cd86b1281d0c7e365831f140e10ac36d431f8c6e1b6c18f842f12fd1b6e0f8872312e213c40e2892f07320e6c4b9850b105620b44068781109e352492b897b2436256455484070db518de0f8872312e213c40ca86cb00460e5400b83990736225c065883b0a1613fc416921b0f022ea44ac431f92e20714497914d085a225a0e2c31f0c6e07140df88f513121f744bf888510ea256435889710ba646ba43ac885038a0c7c31b81bf13121f744bf940d12e623d4013801d0046005c1cc839b243621d44bd48858fba0c7c31b81c5037e262447a852506ae256490385f90a7d21d69018bb889e723f44c28906838b0c7c0df81c512f632a437684f2838b13cc0e285e512fd0716a06897312e218dc47a84d7063e17bc39681c510ea2562279c027003a008c00b8bb9281a25cc31b88f509ce0c7c43a895902f207c4218897f0bde1cb48af882d0f0207144bd8ca909e625dc0f88283015e49dc4614875810e481a31bc31f01ca50341cc81bf12e6031c91889590c6e29fc4bd88750e3a25c42678d47104220ac218897f118607dc8af4875a81a0c7c0df89730c6e17944bf85ef12e21cb48b946378fba281c18f81bf0c6e25ec4c487dd12fe1c84a0689730bde03949188959018e1c7426781c512e118de18f81bf0fba07fc0638daf01ca0dcc1ca852d07320e6c2828637030e079c38489712256281c1ed82a11cfe45a443a90be8fbb10c418f471d872a0e6441d8970863f1c7418f87dd110a223c47484b10652240a447d3b905ae00742968397073645c48e183230dfe090497a849d123a12944924885915a45c419188b28fbb0c7c38e87dd063a0c5c8b888e88fbb23bc8b88323121d14ee1008b3a863f1c7447c831f099e14ec3ee8885072e0e6c44789550876129c4d6488f911e0d5c35881ed235e4ac413fd08d0b9a20b412c878104fe02bc554488fa4da251418e8912910b1f74936831f03da133ca06801d0a5a0e641cd82d706d20554442888f12be0354958882b0e9a05dc0bd8961099a1bf4384923d070e090471d488f899e503444784b1094e2664a058996911f05e40aa836903da03543a681c90efe1f6c554922b015e4e92442c1ed133a25ac06a81791a6620dc8e984b1136a31cc4dc47dd863e50343ee80d511991f76936831f03da133c3ee88e5117622fc358835702f24fec18b838311ba1bfc64b91d28fbb49b43ee8179117d1f763ee8837256223923eec36905ae49b40f68537003a1494299852d072e0e6c3ee878b02a6056c442824111ca22fc46a922b093a0964387829c910b14dc29285330a5a0e5c1cd88d5093a1bfc91e4881a1ae474a29dc71d0e6e4f5c1c381cf2822179487c91cb048e0c5c29d46778cde20e218fc4cf003a14b41cb839b1102221433b889f0e7a49b4449889d111e472c44c88a727ae493c0e790f9048e090421d831f113612944514899a4da224c846825923b6073c927488f83e217342f292d9114d19de440888503e2503444c84cf0bde1cb42858833219a228c39d8397073649b44498367113a20fc3379405070e223c0e68677093a226a866c72d099e) (q (ReplayFast.packedGroup 6 0x542173c30d061e237a0b4c03123c1005e36c82e7002e34442d5888a802f0c2c108827b14aa05a426e836b04260c6419384f110c61c941ac86dd114a2414454890111da0d2c1a481550ce61aac0bb8017085e23ea452ca55042209ec4318355117622f2431c0af09ba254c47189b703ea0554395867310c6031c45282a506fe1fac3b48d4090c705a426e836b04260844482834b06921aac0bb8017133610be9d8842f154913c6459821104f6173452a872509e21b7443187e51186213c36b48c38426084435586b1069622f645e84b112c91b760fc81f510fe031c45444f18e4a084413d85cd21b61f9442786dd09e21b5c10982110d561ac41a5895a8db30b9c108827b0db20c9c46148cd89ba084c10782111ff63ffc1438fee9187149c29a8d110b5217a236cc169130205a495142e782d2245436c816909ba0dac1428213041e0844493891111861c944668909110e3f9c7fb8fff01a607e4449828f066e1fac3f181c92652054c173866f06122432466ca55015e1c94063891911ce07bc5d248c183fa07dc46048cb88063b1a461c92706aa24423f0c8a312851b66493821304220d240c281690db224541ac88e68db305a41098211069206143f08915123e239c39281ef0db105a644b8168917f17346bf416982d2084c16a88b527d6053456a88be82d30c8c0b4481d839a0e220b4c81d09ba08444438921124e0aa40fd85f111861d840b486189187139448c48bf8a4e14d410885e927620a0240ec73d23861eb226ec4dd041e08446f0881c916b4ee4109832505aa198c00a48b391c612c44db48a38a72084c2938535041e14bc53b88a306361fda451c213041e29dc29c85270a6a14bc41d87f6903b137440e88a308650b9619392b285c70ce417182e522dd228e1078211225922560578d7a9123225444883531105227e0fe8618803b07e400e489386aa4b6a40ec0ef0c0a2072445caa510df084413d44dd913e24b410884dd11d607bc459893f0e4a0d6413c86d9015e24d449887e1174a24aa36cc21104f609e42e680af1539137636c84cf09ba24c427284d3127e24d439a85e50d761bba36cc8bb1256137444f892d042222b444581f90e62142c416884f04f617342f293d9127d137644f892d116624fc26e835906aa23ac45d892a89bb24dc459893f113e24b4397821109ba23ac45d892b11461ac436b886f0fda1b6443181f91116031c13c46d9913e24b4109820f06160b540a688b527d60c3441d892889bb24dc459893f113e24b439781ef112624d40bd84dd0d5e1b62449c89f125a07bc49b88b3127e1cbc3f0892b02f21ac444986d98db202bc5a448bb8426084440c48b789ce47a2459c65d0cd224ec49984af116922b60638a54914f08446f1489f913e23ac45a93b9096224ea451c5d31261227e0ca889d8422225c9d882789133083c7f348978422498c9348aa504f5224e27889308fc306443f0488f842608448db46df8dbe118c2328f508dbf3d5c23890588dbb1b7c37886dc911b1c1c37f908906991fe600687f891130c8c8b8488583662096052920a903f188431493c487d312ac1f4481588ca3e722c4c5610a8a1622408c54b0a863e823f0c21304221b1c1a847ada7622952222c19b08891e8e77c901f081a40da3a3cb91219e279a31cc72f1ae118de2a685e88acf197427d45378b5a0c9c299c09104ad14b60fd8d7e8a4b48140eb887889e74cec90344b99052488c439448b8066159a21dc057222d0e6e8628f08873341046609032872f424c78c840521150e563d1907b20e60ff4840438b854e0c3c893433d810e36ca18fc817266908860ff80c71b5d083612c82b30679037615e82d4804f1cf48ca40238626436a00bc5f3044100361ca839707320e6c00680170876497c24b940b0dfe1c1c0e684c50046224c24480270cd20b4c279848b01b3416c3e48fb4804f0e6c006839500463314449402381b2005a00ec5ef133d005e06e889d111d0036006888f002e129425388e0802f0034013888e801b0e5c1cd8497039a10ec92f86ff28160034106870f0732077438381d5099a005c2458397073210a40638433249e0c7c0638397073210a400e83950a5a008c31685ab04820cac150888905db402480683ff2025008e18f84cf0b9a09dc2f292c723b607f4398850b105620b4406884f004622144a0420da4be1c1c1cc839b072e125c0ea84cd09fe19a427e41c58c721eb206ec5370a4a14cc29688970fc1003600684a5094e238400680278cc6225a011c6d50d621abc4b0400d911e502c0068017804e0074011801701ba232a08dc5ef1bb50376258899281b3502c44c400d85da223c4468195072e497c38783990736125c0ee842903aa1c1c266863706d2054ca0584cf07160e5427e845f0e8e07ac25889af13320f849c3800d104a2084408882b24ae142c49e8731038900360bd820d226212e437b811b266a205440f80d901ba00323a3c20d07160e541cc88e111b2233439481f102f60f846cc9387105620843a684b901b2037408d874726692236a05888d113312b425588e0911b0e5c92f870f07320e6c24b81dd0852075438384cd0c6e0da40a9866f2816133c44688ad11a6238446c88cd0e5213e41f088e50d5e07043e7883f0be622dc0e2830f27a5223615984b1072e497c38783990736125c0ee842903aa) (ReplayFast.packedGroup 6 0x82c66f855507ae0f2429e8ca319f618bc6718391040e15142c3805b1085082e313815707ce0ff4304820b07ae360c6ad420b8c4e055c00b820b07f6087429a850704a2154c29e917b0c9a193c5ed420b8c4e005c29a83af07ba155429e82770c5e0ebc0ab85e51c4e23ec1f3839111fa333c6b3820b0b6e15143c845358a5214c429a88a70cf123ee283850511f523f628385051b5236c447dc4b5091a139464a4583a1c2160a404c4e517b919e638184610cf219ec72083fd1c4119ee20484031c2119e629085350a620f5410f44bd897a343c2028e40897b103c2018cfe88c314a428285091b26450c1fa84bd003237b48aa84bd099e074c0ed8487036e19e46a18e4d1a1e38d4246819d08c119e626781db03a606dc2078cfb1a06123428c44bd897a38842078cf6897b10242058d0e883b19ec33c870f114e494a208c17b07c21044404880d1042107437b84bc91f3139435948f59a42292c1aa8a4c911b224445e481d862e223450083050dfa2072479c04124f523c6272914e91df1984328853c91db23b454084b117a523b625584ad150d23ae5a288e9972612b453948e78b8231ba3adc75b159a1294565475b894e38ca30dcd230595040e3f488530e4217c468f92ad0206186a347c40f204d174627291e8820307ec08042f189ce0bc2081c5d1055217c40fd858d01a61cb41b587eb0fc620cc3b4913d0a16040c080916505261b3401680970ac220e4347875a828f113c0a3848880db48348648c8880d301b403448e58b42165429e48e383221b1c96a48e189ca457a46fc21d231215bc00448dd81da00a246dc26d11b3199c29e48d58192030440745f383f64682000c001000e04fa297c52f0ade15b40388028852b17cc14a47a78e42174c957474b840e1d2a2c6c4e527f908963d382248b171634286858a8d2b00bc6c746118c221a542c648d38ae24db2006c00d23912336006925a9187003489f48c1801a357245fc00d280522f600692a08f7b00343de47b3801a1eca082c00d0209168e00685a28c9f00343274789801a1e2235fc00d0d7d0fc600683f08d030034340421f801a087a45dc00d17e922e60069342830700340c148b7801a4b0a0a1c00d02851ade00686b68b2700342c948b5801a4f02459c00d278522b6006921e9153003490e48a7801a485a452c00d2779228e006898a8ee300343b848a1801a4c5a44ec00d1b15038600680e0913300346c44897801a4bda449c00d224922460068f209117003493e4887801a4852441c00d236921fe006912090c700347924861801a363242bc00d22ad214600690fa8d73003435c483b801a4342407c00d21a50216006808480530034014453d801a14f23fbc64709821172293c5390a4e14d429787f68fc3084c107831b10751eb62d3867d1a111e960ec886086bb1c841ae477f8e4a224a394c4d9101d1bae39293d88c3b02cc30e46dd8a0e4f9a36cc0a3272d0cde29c8336858f14e416346778636501a30ac1f916a10ab60ae82ac8a5b1cc48c944f1801a0a1426e91ba885f0da4786441b83f643721aec2a924dd0ce61ba8856834f07ac0d343378d064df2197c4e514ad0b1e34182c685cf03b49d742e3861a393a144d1d92175005e00b88ad0511005e00b88a70512005c88482e285cb1cb429642e389ba0a1417182e5066212c49c142e58cba005a171c2e705c60cbc48a82e51a210cbe107832f1a220944185832700e6230439387eb0ed20cdc26e84b1105221fa19bc4dd10522282197c72f09ba084444381fd14aa09ec05788be85cf005c33482e685c7005c32e82e285cf236c4d142e3802e19a44a480170cd215f445184dd050a08444609119191a0b8c2f887a50c290b8e45c82e7129d0a3e21782d4851b07341844289913a1b6410884dd051225f443185f104f6173448a86dd1bb60b942be8d1085130a24146835308350a361098211002e46dc144873110c61b6414684f109ba0dac10788f111fe0cbc19a85f1054e09ec7f185cd10a20b7c6fb428d851a0a241098211002e46dc44e8947051e224448a820f1ae50a3e07987ac851b0a3445188ec851b084c1088017236e0a241a987e08513084400b88a3051223b444e8de3128e13744a682a7116e252a144c2130422005c8db828911e20a3444e8956851b084c1088017236e137436c8963054e22dc4ad428989e21374107828d051e0a247f3428f8426083c1468fef09e20cdc108828f04f6218c00b85e50f5a295444b80af11e61b744be81a92272457a147c213041e0a347f784f106720cdc44c8731041e361c0598863002e13741b58211054e1eb452a827b0db202bc49088ff13220d7427381a91fe61dfc33b86ea851b13c443188cd09ba0a34147801706d6084419b82e31bc61ca2431c1fd03f607c4479889711051ca639887290e5a25f445a89b28dbb23cc273896c8db3229c00b44f1802e13c493187ac89e31b7448a8017042209ec2f286dd09e21b641a988e68dbb13c43d6801709ba083c1088a5504f617342f286dd11e625f44b681f10be2139c6ed857d021a094236ec5cd09ba083c0fe86d906a623fc2f882a71bee043499146d9802e13741088ff7054e23fc4c884e70dda3ff2278c2130422005c8db88f10426084400b91b712ae106e0f882130422005c8db84dd04f617342f2895b12c6139c20d442f8cd2))) (q (ReplayFast.packedGroup 6 0x34fc70a811702ae0f9c2a2828704324cf43ca84a9059e205c99a8dd6817714746f580bb19ee10dc708805b0446141c282850901ee01b42428d2d02e2076c0ab8697159a2b8c1f0935283b70f6c00440f780b6088c28286630acd02ee00483db02ae016c1118d3f0a3a385405d84851a5a045c22f8d5b0a8a2fa46fe40bb8a3a141c07b8d2d017601b428e805b044634fc70a800907a638342468dfd0d4a37ac0e9c70303a61a941c4870b0a0e076c0f084ad15660b4432e834d15c20d5455141e18e06074c1c481e10a0e1c446248ad105a20c341828c0881ef147402d82231a7e385400485070bae03dc1e98e0d091a1d043528deb02e22b4207bc50700da14740ab83e70d1a0a1c6ad4009801203dc02d82230832328c28e8cc3013619e418f8ca68833002402d8223086e332c20c93611985106600480f700b6088c04d9381194e0ffc18fce0919b5002602d82231a7e002407b803108320c7c22f84810f92115a18fc05b0446141c282831e88af385422b87191a59106602d82230a0e141420c44578a36159423340f780b6088c283850501ee344c20cc485063f159c03640f780b6088c69f8cab001205cc20c831f02ae175c6ad802f0262359c07b81171c6211843b6851108ae12da20cccab005e00240b9805b0446141c47d8d6708ca31d43b787510a36115c2408ad087f734fc714431f80b6088c6ad85431c6234fc6b341e58f2e1d1437d400987f6079418f874119561a34352815700120f9c2c49345050e212c01f8ca70f3e330c655805b04464d847038ca323a2336a18fc45f00b6088c2408cc30f9232aa0f2c3fb0b6e1d0422f83fb063e0b4c2db805b0446141c0f28adf02de1c520f2c5b700b6088c2c184d503ca344c6ad8d3f059e05bc20c41e591fe07922c1c05b0902088a18fc05b044612041fd85b7063e12a4169805b044613540f28d131ab634fc16784198832359c22b80f723561db42a187430b06055a0f2c50703ca1e8238acd13090223f218fc05b044612c4240805b04460b4c26a87151a7e0b3c6b380f71aa20c7c3b6471580b6088c38587030a0e074c0ed8d3f0cd20b3c570834d15461c541aa838715651c566fe8e031a52152c71841e5a2f6141c864871503ca0c8c12385ab0f921d246e048ff82de23f63e48d2c8f23148c2d745b78f220b4c2db47918f220c9c0b7866314d51e4602d82230f2234fc35282d31ace11943fa479185a616dc0b785d707aa1e822dbc6a50fe90fee3c88cbd1aaa0fec01885b70eaa43fc47d8df1022e119409f48fb80b634fc11145b7806216dc7118cdc8f231e4469248d7806236023d0c157001218be31793208f23016c1118d3d1be2355438185070e221e4403686a907aa37646f5479180b612141114749854231da3a0c50700d9118628d874f0eaa1d0c87f846118ea0f3c69847198eaa43fc63a467ba3620c2225ac115096919e620693808c5f44542dbc03100aa01fa2c1c461079e357a28ec05b194a088a28cc9cd094a274a22bcd67091a115a26ac4d5007a00cc65344d59a5a00bc66140f79ace03dc68944d182e246aa25ec48d08c24d2c99a44b5807a1d22230c48d22390fee0b7817119790f9605d8d02850f00ec9a24209894a323a02dc05b099e074c0ed86691b6a082202dc28700b50e4651384d5144109765c484d51705016e02d850504b90e368a58ac1095a3192143c05b0a0e19749a9425d84ba13842688c7884bb31b426a8c6684171474561420980b61414103c07b16621354595407b89ae13a463c405b8a12016c1fd8207041608247088433079e0f6c0798e251996015c019846d04ba34d40b7807b0eb21fec9168d6284bb346c10583fb00b6142410383cf1c4a0f6c21981e51c6e12349c485188417081c1ed83fd040e016c2848209198610cc1e780f31c1a015c88b8d5a84130f54103c3fb00b61424105840507fa11841048cdf08660e340798cc302ae370413b8da5040e356a104c46107f6082c202805b0412055c284843307920f5c0798cc719f6371413b8da9040e357a104c46107f6082c202871503ca141c282820907ae328c65b80091c4e087466782a1096a123413b8bd7050e32ca104c46107f6082c202815700b6002412e8e27005e082402b83910a1210cc079807d0e9e1d0c87083b711ae0f943a08d65022e09dc6e682871b6111861fd820b07fa100c02d84bd1c420e341e484611c6914d63ab869488c3336c283850510ba389c3fa8e4d1b8605bc2468ada87f714142848d3708c20fca105c05b0a12082c33d8e111c82102c67f8433071a03cc6658dc907f609dc6d643fb82ae081c6b1420b82ae016c284843307920f5c7128ccb01e6443c6b1405b8416016c28485050a6a0fcc30483fb1c220f5c665815707ce142428283f30c5e358a1fdc05b0a6a082c0ab85430a1214141f983e70c12358c01f93668417016c28485050a6a0fcc1ea867b0c4e3902103c031106a443c3ca858307f5016e02d83fd08061c543818e2107aa18b202dc3fd080a182438c87150e161c0c388862700b6082c1e882068417082c0ab83e70b6e32dc6a6862f8a8a33622dbc1570e2a1c442db83fb043a15ec1e482771986356c6d28545050e1e822dbc7190e2a1c2c3818711075e081a105c7190e2a1c2c381871119be0f24103c8df0af5016e313815707ce005c20285350c12) (q (ReplayFast.packedGroup 6 0x2e36095888696e7122409580b896bb195c45344e3a0fe3f049ad907487630ec427084e3166122de45b938896a3046471c800a90eb1c8c43a444d899e113402d4b498cfe4eb20a1c14303cd17562ea81e6968b1cd43774b418c7e04ba59dc8b50dc2079a061c59d0a7902f605e80c300512c3e7ca8d79202925f60c3897c95c74e048044adf8d76079a56dc7090ddd295e0a2814b00510f161e28a5692fb07643d2818512f91a06383868095a3004c2b34acb8bea17dc4774a9d8cca2a72551c21d047a237e05988de953b194c44148e791ce29da525c8bb098d1a7634e8a4a94db154c3364a5786e220ec01481e102520c220b3c16703c129561958da28fa3037c3e84a4b8b0623ba510cb71061a2d72508cb99094e29d2503c20702a127fe4ff8af309be2bd24ffc4e3269127c6284866c8a3b14749e8853c9313057c4c449458d0a25123a4c2bf0e9126e600b88c2936f2eb463549b590760caa4d9c51f0a5619b24d8c80f107626aa4d7c9af1b4122fe39c88bf0c5a17d447749af880e42f24d6c4e70d6526ae2b5868a934f23d452e49a38b56095a143c561050d26869878d08933f00f4794499da54e3a524cdcd9d0eb62fe4556475b8eb636124ccc17102e639a24cbc1dd21c60a824c9c3cf18dd26462e5853c9317252c12649898896125a229cc9108a6042a4c2ca65094e2dca4c1c4b72269127624e806c86a30d44360893a929715bc283422386de079c111894a93031c4c0ef849a8d03172c340497f829200a23e3c7c7266925f62c186c892f71cd4316464f8bea193a0b3c01902cd25de8df824287d307440f1811083b70fa40ed497392ce14440c9497191be141a4b5c25104ae0c644884967821e04240f049659262079a4b1c373053a0a7c03384da8483019c1204909803224224b0d29b0865257e33f831b2411135639984d492b717ec14284dd06e61ce445a81e692b32bcc8468b6492af0c345b04955a3ba29d226dc8df0481104626d841092a704bc014495188a213ea4a7ca1113960c344ff494d8b76252e360853c9213003c48445d58baa1a1429e49479576129c62a415782ae233c2538c48922f245c62f4945878215ea0abc4ad02ad250e5088a33061e27fa4a0ca25138e283c17189fc927f0f742159196927b07dc4e2493b8d8a14f249bc3bb07b924d60b981711ced24ce1dd806c8eb71d6c1888bec92631a1c341853c8a3333a428c492f9176132a301c28509ba180c2ff864e925b1ccc14284dd0d3a1594461427384e614f2495c5d5233124a634e86a303cd249e2df853c82cf007c0b34925877610ca490c0a701e1247e5d5830d150d246648c8386923b365c6ca49198dfa0d3248bcbfb06222aea48ac01703ae073c45981b4914b005c39a88a50c59244e2388e6c88cf0874059846705fa160c29e49119afa0f72487c21d0166078441d8506921b09040c1883b03c1242600d88b8920f075c0e781b8920b06c40d681e0893f127c88f84fa8eab1d5487f80029207091c8d84901a3b210ca164c2c90a790e2645a838891ff1b9c28448fd885210ca42fc03f0a96217a47dd0c30df523ce12291fa85e70bcc6be48d3863235f202ac0550ac227c2451c8df0485224e68485531169222e161802890ff22d4043838890c31afc2624857824a059a40fcc0f269a34ea40ecc45061a301a3fac80f092d1e8635f84ca868f0d1c13a418d831a0624014476f8a9a4d523adc30d0626300a3a8cb0f25611d260ae812e8d871ce42d491ca87db0fb436193e508511d0615e881c84e309c40c6922e8e3701ac03381e088bb4c140ae845c8e33026c7e247158cae2332388c31911451c2e1fb83f50b8a1322381c10f08c11a7e14c938a842f085c0b9816f1e55085e73d81711ccd01a62a48216801300240344649801249ea2ebc00911e516de00488d28b13002440f458380124dea2b3c0091b4d159600493f48a3b00249e5451180124d42284c0092789141e00490b88a0b002490744d580124f5225bc0091879127e0048d0488cf002432444618012224a095c0090255115e004888a886f002492a44198012461a1fdc00910fd0fce004886087cf002434f43898012215a18fc00921f9088e0049122840f002487341e780121c6a0f0c00903cd076e5cb8b9283a700249e68e2a82af127c55940bb817612b42538b8c817729ac24f8a6c80b72d04103400980120f6c02d82231a7e02ea07bc5e50c5902ee0ed80bb03a603dc246839d00b6088c6b381e103661fd42eb815683c302ec02d82230a0a0adc27e41db83a603dc246838902af055c02d82231a7e07846b341d383b6055c1f381d3063d0f9e1e88008863f357c0f0ccb10175074e05d805b0446118c1fd40f781ee078428381d321920c7c05d87c91ac50c7e28381d303b6149c00487030a0a142469b83f30a4214c418f8091043e10ca18fc50722f6074e00487030e22074c1ed86a883a7141c193866303a62e3207bc5070a1203dc56584ad0cc632020f0c50703c20c7c9a943e586b2453a1c4c0bb073a016c11184630bae34fc1f2431f83c2141c3318c6503a702ec1ce805b04461c0c38884630bae34fc69c82d31c061aa40e98df083c3141c28283e103c2324c56d85070a0a12b43318c8483c3141c28284b115b503de28385090eb502ee00483db0a3a02ec6ad805b04460b4c696803b0bae) (ReplayFast.packedGroup 6 0x75444c405f87b6017a032c8bb0999017e02f810d033101860598d1d1ba60a1c6a5405f83320104049806100ca017c0418663017523367cc8f8b117334147c8468386e20494954405f87ae017a2fbc7c91e7d017e0cc810d00bd175e01e91cc872f00a4092c125181d017e0cc804101260e5c1b685f7072e0664020809305620db40cc80410126017c03091c30402175c37f81e11e1e061c5b9806c872f0e5c0cc804101260ac40a688ea8c930dc44338db88bef0ac402081ab035e19221cbc5f719fe066402080930562066402080930d06017c0308065072e325400b82d50c820b2c91889df22f64bac9e888cc8d070664020809300c6018464a83070d0622e267fc5f719fe219c68a8d29a01234963e48f9299ff17dc0cc80410126018c48d917a86bb07e41ae45f786560664020809300ca319a2bdc5f70af50e6e862839b19fe0ff47824c9d993a14c46ac4d21958a31c466dc4a918f51a3e66d8ef50d1e408a66dccdb0812102c77f4cdba082103477d47a399b61e8a68dcf950f924052280c543266e00e42804d19a66629c268ad00908e23cea56fc73715bd344e98d85089a2301146b54d0f83fe471a682c4bd1f39340e2e385c3125114768f9851c99ff43147814b3787a223f24c0c9810ba925961b8896483330a0c0cc8b3703321fc467dc66911d533de879827891731c3c45c4cf5916a4822674d1df1995338e8c0806c8f8b1f1488e4cdb99b6497477f4cdf8c9a230266ec5e71675336e1ff84071de9255e4ab8b7a99b30dbc5b54cd78686158e2b182ca846b09a411a4ccf8cfe225a5bbcb6516da0d545c4490994e224245bb4ccb942a4fb49b84cc7978e12c453e4cc3893612540af84248f2314ac3c84cbd94c60d5453a4cb796e22e541ac8af4917332541cb88b913bd32ce04385f896771ccc59d4ca3842204b49ab826b00512cde32e87f0963b09e458ac5bf0c6d1a8e58a8b3706aa2c7234ec6a30d3932467c18b9e98c722441504c33938e2fee2588a24931f30cc8f680870bd124261898b9e90fb4ae444e48179f2a4e0480a4803a04a4e047d04235846a14f23fbcb2d18fa0d6461f47f1a74216fc13c44db8a62335a260c9c7144a12a450f439780264642157c017117d066614181990cc602ec21883db04f216fc2f180170332224c64a80d70b12188449485e507a222d465283d7085646b4031809300560abc99582650d92229c2ac868d21e6096443e849503aa073426081b512b232cc9a28cb7072e11c42368f84855f005c2df831b112506662188c9501ae178c2f286210c520f6c0cc89f1055e0b5402191ad0292136a157c43104f2325406b86290c42178c15785bf002e24241a285d522f50abe13c8431192a035c31085e30c5217944f88589033216fc1ed83d1002e24c40f382af194a328c5fd44db992245ea157d1ad1005066613c8431192a035c2f185e50b7e188431483db07a2005c2c482cf13e20b4c22f8ccb06560dd492781cb039a14749a98199264a32945ac8274833309e42188c9501ae17942df8629085643cc1eb83db07a2182403184db2656024c1428265002600ac36484b3197a06641578cb720e23dcc7e78f190fee111484742af99860abc6598fa71e5e3eec7e38ee90fee04540cd8fcb028212343b6c98f0ed906663e48cb30fee066466384011de106662a18c63074a10043f88ee51dda205c0cc4cbd9a2a34643fb8cbd1dea3e5c80a84452041332e1e88c66997b1f2465e8f9a9213325413a856712124c52663d08b198b1f247ec4c639f923f547d4854318c60e92661c5450f710abe7e482af1e2932f63e484011dc532de65987c9072d32ce6598cb71f9a10147744cb787fa10047774cb39dd63f242058fd69923005c4a28c91114d1a0e00b88ad0d061a1c466c8a7261d22f615e834a900732540218093115a0b344014899839a06d2381c1090e05040e15581028f4f005c466464f8bee193a03dc4e700f5136626c87a68c37190430d414789ea051a3fcc88f0ff1218e98f88bc8f7b005c3de47b38a421eca2fec01711310fb600b8862858b1b0416242718bfa0fb2073c0e704e10fe625f84750a420fe400f852308b532c604780891957005c01448df843a237a21cc4390105227e2f7889e99530aac97744b9854a12e2653d25918dd111601d84448a0b16e42824897a57a225a2ebc1b1035a175a652c5e3002e229c441857a99470a5c11a871495c72b8c7c942c185820b5264bc4e709ca2bea64ac01122c1324e07881e09913073492742c983120b22642d35704da491a4c8c017132132065b889e7054a2d3a5a0c64116810c1618292bd107531e626684cb08ea140a578c31315e131d65c98b71062629aa639c23521f1319e637917a915b4af44564a9b86260c3c54d4c65883a342262ac05b20b641ac622c3ff20c50b2600b82c9069d30f68bd88eb25d612641e18fde981f04a40f0495992b22e22604ca9f159242345274a21944229aa5fdc27917f60de2603c58f0bbe23ba5fdc34505a92fd62ef889297bb00441bc4bd79d4e10347594b6b96d62f5a4abc95714e92dae8d1835906a62daa5ebcafb239e2bc25dcc189110d2eb61618348858b0b141a54bab80161422164c26d05920d32271c4e31d752ea629885c71356079a5d2c80f093126464418990973307dc5564b97815609d21d8d2cd0761)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc9318c3106461fc406280bf002e357c8bd4dafa6d20f7266fcf8b0f923fa266ecff90f923e3a541c43307ba0eec1de8ad922f60c8c1de4985894a12c454147f9855630e225ac19f07fa12d22b8c7f9247d11768ec8a1521d5109e2958d4f08b90f16019803d1ccd0ef61de8cdf07890ef61de83c5042215c44c285bf0bce196c1ee832b084e303a1dec3c5077a26142b88cdf0bce16fc108842d07ba368419e45718ae226141e28277077a0fa42df821107ba109c9d08cdd11d515c61e285bf27420ef41e2827707ba26141f485bf0422179c2b88d8f982a0caa4c2c3c5130a337e2df93a0930b0f141de8251085a15cc4c2825111a60f724c2c27707d2179c07288ff0bf90ef666f8d8f07ba277c1de843307760c2c5088b8111f226126c7c3c507ba363c4b082110af20a5c38a4d8f87ba337c4b0832d063636ba66fc327078a094410883dd0af2234c14b87151b5d0ef66c783c504220f741de8cdf1b5f24cc2194397843a02cc10882970452099c1cb4d8f878a08442df8d8e9b5b09448bd498f89b637fc2a993df0bf210a234ecdff0d3a371a1e2c98f04f209441e280af05a6002c6ff80170d3a2dcc195868922f5263e2a9898e9b1703040648028878b09e46d680c5017e362c12885e10bce005c05783dd0212043c169800b0ae20cac32a8931078a23026d6cd8b04a2005c1ee83bd0866337c9b44d8b8bce263a649c6e10dce19546c54479843a02cc23c498f87ba234c8ec898f0865234e46985c08e3742148878ec685ef1c6c17b8c9286130d8c1844da989f206f20dac1d7039e06d2283c2510642141a6d3c949191a0a9c4764da59f3e4e048114d939b260f726d1cfc30f9241c26d0c32d1c8a465a6cec8dd085136562f8883e91bb03a446e4d938b06109c0f34d8f877a194a6c6c1250acd362e46f88c08dcb22f424c46478dca191c9c24d899bfe4d546c04d87896e45d258cc8f5095e2c62184c83b061136160cd8f2289df3f043e4906e838b3b4c7508ebb1d0e071476744eb89d613bc2768b8889d72bec2758af28cf724c433d4c1d98da30e41aa8c1c8bab1bfc2ea434b9a4648841a583490c8e44426c1c187098d322e00793dc877b0ef41ee45d58e0e1c3c2ea43bd877a10ca450c5530bc2228460745058a0a18da45ec7070e1e1c4c2ea42098412322a056c0ad068a09d2362c6c5117917162e2913693cf10c457a89e7172a48e45b34d818d7e13326b8d35916fd295621b8a551a7d359e80990091f2619e47794d3f886e34fa5f2c31117c934f606991ee981710c49b14bf198160c3462649e386220c4c5f849e193da278c1aa89e09a574fb427d4ce996d60e5266cc723122d31261b68648988b02b46744b218366482a4ebc9e313ae0d644f64b0b97ae397a19cc339161629341888b20980f139443a4bf79ace2fd65fa840b081a41aa5facf0b08123c224dbc9b71ae2102462249b7a0be41ac1fe90649353113c4d4492ba6e624aa4c8ccd913e1235e0fd81f11375222e5fb906680ab005c02a888b17ea005c603488b80aa005c44582550c5218848bd89450dba229a445c62700ab01542d582548d032b842528aea8ccb26dc25684ab158d192e620826f89622ab2058d10311160d2a02ac05504de0f74215893f237e34ac2e0832d0af2130c3d6864b0bf638b444e801111d6489400b928d0cd602c411a899080ab09bc9878d0900aa45ec48d8ad510cd194e32986650a79015613783dd261e34248bd83c311d6182469e8ad5002e3f443358055029e05246fd802880ab0f741e0845f002e182432b853d0f66235c3e48d37042e3edc7c68e7b0d02015246bcea71fe23eb462488d69aff0b2c9ab8e549ae7032406088ac9ae3416c20190569acf417c82d840f1e05359665e8a649ac71a044de4c558bf621f252ac26d0a79264e9d9828284df169c137468194ca0a9452f4479828a0fca1f8cb79054a2d4a137c26f15aa219c4c9917a84df23ac00b859d079e45ec3118f1b07aa10ac52a814f029a0fc46b185910862005c2ce8bef0a7a2094905826f0d02172c23c88a918a9358e22190be94ab2b542c880170b3a0f3c8bd8bef0a7a2624637827b04da29526afc80f187935762fd88629ab70bf416a46818d021252612d0e904312aae82793811f55269e47a84b1163123d647a89a715760d4c5554b19963230926acc3fd206d35561e784289aa3084469888ee9a9b0f3c47e4d49878601c26a3c4b70a7934ae695893e9a8726f44f5831313c534fe921853c9a7b3f9474490112012158447585430066161c22f8de4933326648b5462f9fca3a247c9916b0c5e404269dc1cb070134e68a28ae09a6f00cc01e8e6a9a6b153c2d74d318b86171c18f4d2d824a0b2a695c3dd21ee0cb268ac2072509325633486e10dce17540364c498d4e3a9a614c1f50e4d25fe0a7897e8ebf0eac01441638ebe08ec2e0823d02c64f42612cc9518320d5c62f4c15a54a30a2519cc2518860d4c59846a394661a8c6278357182930a62a988910cda17846074a338d460d641a98c28945f28bc4e584a914652cee2c1863695672acc59d84a10952233a59dcab909463132559cc53156612bc6244b018be217bc580457199be15c459d4cdd8bc23372682d145191533fe79684711f75325658c8b20981f1b9c370896496e74e8439f858291332acc2528ab88333) (ReplayFast.packedGroup 6 0x494411d881916b6061449c827711060d340de81990e0e10ac24f866309020d146d083dc847708e492885df0aa6005c31486210856282c11d82f3037a242c0579281001627c421c80ba85e7154c11c9251002e177c2158a0b047613ec3d8828711de188431482f311be191c1e080ba850f26cc9b28d808477188431482cf0bbe154c3318657114e08ec48591a7065624c4982897d145108ee2a984f50d9225941954239859e0a1c1b78553002e18842c48525114e08e44d9831b04760bce4a280ba84770cb411d924d07b908e614382cf27da13fc2718663002e0dbc2c488a7059e1884292842b06c64fb42ef8553040a0cac49882f304720c2421383ab091108e61b7801705ee24fc11c81890ebd138e3318017050e0dbc2c488a7249e073450142878c4218a451585531176140c2718b6b13ce13ac7b38fc120fe38147f982870d1a27c2271c8bb0a0618843148a2b0aa6005c10e80b30c3a27c4453868d0af22dac4f384eb09c522ee51582cf0cc60cac45d8a7722f522ee2ef8657002e18842a9862912ca1b2445386630856282c6d0823918de28a41ee83ab117528ae1b6924f15b2073400b8589145528a650b893f149211ec2634a0ba26e33da053d327014e144413c486d941628d451d8a2910da287a515c8a71407469c8bd416782ce4b9497689cc82cf28e49768a02814f09d45cb80a702cd0e4668783909013134c4044a17843a02cc2ef86290c42142445386c911bd283651e8a1714862834512886d14552d1e95584e7168d343e27284d3147d248614b892099af17841c44a4989024d7203fc00700fd2076524881c8f130ac43c44c93841e324a667c0ab19ad32ce2188cb298c70c6c6674ba9802e318a1e0c6850781191e2dd8646815b172405649a989ea26a256fc36d15bd25ce0638d0e8f67005c3d949278422249a468c72311a12436107890c8a47043c4b944538a46114a006c2110019113622683b0921f170c5d448db841e243a233c21308cd1c5600b871489a311c4268488f911e236a6cec54d186b166429e4071879e01c24a6c94d258d29261898a48923f247c5df4b858706478c1c041a196fa06840cf8edc81e30f0c0784b7d9e9e41440ce8f00803b30d45b68b7d170a00744f248d783ee235a6bfd15108653536113891a912313c4448829e994f32c412648ad8e1a095a119d2b904661c3c4564c9b87864baa1f9c21d01660fca572c4d315c9315e8d493f0917b1bfc45e4a959afe01b23b2cd4d166e095a372c94d069d06965d2880f0dc905ee6d58339194e03fc0f687650f0206940bd8a9518ae0d6464d4cdd8596039c1214ca79b5602d419c4b19944a0aac63d48e7845e093a179cca718de0bcc4734981864645ea1e0c3c1092916e65138c43055631f225ac049096a16e40eb81cf037233f247ec32104a20a649a348b987ae0f54128475582de1d5244ec3c918dd18061558b1a8b73005c1e48d9d086516c6114889c896b0f2447e43bd87aa0272091c1230fe90276300809d0b724e8204ec3bd0ca60272166c29d054209dc0da42b58b7e1c3415a82ca813b0b341de805f048a2c6430084db1bfe2c7400b83232742371c9ef82cf0b6216fc3d9845f117211dc51b8d1b19ba02743e48f291f223e6c25a8f9e9173117c6e18d1b19ba337c04e87c911723e621bcd0250f923e82166c3bd00be2c6458e82cd1302027c05288fc859b0b341de805f0112091458c860109b62c7400b843304f23114214837903ae03a49f6834d12fe1c1c6714dc388664a6c51b4dc1917636026afc08f1962099c6af46e58dfe1b9264ad32f26f22e925c6c9850a320aa485b40f1877603c204ecf97203e3cfc04e90009303023c7098cb08e1b09ac1618cb08c0318041de8653864e017a300c3bd163a1c3421986050e020c2c02f8449247a005c21986010bd617842e68653191a370c4a4470d877a2c7458c843300be005c2f085e7171a02bc64a816d0e0a1c3408c87c91302432264ac0170bc2179c64a4b8d848a09e41bc86bd04d64bc46584789802e33f43c44b1d8122017a58cc3d107790d161a282512525260e7948d791e7d254658c86a28d3b11dc9b245058a1a39243a743e7894227321dec3bd13061a744c18b1d07ce37fc06380af077a25448ba8505001637340918149233a02ea4a8c983077a16b439f8247163a0f9c18c80c7002e02bc0878109079e25446e0806d001605246e64951818a02fc40792eb092e01c43898b8c87cf0ef44c1869d077a1a941de8983163a0f9c0648b0906321cfc0f1c54d0bf24d5400b83cf086610a40e781dd03c623746e094011312254424b43e793060ef41f3869d86da37121f3cb1d13060ef42a686370bf233f42dd869d1b9a0f9a34ecb1d13060ef45848637002e091c3d985bb0a9a17e49aa82770d3a117c1e78433146e10a468d81d7069e269a34eccfd1b9a005c34e4dcd815e0464005816d056e4a124c2cdcd130a2a1a6e6c4b12769371619185049b83136c4d58b3a963b0ef458e89839b9a1cdc1b683bd1b821b844c14dc383fa37da1bcd29b04f20de46e28dc29baf05340364dcd9b82005c2f083bd0a9a373418d92b5181d37366e083bd1b931a941954dc5a1ca4dc26e1c0a70851370600b83bd0b3236d632a88c08eab1d5403f4db18dee18626afc4f105352a0e5d084e915f10ef61de8a8322ba)) (q (ReplayFast.packedGroup 6 0xb1429e428d83fa0a32179c9e513d2174c4f6426d84da09ea166c01d04f50b2676588cb1d850ad620483ff1ef90a764088f970a8a409214cc01f08962e9214ac22725350a360fd893c85171c2c2634241a3b6090414e42878aa627c2138c87b1499078e5488aae81b3023c9754065a5562d1c63f401d802e0194143828b002e01942a985e10dc21b9c0f1801d118622d42b2401d80ca078c2f2801704e2305403281e304e20a1c9eb886727ae0dcc37385e10bca1bb42a985cd192619543de857125362ea41f693c903ae073c13b81bb003a0e6c1d68ad101b10a1e03285e5013a078c00b82870dc2178449685e5013a1b9c2a98295181e24c445082cf03b6363c14c828d070d0a5637085e1125a1b9c1958c930f7a4c92138c66900c9078e03285e10aa6005c13881e3118622d42ca920883c709c4032801703c60a2e2f08c930caa367412741e380ca09c49eb86e70dc217842f28553002e277c6248d87051621740f1805f10ce2a8c317428b8dc21b9c2f28c491b0e017c2a993d70bc21bb414589311b250a2e4338f93201e402423687c884e3019432e80650bca027400b8271050f17842a98669192619541d68d9d011e0942138c0650bca02742f08553002e09c40f1c9310aa619a4649916d03c509c62f2809d0aa60cac167866912f2078e9408bdd075905ee00f82c904e9053e115824e814f1944472406580ca053c2a984db1bfe249c0ed80a704f2011c00b8e0f24160514014817b0865076e9408278814f053c0328dc70aa617a42dd84db1bfe249c9aa85f9014e09e4057800b063e076c12793bf011e022416a81e31202090a11ccaad158a0aac4e341e988c63cc207ec1f301f9078e00b82bf0866237459b41db80ca154c0a78dc709b637fc49380a703c609e40578ad903b5078e26d8dff124e24020edc05f13be26645338a7514be29944de835d14e1053e05381e903b6195c03285531bfe249c0a78278828f0f540a3414f8aa6195c6ff892726aa17e43dd8663002e10cc11c91d902f6090c9dd81e3029e052446e876483c74d542fc8dff05aa12242338d4f0e7e34ec3d041db8cc6195c524848503d2154c03285e90b7e09e4057800b0a52029c16a8477002e10cc0ed91d902f61cfc5b982710182032401482bf0486078c127427189fe33f4138861b079e0bf48bb41e98aa6019432b8dff124e198c21991d904f207a42a985f926aa08e4219805f161236ba11cc487096907a62a980651bfe249c22f80a7002e1214524847703b6277c68d81e9129a017c4cc8d6483d313fc5b581911b11076e8b8838109fe072c6c4417b81da0efc4c740a780ca027405392810fe1029e032809d05a6154c32b8dff124e12042fc82790a1e12d2032c0a700ca16ac2d386250c3e4fa436e81da80cb05ec05380650bbe154c00b824f043a02cc44985890cd9074e38f86d482f7029c03285df0aa6005c449863303d2036621e82d4814f005c1438065014e03640a3c3d704ad0366053847b002e195c45383c100ca177c449917a814f08e42d5801700ca074c0448ad50bbe195c453824f045608bc10e80b301b211fc168814d029225fc1e0820506c6029a06cc2390b56019400b81d30112093c32b88a70c52237c355822f0456177c449808f00e6117c56a85cd05aa0ad413c8147271a33f406c861b133613fc02d8c0709de0d141bb817b2046026c7cf4147818200a41618147142d036667e861b09fe016c06c42878b222d7211cc01700ca07a602f81d380aa087405981c10b12229a0e0c5910af20f720b3c18312a501961698239064e019411c80170aa619b431e863b0b56177c3148621085616243d2861d14160a1c10e84fb11722d443324065847216ac00b85530cae220c453832306320c9c167845f0616177c2e686290856282c18d82511172251403983d10112023c652866f0e0e1c4c0328489125e02e40b3940103020b3462581e9069a02bc0e98391051607043988295054a34f214ac80917910a2e272935283a70a2c37884270382074c359428b90ea0704359873103a710e4152841b01aa2f3a0e0c1c11835059e10281d300b6075c277834d134d01962e68017099e11dc03284ff03060b341a68167015e261428c80d303f6106c37882f682cf13fc26785cd18ae07a40b3828b052a26141798439941a12944364427985e1ac435784a518550a5698686b105290a2e26785cd10ea0a541b287310a1620ac41c898505161aca14ad30d03832f046238c590db6310a0b3c4ff18ae07a413c8259099e117c2e68cdf03821bc4285882f10561f3489e8427052a0f840b38a04852b30bc61386b1094a0a545d94427a61a1ac41a241c190ea07041a283e1854a26121a2cc5f09622aea18dc5df0856282c31480170aa6195c44188a704720c9c16785ab048a15dc2bc92dd063625f449f8a290902206413b8c4a8637005c32b88a70aee08e412285ab0af24b7431488df0d5608c411585df0856282c1918327061617349c6893f08f612041d58a4b00b6261428c82f790ea251c179c2a50d6508e616982388383281450c8a2d147e28ec51392ed0e620f840e087ce8473154c00b82390d4a1644312861f114e142431f863d0cae0dcc0ec81d105e6315c54c80af17550bce0ec836d0a06132402d89911c0908e602f823884771a740974239859e177c2a980170472) (q (ReplayFast.packedGroup 6 0x2cc10e87ba874f4ddc13a43a1833e11cc01e81410cea0e9a12ec4d304b90d761ea83cf163a03cc21d8b1d079e10b407983a108be0f3c58e80f30f9239ec7d7835d1f710e866fc845f0f9239ec7d78fb10066015c1da807d0a1a1d3c3ac87430ff60ee41d0848d07fa3ecc23b8fb488773eb4753843b20a9120e2418e7b1f6e3eb46698f8c89072c8c3e48ea709063fc20c7c191031e0b2a288c1251a5a0b2c17d851085ff07841a782ff03cd17d693588688a27144c30d83530be9186e54f85d58baa12c48be45138a2628cc30d865d165d186e2588a4e8beb1754137917c8bab144c32e8a328a27144c5898b1a8a270d6428945cb8baa125203ac00700ea40e22e4c40d1be5013e0798887009e42ba2e1cd8109fd14162dd831e800711bc0cf800288d311a499f84a91c4512762b0825f0f2e1d143ca90e10a9635bc6c8848288ab092402f43fb891a015c857850500f90e162a288fa83cb15140f28d6086bf15140f4c05709d5066658e801c82971ebc3ef835e81e310841ee4091893a13e404883fa81b7005c46a81988123127427b84f9029606e40dd865d070a06d433382d50caa488407888a501b6133c12b8073012201b44a48c8d03d244144a182ab0be6033406985fd11d9036e0dc81bb114a03c424e84f709f2052c16a86e30dd219540da8667099e19741c2801701b6095c22a82bf0a5f37ec6584455812201cc08c8dab103e474c41890d508661dc40f384552536252441488ec81b706ec0da81b9114a127427b84f902960b5491086e30dd2195433380170f9211f433c82570122036c219877103ce1eec22ac3d111be0bf422e897681e306d407880c9011e186a078c1bb0cba127427c81b509ee052c16a922100da19943718667002e11543878713117a03c42e482810182450c1dd87f481e342fc06380c111aa125c48285cb04d203c222ac49d09ee13e40a582d50376197400b82832442030422a449d837206ec32e814b037a032400b80c124c2115c38882d5120e199c32a85fd121619a413d8257049e018c6be8ca30939115e33483fb8cba23aa0a5c1bb036a005c0a5814507f6159c1a282d10d1a031c0608479035e06ac01484570012015429743fb837619ba1f9c017116d06d61f9801d018e06d470393db07ae365a0dac3f3003a031c0da8da926624e221f9c2830aae19a42fa4305852e09ea0dcc68d0cd206e418285ad0376170c93082d31216031c1fd8d7f00d90c161f981b9060a03040a28ca687e70b54182854f0372166432081bb0b86498413d919905a229fc167859904f616b41268d7307b20f4c642848919c50c162a78017037216640dd85c324c20304064827b060a190429e826d04d20b2c00d871104850b2e014822d05950c160dc81bb048e16642e192610182032418286b90486006c1f982d48d7306e40dd827b0a9e005c2cc82690da9170e0dc81b122c64d840d981ad0dd213dc27c84cf0182032406380af0a9e005c2cc86b90b5a06ec1fd827b00161b6c29885c304d2079c4d886dd061644647ed46dd84d20b5491086dd057e0bf465346dd8b5a0e4448783d3092d1b6e0dc85990a9e1b6a346c2830377005c00e8b1d116d06e60dd80c7003a06ec0dc83fb018e03240d985670cba05142a785af0ada46c4168852f8866005c46e842905cf311413d41b98cba0fec1ea81bb018e032436e854f0182005c57e92b50b5e46c4346856b0ada242c97583db086614bc17381b90052073c214912f0d7626a403646dd815e0d140d9800a896b007414141bb85060fec0dd8afd003a36fc58e84b483770a0c00e82830bc20fec0ff8733002e1bb437088510376076425b46c98dd21b8c32e84b70b5d1a3637486e30a12351a2fac0c907590fee00b87350bca22a437792890d1a1cd400b88a90b3a16442d586db0a6217d41ed86c905aa01543c783fb05fa201c13489628d93169c2d592510656005c45487350b4e16ac2c8859d0db617d492886c903ce179437784f90d1201b236dc0170dab195429e46c986e20caa346c7350bca005c45486ef0cdf06cc14146479f620ffc7dc452f83ae060429746438a92309215acf87056a3dc42018f6e885f17bc217462f849e017a312c11d12cd00de01b8cad0435188639e91ca8c3f17bc2f88bcc8c3b34342588d5685ff0bfc6c6461b829601320f4c61b08e207a230dcfcb08ca3cba2dac763101a479a2c4c01d0c5903862c485b50292186c00b80e10406017c1c381110dfe221c05f8c9a8c370c948bd45b5864a23aa2c4c589008e0a0a2c4c431009602722bcc36d06e2219a131c5b504c515de82d93811f6900e601c8ce1249115d60fe8b988acf1c0456d45258862149415789ea8a4b10c470d424b8496017a287c24500bd13ae018930a89c710c400e44c98bca0272217c0d5085d12d60ff8d97037512960f382f91145127e9cf8c40892345fc9f684fe88cf4e048134455974a01b221ece951f3e443c81644398aaa0272213d0ab006a3e221e1c80f0786038a1f6c4910aea190c34543bfa50e34aa1cdca77260a0f1a097c455025d0d1e81190930c1e4252055c0ab0f4a171c1a343919316095a1bbc20f00de00a21b1c0170dc90d0e09283430acd0d762a38e58858b43c416243458e0a4a0a18dc9af1b3d0bde17b8f191e4e102479142f785ee425c20590ac85ef103c2069092858b) (ReplayFast.packedGroup 6 0xb6468e85791b720b3c6db81151b76000c257805917d2067c0b440039b76002c6a582d91a3a15e46dc82cf1b6e00ec06b8dd3106a1e743b38545022a40e400185d902d3373c9b08cea81af0b6468e800b06de07440ec836d1b762a641ec8cb502de23d433480d725024d841a240d785b207640e8800b153234742bc8db9059e36dc08a8d4b016633ac06b85d9012a22ac0b4406185b234742bc8db9001607440ec80610d4a36ec54c83d9196a0dbc1b6816f190d018603082d98af20b623ecc3d5001515e63ec8dd300160dbc1b685790fc20f6465a817314ca197465e8dba8fc31f646e9830b001602cc10e87e08af31f642bc8dd28fc30f6412645798616002c059821d07b209342bc47df8e4a12d23ecc57d06164ce4059857d0616087412785788f43007413e47178e2e1c141b8400b80161e8425a400b815e002a2ecc5d91a391e8658e83e882db21343d0400b82da002a09cc11502711d5601787548f871b8c37488de8f63382c9fc47a5886229c21d0c4090741149629289e88843108489b476d822a11c42eb47598fb248aa0cec759033e067478847599b0a41fa36ac1ef0f85024e58e80928bb3066c6dd448789c602721fcc4e716690a4e2f8829287d73a24804900b202233bc02b855f1c9505061e48f40827f01e442e813f07920f5c766816f1fa61524693902e827f0f247bc407980f23bc208cc3f908ea0eb40088013193904363ac869480ff121c1ff840700563c643b680798a9201e442e8ee080f30f5c1e48e6503d23c72015c48707fe1db409f87b100f2011c020802b021a3dcc764854904321e743b3811900fe1e6442687570f2a1ff40b78139032a0fac00286948233001c08a9049059e1762086c7b1090e0ffc3b68079008e3dcc02080690f3a1d5c0798ec9010205bc764407f88be05bc4c34079890e0ffc3b687b1027e01e42e6854904f6043400b8119014633445908195035a06c47b98419007600a410c81130f2a1e743a18767027205041e8908702e2128c88e905d0a1e3fd203cc48707fe1ec408c813f00fe01e47b984850f4901e603f876d0a92121c1ff87b11d9200c410c8799109a1e743ab8795027e1f7c2a48ec9006208643cc884d0f3a1d9c3ca87fd02de261c08b908f08ee1b5407980788fbf1ff424383ff0f623b2409f876d0a92117c0b786d501e6020236ac0cb012a0faa03fc76d0a92121c1ff87b11d9200c410c813f03663dcc76480310f3a06543ab816f00fe40e22eccde720b90fae2d9850309fa1b2c25985d907d6182436a47b1a6c204fa3d7c625250904fe243840307fe424c42e848707fe100c84984071e460124657848708063e141ff909308be11ec1eb83c921523b5409f909c8edb121c2018fdd090e0ffc3b68fce8f4b18940a8476d8eda121a24acbef092a44143fa849713121bfc38380a1014607343af89708edb101c9b08ef0827f045c017816f091a1db409f4487a4ca121c845840921461e947bf809b1fb101e600080788f4b38f402381b30c4a054422f8cc48c4b047c3128cfc890f1e947bf8487167d1e967ec87a507ae3b423d2c54907921e920f4c16f03d113ae0b784ea8f4b05bc0f4909a88a714c4229471f8fc21c7a3d0c54722190a6600982988e0705b4381446182da11821f7c30b012103a607483ee8f1f06245d6406780ce2482094c129199d10e62f18438877b10c41de45078a0e095a3b8c01919b9005600a8c948613005c1844765802e34fa29cc01714a902c600b80b088a714e4229475f802e224211ac21104691b9638386e48e9f3b9c9c08f028e4b10c439247338862031c392c283077a09e238fc67f0e2109fe958827f12b91bc618c80dc8ddf1074372c5a9064e342236ed29b04e91af62d28c3483db07ac0f681ef1389179e62e84e9163d147621c85e8834306845be8f0903363d621decb1d077a14742df82110bce1b84373827707d212dc46088c30f2223fc126842d0ae5179e58a851c877b0ef428ec5bf274219a428e825711d616fc32e93a08a3b09dc71f83e90aa616fc108809d27421b843738669075a0f24007851d00da24a447e80ba8a671794299809d07aa19a400e8b1d0bce324c12845e796fe12b45334533803a2c742f085e7263a14cc32a8d9c8a67007429985e78bce178435e801719ea3c6a35ec01d0376498c2f285e70bc232cc00b86bd043a15bc8a980b319ad1af600b833d020e1af42898dbb200e1b748dc46bd802e0dbc35e86dd0dce361a36ec59510fd1b6e07285fc897f12fc397872518f912fe61f8721188502a641e84bf0a6202a422d8a5102551b5620b84328d7305cc2754675843a02cc158806700d62412337c6fb1f5d192600880a51b81186e8118d791f3d146e1c08e1707050c060b083008a1b10246ac420b84161394572448b8a8e122a21dcaf115f10ed64f98ddd17b10dc6271862c85b30b4c6dc416d8a1a0b64169816d1bea354c0598cbb1b72127441342d9876a05b416993390af105b61da837106da372416c8b1d01e60ed405980af018e217408c816d007e097c3ce8757273232ec2bc80b306de0db428d865d16d632fa16cc3b506e20b44059837306da10ec35283db0c36277c6dc8db7196a0b640b98a608c371c4c9d6443b87b610ea286c3b500bd10ee1da82d30876121c475443b816608741b9836d00aa277c32443b585a6)))) (q (q (ReplayFast.packedGroup 6 0x48f493690cb170a09a406882570c6e0a0c9058cfd1941034651884b4819f041c06782690599033e0018107010e033c1c480d1012216e400b80f5049e4634114822b13360b341328267052e295c16a93a126ae190469682830a7a06c4335855706e6222c55586d30aed03d60688091002e18dc6fd808914ae169435e86571c3d034606885ad049d034600b822b059a09a447740cf820e0dbc11c8087020e005c06780d122f2089c6a68c510f66287c2d184a9144903461e580cf141205e45118a0f0e5e08e42ea806113fa0c341bd87eb0f0e03440438107002e250410e84c1049a1ecc12783d31abe042c35e40cf847203d461f813301fa0c340674133810e041c00b9179044e353462887b318e2168c66d40f5810e041c07a8227055a357c12640f587960aac60981790472175407e80cf01ea1d6c3c380d081fb2fb41558c0081eb0f2c1b382390fb6033c3ad8107061a30fc32e84bf0b721ac4915833f04b20b6c8ec883f0bde30da067c3cb047207cc08380cf187e300407a87eb21b631f42b885d526ea197463d40f5847230fc1e58087020e1e1c00e853f0baa30840bc80d118f60b8c2578d21043a0dcc126824f1abe0f4c4c440d18472197433185b9034e0dca067c3cb047207cc043810705562fb4067807301f2093410e801d277e14fc62085d518264b940bc87cf02de49d2067c23902aa0da4155896f079607cc07a8e7b01a21f3c3bd80cf02ea065c75240d1810e093410e823905564b949df8c40819f07cc3bd81c902ea033c068813502661d2a07ac23902aa0da44b783cb03e6041c1508175026204d409980e70baa304c0bc80fd04b2099c51880f507d207243ed43e982f20cec15982d481eb03d406780d10e963b9a07ec17903e6041c8ec8c3701aa1d343b180fd015e09e2150c23902aa0da41e581f3020e1ddc3bc87cb0faa121c15080e784ca039c1f442a182aa0da408385d5182605e43be80cd244e0a8437a9218890f1c243028c3701aa1df40bb81792576304a1fdcd21055613021f4ca310f410f2e596860113b50e26043810707120f2c11082d504ae19042a785fd052e0b321f2c3ab00990f2e12680868713021c1268389020e021c00b82290796295c4599294879717fc04882570c6e0ed623c82828713268c043437398d21fe450e436f803a14fa1b6c5b110c5021e70c8086854b13a41f24087970e0db42d38b87054a041c0df8431076a02fc062808717122c7408380e527122bcc25f8b8707120dbc0f78359002e4ac48a7882b106e21643ea87ed10760dca1c4c43106da2c7408380e527122bcc55681eb187e021c5c484bf06de0e240018431020e481c3878701167614fa1dac08708622e2458e810701ca4e2457984bf170e365c71f857506de142c41588370faa1fb41b98c3f0712481c38492ba8713142c416884f0a26304c358916686e70d641bd830b10b2177433b82b3067e2d921b7caf309d22e22120c67d256d021e1208087000609045c3836d020e005c6d9856f23da09a42d0838884830dbc5c3836d020e005c97e85fb0b36163c2c9895b09aa09a4120436f970e0db435293d686db2e1c1b6836f14ce0ed41b984ad16fd0ed602f810701ca4e248f6920504b225621b9c603020d0dbe15281070e7217ec2c440f78e6a03da1b6c65d170d0a9656c92fc820f041c1b681071e3e041c1528ad901190a96152810715b2331a152c2a505522794083832918650a9608382a506db299c56c91d4854b4ba4083c1070c960a94083849f09624dfc04642a5854a041c32542a588620a94258836c82871794987814286db041c5de42a594fa0a944e34349886216ac00e930e8287000c2f28735028618b2083c10706da041c1a4896d0ddd0d261a482a5020e005c193836f13e616a4632436f8a6e041a117c327045d0d26083834906db14dc1da41079816041a1a4c4dd0ddd0a7e2048d78831f000c2a784850902138c3768aa509b637fc14f809d003a2c7439986db049a0d2406280bf05aa043c084812511b6063c27f429f80061bb42a7829e86932c7437684e30ede153c23b8aa51bfe365c2e1434586da3da41a4834486db0b647b5836d06de39b479683491ebe0f241c28f6086df0d241eb8f5e86db183c79e417b802e14f413a86c102f50d26796800305b23dac9c08dd90f9219e420483ff1eca117c76f8f6701523d8a187c30f1ed22c7473680f305b23dac1e58f6100ae2694796434587aa3d7a187c3d71cda0f247b080f3221e3cb216cc01d0e4a00740798b1d1cda0b647af92811e5a11ec7b2830f07923d82187c03107f50b66796839d0a96121c67981731e9d0a7e6df8b090bf21412117c0170cfe1c74500822f0cc2194449d429b84ca0a7c14d82290e124a445dc834e84e33cd4794860f1e6507b61b58d9483c709941a481d70be9077e0158fe080e30f6c03841d99bf628c414141d183a2278c549830f119d07465f88ad682d315242a2904281af01fc84b40b3903a078c566400b89463262001c00b0166087400180d707ae0f541288d9a81af002c059821d03be1c1438983d50f760f24354849b22f501860f689d904e1000e03087d90006002c059821d03be1c4c1b9836d01ae094494b8b1d09360cc44fd84a313ed035e030800300160dcc1b689df00be2cfc1f440618fb21c5a001c00b1a96018406b8dd30a8a) (ReplayFast.packedGroup 6 0x81e0018b3a83d7000c6984125800604920f3c0031a0507860018d12835f000c48741ab8006148a0d1c0031295062e001892882f7000c486415b800616da0aac0030b05054e0018508829f000c25b412b800604aa09bc003083104d6001831e8263000c103411f8006079a085c00303c1041e58e91ac81fb4adc2238e428013000c0d58a57035e002207ac257000603d410880fd1a62165c47740fd80064fa431d863d0a9e18cc3c289b301ea028c2d5824d1c3e011c23c8b33023a047c0bd8a41052e079c0f0920b04061cfa07ac54f2166000c07e810701461e149f480f516b6395a07ec54f01fa032408589b31c3e16bc0a284791ab9042e00181078b2a354207ec269014603d410880a681eb153c4d98e1f27d216bc0238c8b058e4f1c02a40e19e8e186a068c05f01c22472067c4e903e24ac489c8aa8810f17ec21b859d0b2209cc3b2406180061eba011c02301a2021c06780611881039e008801f06d9033e01180d104dd0236332829926a5008e08380e7086202340118665019e4d4a073c08d020e03440118733163208e425783fb06e6033e00e8017029a09ec06d82691bde469c335853c811b021c030c3270046021c083814f01e9008e07e8131019e039c030843101a2023425f8107026a04dc1b3815303d605e40858bed180a300c9658bff0d62008c33887eb0fc6072499487d52539042e09880d100c210c404680e7019e04d409b815303d612fc0438107044e36cc2f581550faa1f5c3f1815b18820dec18588550215056e1b3815b188630ec35886711081056e189937482ab01840838087044e36cc3878de104b204dc0688431011a039c0678131026a054c0bc833b05660c641814153897e021c0838b2d16362cc45868b2f165207d414a831326ea19c459292df0fc504de09a813100c2021c0838137044e37841328c230952307a09bc0cf00c2021c083817517cd04d60678061010e041c09a8175010e041c1668be6826b05540688131026a033c07380610862023425f8087020e04dc58d81f506f62c343f1822714ee1f541068de0826f05540688131026a033c030813702a50556067808d010e041c1668c0482a7033c0688087020e0b345f64137810e041c86d87e30faa48ac12c8de1044e12c46014135810e041c1858d4d0eb504c606780610862034404684bf010e041c5278ac5155a2a3c5648365052a089c14d8abd1bc205f42f7825904ca2a7c358922b0faa1f5c3f1884121b619c41858d4d1581033e0688061019e293c150808d15922ab421880e7097e021c0838175153e04c429b817c826310c456282d70ce62fe409887e3272904c63ea8107245609648f685eb2651033e06880cf0c9603f60308537010d033e043806101ce14dc06740e780c20344043810702ea144a067c30d03ea018421880d1011a12fc083837b0fc61f540678de104b209942588b2f18fe48ac61140cf861a018421880d1011a12fc0fa837b0fce1f343f2884f043a0b8c1748b2f18fe0acc08380e50bea2344611408d80c203440438107002e05d4289808d0fba0cf43928259043a08a405788870cba033c5278b1b05c62cba067c2d7133610c408380e7158a2ab40be8a9f05424e5433981790fce1fac3f180cf0f9a1e1c3ea815302b60bac0d191ff15820acc0988ac308a2062a073c2d7133610c40f581550c960b8c0738c2302f2033a073d3950269033e3f387e30f9a1f5493382ee811b0344083808700c205d4289833d0e4a089c057865d13362f9c5868bed151e300c0bc81ef26ea1fac3c381a3026e19a45fe406181a2088c04380cf04720c9c030808d05562fea046c087019e0c9c046406181a201840838223079615c42898239187e14cc1418dfb1462032c9058049068a04dc16d8da30c1e104a030c321055a088c06884bf0b720f2c0678087020e0c9c11c806113fa2894507802306b20b8c3f1821d25360944073831c80c303441118087019e08e4030832706420ab41e58107002e03f419f8c3f0fee31ec09a84af043a34841b987b304a2023c6af866b003e112c0d2433f81a2021c067823902aa0da419384bf0b720c2c08382ab188219cc00e853f182605e43588ad3186e476494d8259043a1d62190c2ad0446034425f85b90796033c0438107048e4a6c3d98637064e14fc03082390a260b6c1908c13188230fc5078c3717da05e4358842e8643033c18590db0fc60c7415580fd0f06308218ec9fd141228945118a1b0ce64b7a16dc0d104460f2c04380cf047204dc1b98107048e1ecc00b86570d790ab611180cf0632021a111c2ad0446133c0838087073e016c00e85ab0856472c91290cb0cca19ac16d8087020e476c2fe90f308990b6e0eb80eb0516132c9b283f7089e111c23d85291962442a166c3191a99088e06882230a260ab40438107002e192c9a98665003a16ac1a491cb0532432c65882570616453a111c087020e14fc31485df0bc617ec00b8265240a44b40eb822b0a7a088c3228350855b021c0838327029f000c00b85a90d861ce42fd8509029e229a150c1ef15590a6e04381070642089c33f88552452042c06740d1820e06fc083808706462b5406841a78caa23620bac0e5002e0a6a09acc0105c631ea099c70305a9042e0728017251e089c34182671b66021452040f58e66033e0678087020e03464448d17063a)) (q (ReplayFast.packedGroup 6 0xf2404f801d04f62c4467e82b108560f3c108816303960754927832b114a08fc2e082cf073508fe0e5924f03ae075413d8dfb261e31cc13283c70326157411ad2b70383269c1ca866482c710c404683c9003a09ec58882591bf60f3c91282b10856058c29583c7038218846a28265242613fc6748958838314c4550827482c710c404f801d04f60f3c0b1862127f20b3c36c4163879e0f2404f808d086200746fd80cb04f62c4412c922519fa0ac4215821102c6147c1e3866b2476116c333921282c7489400b8cf1043e25ec55a82cf069a25645b590d9072902361e48431013e00741e78fd1019203041e89251032a00242158211002e0704128930f0122465c1bb8ba50532044c046845107ea13ec70082b500b240e4238816283830cac4da917b0d1230f20b1c16f0591027e21583c9079e0f4402a9197013e10ac1e483d100aa465c0e08009079e08442188163003a4c3c91282570f5617040b286211a8a0dcc11a83f501fa23aa11acf1b136e0ad4475817101ba325c22f88f509dd058e21583c907a201541e791bf232e005c6c58e2d04ae0cb2004c42b07920f3c1e88431002e0b4c02a81630012482a0b1d197013f027c05191db04ae058a108c4e3079e0aba0f3c0d5082106e63238fac836305bc3b941ada1e609ea0bdc0311c5d0136064804c826f0bd417e824c825f226425384b118a503ee07d899f1f2d03ee01f803b1e7d024604882350dc61ba427c84f7036a132407d81b90e66005c88482831bf603240d981ad02f604dc0d8851f0a5214ac10f89df125a159444689b5059e1a1409741b1826e08d40da84c9050606b40d980c904f637ec00b9109036226d410681e704d2084427841e7836a132488481370e6603ec0dc88a513bd04de0da84c904f608d427c80fb03721ccc884823f026e06c4224897b223106c60f389b8826f08fc0da84c91bf6005c14180c9046a06b40d881b902f6094409b802904f614a42098274847f06e40da84c91a8a1ccc0bd896084232d0446c417b846a06d42648283036206b4064827b1bf61b8c37480fb03721ccc3e1867504220a5c17f817a842308fc47982730422112211ac1b5099206e42b3897b01f61ccc88486550cba199c33482d3120e08d45d49118846b06d426482d3120e09ec0dc856712f603ec39991090cba28dc333865d0caa08d207dd1090376024407d827b0f3628542b386bb27de062c33382d3059e241c6658c45046b0bfc17140fb8cba06ec13d868d018229fc04881b90e66442407d83ef0caa199c33482cf250e106419582f9046a234c67144198a1e0c64219841901de0bfa20cc69f01520e9c20c842887df06ec0dc88a481f706ec0dc88a5037206ec13d82590d1a030406480af07de06d4399910908664a6c21783dd00e6017c658828d002e03ec975898924c2252426786b281f742dc28c898522ca034c91180fa885f0f441dd8dac883b3cfc7a183ff1e951066076843282f70a5c0bd441385864a1a1fdc55f1fd5096e0c391f7099a13d412d43f98a9e054c29e43e988fe4de21e9c3fd00450f2e2a986e70c5217a214ac29527ee1e121cfc16f06bd0e4620480228713183c42f437b885a00721b9cd45261e15721b7c38d0f5a19921b6c30b23722d2442c434387aa0f3c19fcd67067e42fc5fb83431e063b9c3e48dd908e23c1c21f8edc86872f5c1a880f90686152c33c939120c10d467d6840d1f710cfe3a7833f01f20d447d68faf1f72015c2e44351a7020d0e82f90550a924e4219fcea7270239ea19dc5210a6216fc0d7821e864b0ffc42d8f38864307e488042eba6de1d1c14280e485d323b417482eb15b23202175c8ed09ba0ba4072832113f610741758d09064e23b2175c2e901ca23b456c8c810b5227ea174c8ed05d219745ea42e9867615f41928bd101ca27d41908bbb15020bac5a788ed061a2e9c1178bb10efe1fa442982e90c2d0cee4768a8105d60c845dd830d174e257c5ea832517a21cbc5a780e513ea08bc5d883550efe1ac43f2884f05d21b5a192c8ed05d62a041908bbb061a2e9c5a7830b09ba16a4565865124a6239c4534321969e0ca447642eb97860c8458182eb17762d3c29d88ec86430bac5dd88ed032a139c192831f0a06403a18fc32527ad0bae18f8bd1224e1fac41980e513ea2a040f988ed0cba0baa18fc8ed01ca27d4398842b179603548f78073277e2d3a18ec09d05050c0e85983dc85df0c2c8b842eb97aa23845e142e3846a0caa072c2eb05c62d3c5bf80e500be4e241778af514d607d42188b910e5e0dd4273915f105a20dc42787ed06f631d4510865d172a174c26c895d171e238c5b342ef95ea0dd465b83530ae22d9a175c2eb05c60dd4177817501ca1ccc35182ff8cce19542fe42ef85d60b8c2188ddf0e660bbc32e837503a24e346468665272a1fac41982ff09620fe48af42ff94a6139c8af42ef85d60b8c29b87331bbe10c4646837503a24e341d8939527521faa175c53711d90b8e17582e3186214dc5b842eb8962233a174c5d317850b8e62681bf17a5094e39582530da902a612888d304ad000e00180a885b7000c24a42cd80061892163c0031a590ace00182fe855b000c50342a18006144214dc0030d910a5600185ca850f000c68a427380061292137c003068508e600183908447000c14342118006141a106c0031209) (q (ReplayFast.packedGroup 6 0x1ac87181dd039a083c0ed835d017a0a1a0edc20f008e0ddc01441c58492438c0ee81cd022200741a1402b80563e220ddcaad158a271c6838abc835700fc1e2418b807a00ec723415584ba2e0c2728b9c829f01fc85640b397b635c2058ce77033e3b5a04ec15b003a2c740a7809d016214dc0aa80b30aaa0f541e491690cc60c0c42e83ad037a004c05d808327ee075463c90ee82ab19849aa40b3803a2c741f9801d016214dc04e814f1bfe2a9426d83bd163a09e405f80c5021202cc3c780290cc6322c06e85530f4e0d8c11e81d51a9202ea059c01d077a09e408480c5017e043c058809d029e2a9426d80b30cfe318c41d8307237e1a8410340b3858e198c15682d48163062c0a7873f013a007455284db077a2c741bd815b0b9a02c42be83cf0c6e2c241038733049a09e49c680bf018a26c40aa8d230d8a016c4d5849706960d74059811b103d0556084810f05420b541f482cd27c206aa058c01d077a09e4084814f163a0fcc04e825703163c6c39f8dff154a136c0ad93a114da1c542dd815501622dac4aa84e5037502c606280bf163a02c43628aa307861a2a0ddc2f920a205cc75d418b813a48d400e409d83162b6400e818b22ba1bfc1de809d03b60f241ea8b1d25ba26020c5c01d029e10e42fc809d26aa14746ff8aa5077a2c740ad818b0e7e2174111847b1cc6117c16793e1058a016c0e289a7208a0c3c0d88fc08317053c21c85f90a3a16ec0c5414f83760f5400b85e1003a053c6da41bb8cd2005c0dd85e1003a0f2c1de8b1d06f638fc0ed83dd029e230431f81e10c76126414441bb8bc200741e583bd163a0dec05f80c52502064c0a788c103c218ec2298288829f2c741e586e1029d056e376815b0376063e242850282b70e240dd801d085a0ef491a80170aa61bb49aa85f909fe37fc2818d2308be12040c784771b02075c58e83dd077a03cc12b84c309060a8c5b582f902e20b620a7c14f02b60f721c4c1bb013a1204376850285f310c43d28a75148a462c89d8a6685eb0be417a40cb8092032a1bbc01d1bf5032e065801d1bd10dce09790b705561462160d3c723f221f462a875f0ca24ad213bc2850151096e3e382b88413010414141998c56138c2fd80170b2209ec13483f8825b14fc47a412594ea4bfc53840378a9200da06ac60f00fd02e627f922518f1013e99e879d000e14d2022c04f1eba3cac2a480451ea20f5c06a404f9e56066473580b9008b3cec09280451eba013c76e812d004610047aa85bd1b7d049602284e31eb9013e79580451eba066473582091eb6152c00b8f3b04ae127479b8277003a03cc0878109009e4e440928dd51ea5082679580451eba189c09687c908be4e8c37686a10d36081a022c547041234dc02287fb0f3e0864795420984120f6c7ad42098b9a15f412d412d841239ac795812d1dba3d6479d8023081602e67a883d5017215147ad42099e5606641eb83d107b63d747a88f5304123d6a096cf5905823d4409682c11ea23d641bd8df91e760f4c7aa412d9eba102409642c19eb20b047aa83d71cd60f547ad83731eba4a041bb88050f3e4c84795437787923d4c1eb8e6b0a2a11ec7ab4373880604b2160c3d51eb60f240528f5306e633941fa8f5d082e0f5c73582c1076d0dce1e48f5307aa3d6c1eb8e6b00ae0dcc00e8f5d06ee105c42282c18e860b021bbc0a506e64f8c0c391370e16148423d90b286e70f5c73583c91ea60f547ad80f3221e3caa160c84327263cea12dc3d11ea60f5c7a88f5d1eb63cac104c3891e7501162a383a3008a0e92100c201253104b60118f3a808b117c0228f51081a0ffc2048edd1eaa3d6400186de808b32bc79580450a92035673580b987920f547a9936b1eb5009e2188017017200741a48027009b0a0c6fd80c90e21009e05c8349085610c400e825b0616009c0268017012236ac4cd80b305060b0406a8dfb015e0324004824f04ae051c1da807319624bac16a841b025a133c27284df0912082217cca8b06262f9217acbeb18310b063988cd884b7138c026830b134102e602680170172138c45f40b985ea0134271930f002e0a0c6fd80c9107630f2026c5ab0616169c17a82f900be0f5402a856f0862005c048804d0582037416a88a70a9e19b415f8dfb04f60a0c62a8377005249149b8867518de096c05c430194ea0c4c5bd42f98b560c2c02f83d500aa10c400e83b485eb0c2c8b8886685c71b8c374811e859308b418042af923e32e49a74275a7761ffa139ca4f09620abc58d8a4f04e62cb40118275161a0c3461487eb106607dc3968b2f11ee129c2568b29164e19f432f865b0a16133c02d80fd088e0f0435f42af95b22cba13aca4f03ee09cc5968b2f094e12b45948b2718de441494693bb0cb60ebc21a8b2b164a2cc402d86af0bde4c0c93c84bb105509ce5798b2f0e7223dc52784a7095a2ca4593867d0c9e1b9408f423fa04e330480f4235846a11942388ec4846b39bc2318e728423298c1868b56840b4fdc31f918083834504385419387ba155c18141638b4e042e27182ae813f008c6d2408d856a38043e482c90362411a004c3c9086200741e79225011a33f4004842b07a208446fd827b1622027c128919700ce02a43108d4504ca042c0ea8493242613fc24481c0821710c431082051a8a4c3c0858373046a064a04fc431011a) (ReplayFast.packedGroup 6 0x1e603c8f26828716ac705814285030a040488bdb09ca29d4258866300390a0664b84e713fe196c848426f896200720c6c2bd0de24e9c1648047031a2d6444b423382fa2a1a110cafd0cf5087e87586d90851048e9dd8432803f007c091421380ae1d52101c40919cd00de203803681bf003c11940218042037a068c1d701a1056e313815a82f700fc0bd4025804a0a620fec0e505d107be10982a08377008c30341878a8633b2098c213059503ae00f877081bf006432440d1839609ba043cf2700f20bda03bc9bd016a291200ec07715f203ac5d0801d16d2021c5cf86b106ae07c40f7408780ee2be400e8b6902f203ac5d083570e4610c406889ea803b2e1c06f8b87010e29cc5a980eb174201dc57c892313d60bc40698b9f257e0fc400e873d249e09b40e58aa1095a030c5c9866b043d037e0438b530262037c0c3413181d601dc218813104060e1c37e8ba115f207c45cf88e1037620dc539874116be34cc0bb82cf069906ee04380eb00ee06ec4f58431246a04c20ddcb5301d62e8403b8af905e2034c5cf92bf15aa0fc2043c0eb174201dc5418af924da2de40988359086227ac04391e8830f10b45c540eb8cd223a2068cf17170d01de03b8b79037602445d080d116a603ac2e88b8681a301dc5bc81fd0376061c5cf8091174217c42c68b8680ef03444f581fb0376061c5cf8091174200745398283015e2e1c27285d30b1a38747d18ccd0bda01dc9a241bb830e2e7c0488ba1037603444f58c9103f649b45b486b1170e1394105c5d310e903468b880c701a107be5c381c789ca4e6a0ddcb9f16f24c4c1538b5300be08820c3c091174210c492889eb16f22e1c0c383f101d6009c47840eb92464b9c0f19231058603ac6c58914830f02445d08b8724a22de401388f882b31c8c894408781e64c4c491801d04ca476c0eb92bb2466021c9124131973e2be45bc8ba10262174c8dc82a482632e7c57c8b7917420d640f78f1b273a23c44ae8b9b10ce238c5b441018be212e207bc023058e03dc9688131155a2b24139835923d103de1638ac902622ab40c381bb06aa2a7c1328a7d020215d407b8ac5118a23248af81590e66271a0c3c10102622ab401191e8820306ec12c8131155a0d9407b8ac5058e2b243908023099e082c2708abf0202105c2f790f323ee360c8fa86ab088e2a7c560835523d61fac3f188130faa20e41a0848f038e107a080c2c71592138455f84cf020202bc6254101858e2b2416686cd0da6082c0c384cf27b6008c0988aad23d61f8c3ea87eb0ed206ec12c82c7159203dc56289c70202040c0e3828114f90b3655e81bb02622ab41638ac901ee2b1421689c7059a0d5416c8a9f015e09941728a7c859b2af421689c7058e082c16680af05b10b360988aad058e2b2407b8ac5004647ac0818a7d0fc61f5465486f7037609643908d7b038e0a061a08bb7153d06ee0dd82d9050204c42ba8aad01ee2b14011889f157a18642f882cc85b30b1c56484e1157e133c62542818b9a0a040ddc131155a03dc56282c715921c8405782d9018e271c0dd82f91ada0b3217cc0af05b20b1c56480f7158a031c0dd89c70da61d8416641bb938e04c41638ac901ee2b140118abd03764c04369888085b302bc0988575155a0b1c56480f7158a008c17c8abd0bde227c3b5935f09c2271c16c8abe85f302bc07b8ac523b229f417280c7138d04c609892e914cd04c61638ac901ee2b1446288c9138e0be49368a7d02b24ac48e9827309c24ee40988abe85f30b1c5648a9f05f209cc604895d1ba2033a17cd1710646299a098c13126a506160c282bd10f10b661638ac906aa0d6454f8273029a25ca166d1d914f90b1e334865d0cc909d632a934127561a1c44740f794ce3c7c0118aad0e6203dc18582c706da198c563899b26a61a4c13a928d2382353448d8abd15862a7c53e821d0d6a1f42163c0f706160dba07bcaad0046449c3f588330e6210c44e381f9059a4d4c33280f70a1604c6463820b088e0f04335813081ef0b3433288c7153a0b1c07b42cd955a008c89387eb10660b341c688c70c9e1ce41638370859b2ab43988431138e07e446382d9059a142a16cc67d0e721adc32686591106047a166c8c71592082c2708abf0cbe111c1e08130858f16ac5334131841604c496842c190ba0f5c16042c587ae0f5442e82c18046095c4cc8a6685231d8c3798290855b09648ff42a3963a1e220eccb1d03b10a1e58e8286851311c40224287803a076213ccb4306262962083cdab055e266c40f82f106710156083805484cf24941c6421184222d8a12ec0470fbd092600e809d8862027211ec257049a15bc12140c38b22030a111c0231d11083e196887d0b8104c635f8ace82233a043e48eca810b04c423080850221081e38093b683c3103c13941db8046406a0e2c1bd1cb609ca0b2c00907b90476022821702de1f24753406b8cae17f2014c54f21c600a403581dd039a075408e8165278e068c2fe864105a90476871806b023a215c01482d4823b0bec01490e305a9041e0cc91f88053438c035811d038a081c08381dd039a00a40238111003a041c13e81db15c6041c13e802303b742fc588833e8053083c08e806b005207148fc826703c2153413e919b03b507868fc820f03c1081e8fc820f0aa2012c0f0c02904ce0b020e2c1c5023a))))) (q (q (q (ReplayFast.packedGroup 6 0x42c20ebc317246906de2588c5a825710c452c8ae9054a2ada070cb1d0632004400b872504a203844438231004225da070cb1d0e4a03140878109049209ec01082cf199600441288dfb05a60c64399801b0256090c1d3921b223626cc248805b08be0d1c07087c91c01038e4ab83550421031e1d78b4a81774be434040839a0a12b469c40218176198c1ea83c90aae217405d83ab090211ec04180c7013a2c740718497078208140108e3e81c702ec240847b07aa0f242ab885d0756020c0639307085a027458e852704f637ec879828b098a218452581d501c5031e58e81e703fe4e2406381d7036d079e58e80f30cd2016c0e6c43d207d020e05d847b0756020c2ab83c9013a2c740e68e3f017e079c102c86f0fe9079e0f386631301079e0ee84310cc631dc035917a839b02ec33183c90aae020c05d847b092e0732071d245046e038a0e6c4310cae45ec36d832318ed02ee2ab90b30e49020e2ab83c9163a051c0e690b31c7e02ec04188ea839b0b140a383d5050210c416383c9013a12040e692350cc6319c43341cda0d2403c307906a839319f410241b380fe21da0d7ce9902de3d2a0d3c54121da190a06cc7431ca1025e04b80d906c10686124852e83172c74008824c82c316ac0b2415d81a60aa42f940938086322c04940ef83660b52076c3e713a5036e1a88ee6819311fc9b240bd83921ed4149408d837a03dc0e2827302e6068203dc4a3095e28e2038c0ef1aa9013e4548b4480531fd40d7401181861a94008832322f61a94008832315fa34d41678029234e01ec0ea81cd123100a600886a5064603240618afc80230f3c008801700e21a94185854f0afa4e34036894918de0cac2d58247191a00a402784332536369c31c85f111d9013e6468949271a10b419e8da70c721be405e4029a6ca0a52008c6a5049600a400b80710492117c0a580110b56091c1678c45009e0b4c32b86690d7a171c1ea83cf0e7e06bc06d8489088e016c04640db88ee13fc9888496809f0c64008c14b0d4a092c014801700e209242a782d306560b3c33480db0186004469a8221188a15ac02740db8d4a153c06191b0809f05740b08017110e0f941ea8309134e0c6a008c2cf0296153c352890308be092c01480170492311400882d3065634d495a82210ada265c4ef80ed075608fc23b804e8023153c35289030296311400880170cae1af43d98a368023117c125802900e2092407680110756062c11f920b08ee036a0c5c3ab07ca121434740ed80e209244c940db879e013a03dc0170a9e195c29e8249234e01ec2cf82828193005c2a7806d117a036c0d386550191036e2a7866d26ca1e446448498819315b42b48adf19c501ee0e692f3132d00a61e786a5005219a43324029802e1a942a7802926ca0a5457f40298a9e1a9406492d30052117c038827300464d4c223807b0c35032601482d307aa1222014c2cf00461a94185854f0d3a4d4c24b80290902121422f824907b6013e07d88cd0f92409c79f804f1d1902f631c861f04a62c02038c7df05a61a942a780ed0b56091c1918091079e01c4267869d017a10b494d80c901b6125a064d1f106161acc09740bd81da16ac399843280e30f3c07682470b56005c16982cf1216241c03880c9086607fca0080bc8193241c00b82490192060c173821f04f503b606180c70d4a2bf42a792b50b5e0f3c00b82d3059e10cc165818b053626cc27a912f08520774076823b1b15062e00b890b27fe0884195415f83163cba0a5c24904f503860118273130603840cf8b0e826b0924759822307aa0f3c7538bd71d5210241ff8e5f1d5e3aac0528423072604d40018ead029612340af811f0c561ba485b85d3193212c4570415f8492088c1e78ea907aa2f5c72f8eb31d4e102475783ff1d56000c756848d0296118c21180a5072604d431d89ab05ae057c17e825b1d35057e124822307aa2f5c72f8eb31d4e0ffc755842308123abc0528393026a18ec0a589ab05ae0f3c75480031d5a12341128e828297092411183d51d4e2f5c72f8eb308123abc1ff8eab00063ab42318423014a0e4c1e78ea90a9e330c37f856b1256125c0ea81cd03ba00a474184bd05663a6a001c4770005015621882b100a901de0798077148a29bc0f38a688207092413e40d98ba6052c131408b81162dfc19386648117008c04593d722e20ec428182c51b49022e07b8c3916fe008c0fa873101b2040c89e87e30116284c1bf8c6b061a2ff432e822e81b32dfc0fe80e5131a008c1c6836f2296199433e8d4d248216b41628bfd01ce0c3413380d907d5040e5bf8023020608748eb8c61071a199433e83bb248216b41628699040a0f740af80e91961040e61c810317fa246c1c6410380460c348938b7f071a0dbc332867d18d216b49048c6d02064b1450e422f845e307216ccd1f04e50b3656c826e8597075c8604197832e1e32027c54902de013c22c423f8732143411f42c98192030463142c7a0da29c4331913285432e8c12f93191ee5030e2d3859d0b22138c21880170b5618ac31183cf08560f6c1ea82c704f60cac169825921e60e1c92882831bf60a840cc81530396073467e80c30a720cec2e38563092e484c34e936500b6117c0468958858f0f3c63785a70b5645ea153c0230a26205a150c6a50b5633ea0bcc1790d6245ba14cc07f0045) (ReplayFast.packedGroup 6 0x421484c816d213d02e6124842b07ba098405081c7017203b20b3d2711d31005e00b8166804300849d9427980420dca130c02104c1007e00b801e8287005c0a140a7802e029a091c0210245041e010810681970084065426f802e362a026c0170099099e010852484c7005c35e425b802e0b6a0d2c0170349094e010867484970084146424780420bca11dc021146d08e60108b8c846f0084518423180423462117c021164108b601088d6844b008441242218042358a10fc02113ad084601089e080f7008403d42058042350a0ffc0170fe907be0108c9083cf008428c41e38042253a0f0c0211109076e010920a83af008498941cd8042467a082c0170209071e01093e28307005c0c141bf804227ba0dec0211b5506de01082b0836b008419841a9802e4baa0d1c0170e21067601090b4831b008467e418b8042272a0c4c02113a105de01089e482eb00844e14173802e14f20adc0211391054e01089d4827700844de4133804226fa095c02113f104a601089cc823700844e041118042274a087c0211375042601089c481e700844e740ed804210ca005cb0515d6002c647407b945e01ec07689ca81df4b8426540e580ca0d141eb82490e3241ca032c0e501de019c2a080f31d6a01947308e8b0c1e39f464f87970e8a0f2437d8eb681e73a2c0328e61004610340724065804239f41248ebf1d16019475d802301e63ad412f83ff0f3a3ae43ba888512260d6a079c06526c23aea032c2491d7e03bc0338e8b0c1e39f40798eb500460a0412b83c905a6019475b40f39d1609241c88ebe81df00443ef83d51d6a39f4010809b068a011c3e4846d05a23aec077815b276503961248ebe815b02b4665404f81ca16ac02f80e5009e030c9b085ab01220152072c2491149013e124856712f6092400b804e81a301fc76c40c984924c3a063c45f12e9031606282491f89031693283d500920f247de9361195e217422f8fc100ce0f5c73e8345005e05bc23d8fbf022e123428a880510020df440d813b09ae1102033c2492106019c063885d0492420c06280c9068a0f5c75e8067079241dc08c907d090200d4232808a81930d1403380af0492420c072907e80cf008403390531e220344169834501920f5c75e816f27c606d41e490770092076c6b58caf20fe242c23d849720fa12342728ae08193032478840d18492420c062c07f03b5019e0ed806701a241c420680c51e2103960ce81bd03c1034603383d71d7a0f2483b805701a20d149c78fc281c305cc24540d184920a0c42e80c8818f031c83840c9818a41c2063c40d03b50316010901b0046019c204907f00fe02945908345007a151c001907d022e11ac1d287fb0f3e34bc5188ebd22b63f0a033c2492105018e06282490fbe082413d8dfb076a0b5422a802700be058c0318431002e092498783d108560f5c38892eb26a643cc0338857041a26da062d0a500bd02fe21d8a4480bb017442240ab895e0d6a04ec0d310e245bc3db82dd10e5021614e83790b0e212442587750f3e0e9441a8f9681030bfc649830480cb07941a240299b6221d2010c0290cba19a4475809d04f600842cc809d00521ccc58e82831bf6062c084810f018a091c03282ff0472090c094801b051d0196062810f021200a413a8337045a07bc0994021963a00a4010866712d600a432a86da80531ccc0108b1d0862019404092e90e4a042404e827b085a14dc879873f0052094412b82cf0ae603840f18153050a0a9c2fe866b0a0603941ca84ad025900a6218808125d214dc39f842d0e4a02fc062809d04f6043c084818b0b3216941e780850ae60e5c01440858862020497485370e7e10b439280bf018a2c7404e827b021e04240c585990b4a0f3c2b988db015600a409b80d08053062c123801705aa021406483f9045a00a2040c733018e0204618806501e61ccc0638afb010230c49c68065013a14fc1398b6b15de1ac40e340f395f64e342188af715da17c42c68272818f031c53a8081095a198c5ca40c789d2031c1ac91e90046031c1ac832f00c9031e958883110a620ac410880d010230c4032872d00422c742168b6f16da17bc39485d30c262dd44ae857d16c62edc06383dc810304ac00e91590e660194396801d265a008458e843101e606fc0eb8249085a12c452288af1162297c53092d101ee049453481f1256212ac339811b02221d4441981ed0b0215fc04083e30d5a1e4a095c9550e6604ac1ac909082570dd400e8733086212c452282a509d20c2c8d991e9231605d4279812a82eb1ccc1ba938d003a12c49088a44825709bc531406588620b1c3998b1d002e1c94084810f018a02fc04e827b0256095c126856f00ca05d4136818d11b606240948b330d79019621882c7163a04ac12682570ade1c9405f80c5021e042405781a325d214b4399938d162e0194285914f105a1e0429b881f04f2377c0d4817711b5019621882c70e664b44258853700c904ae0d18431058e4ba4399830b064e04ac0db8b17229e12c403241b788620b1c58e82cf05a6004404e827b0e660084079817527da02a46658b3d09fe07340118e01056a053c38d81e5213e0ffc84c41a388620b1c9748733271a317455b8b1f002e179c13f8c1703460c9c0db41a3963a1c9404e827b021e02bc0ba843125d214b412b824d031a068c0bb81291906)) (q (ReplayFast.packedGroup 6 0x409a015c03b0d2e4d12013cf4b01363e8a012d0271f46152c0128f4b231e1fec3cf8fa30a9600cc10c40259f46009c0129031005608fc6fd822e80572c4413d4027a04e3e8c2a58eff0f461a3c013835b0ff61e7c10d402788c610fc81e4025a04e152c02b82d30d72404a004c0090fbd0086144803680130024010805e80130024061816502c6008400480cb004a0124118832b18aa07bc185889d26a6013c09788f901750096928810b03020b4c02780210656037c3a4400982c6008401280410012009c02a4009804a00ac804800908be3492015c02b00830594012c0090042012402081ef0bf6066459c80c922f600940d4820f1ab901060208027058a00841409361201d010600483d505ba098405081c7058a0e7401082490c12099c077885d133210ac03b4009967e0104027850300820184004804f00420924025805b15aa219c05f8c7501ba13b45b5901880b7008456a91b8809740248098045201e11cc1454041804e00242158249009e0104176866480831e1489b4009804207bc0cc8009032500ae02580218042016c03189a280431f7c3048021009e140c1d8818d0012016c01585ab0492268c0a3804105463f4404f815102d9016e02d82490fbe0b4c010804f005616ac304842b001201e41d880cb017209ec7e8809f21e605b203cc7df00120b4c01081630b56032403c890b093601b203cc7df00b616ac05b816480b71f7c010804f0b560b7421581ad00f21b4402d81270341016e01085ab02c6032402d4079850e008416981630b560324485805b9e1e01b2010c05b00420b4c4d1402180b60b4c3ef805b008e0924031802080b701e402d845f0fbe00ac2d58609085600241eb80fb010a1f7c0b1804f015e00ac0318d2904fe05c434b8aeb159a296c9608110810b0214122808c80b71f7c03c804100b602241438183001216ac06482450af609bc012809921f21ecc0ee8b410cd605ca04cc5ab02c60a5403e405b849216ac03c83d71fa2008c3ef8009009e0b74015860900c608dc15180a101de13fc02d816c80f3026405b87df0132012412480210b560ea4004807902c60a5406489071216126c035807c80f302640a387df0132032c06887df013200243ef85ab0192242c24d9251061601240b1804f015e092412880c104f6096409781e700f2261406f82cf0452005a068c099016f4d843ef409982c21f7a046c56107f501f609783e103cd01e60698d4105220c82015c08d064e10ac0158cf701ae034401185ab049200ac03c83c902860b7c03f82a5214e428401680f900ae026403e87530eba02dc0ca8503031e11d4213402b81ae0f5c1e4802b0119035e06880230b5609240819097026a035c85383fd029e09ec0518fe1045e48043e441358b5609240688023085633dc0d941038b560344011807f01af10ac879814a81a310ac2d5824901a2200c06b813481a302341e483d7005609242d5842b026a3bf48218609020643cc0684135a086110c03f40d78b560924821842b011a002401583d7100606b403f40d1a06a16cc2ed8fa0811b268c2d580c900c60234124842b07ae4eb4068814301ae0a8c22140d78366035c03f90a707fa053c0ef82b70a050346821902500fe10341518efc811b16ac1628023100500ae2d5808d004600ac74b408d8b5610ac124802b035a0342015c5ab07ba01240b1842b04920d246fd80cb035a06a40ca82d321924d4c03f802b0426428201bc00507b600da025c19903dd00de01b800520123eb482e824920be183c591905d07a2441c82a403787ae00161118e7b026a3ac42a482031d4e00dc742804b1cbe012442e8caf008a0f2423d8d611d523ab40f28795071e157c246860d0c1e1ea43a18dcb077244741d986350c6200143e88cd4809704d414f8eb0806f080c753806505c2397c0468013009601140cd80371d56285425981c51d5e1094756846508890716267840f0389023672f82031d4e35ac757840f01190b862be82031d4e012412b82c5050235ac757429f853e080c7538d6b1d5e103c162429f85c2080c753804b008a0f240f28ea88407080c111c2491d65080e1018eaf1cf60a7c101846d1d5d080e172820303c23aac1ff822285cb0e741724203873a0b9473d8ea7008a0b9c1018eae85cf3a9c11183ff1d56000c7568e7b1bb23a9a172c5cd1616088a170c60f1d11023642e808c8073065401c42df80fe01e40a78405214d022e32580f7095a198c04540c5818a33fa14ac2490f6101c63028070803f004c00f40df8aae4b4a00cc01901bd075e14a81d685bb092491241ad9bf206b216dc2490a7d0b2e2a383a0817b0dac16f82e101790ac67718fa11f2e14047cc42a78c0a4d1a110c0c51f75081e33e81a883df0ac415381ef040e0882159caa124fe05ca103c24905064fe41678206856307bc06182a68463494406541ef852a08c40f742a7852a00741108ad50461088614a801d09620882152d11307ae06ca118c4b104610a7600e84b114bd0a6e1a2816f00c90a56331816315b20bac25681cc85270ed4010428f86d6034c3c541a7a642492c0d3428b8812022a0d5c2970bf905ee32e866900da0244145415f835605ec0af428b84920a2c13d428d9cea4dac7bb428b8cd22cfc008804f014608dc49b80ec82d3015c0b484ea84ff17dc794416d9c020ad46b081e50f32) (q (ReplayFast.packedGroup 6 0x9205ec30b00c60aac35980bd159e111c38392d7006502f60488154815b32ac22881fe80c7456403140718f7a0b8a031c01d00c619745bd4063849202e4076810716d90136069804d00e2042401980bd021e07c409a806322be20ac3ea80ad01e64a2c0ba91d906a60ab2038c063017a043c0f881350266021c44d404d809a01c4088404d809a19740a9407181a604240268153017a043c0f880f7026a018c8af88370fda092403881750a7e04cc043838b135a046c185827480e300cc05e810f03e203dc09a806322be20ac41088330e5a02b407983670d6a47f491b83df086a03f441c81ed0c1604cc038807e81a701340a986690209013603180f7017a043c1248135015a1b2c2e9804d09fe2574729817524da034c0944105831612ac0824135815a03cc05e84d7021d04a605680f30d5e02f4031872d021e3664411882b086a20e407e810595b2044207ec6730ce2046c8828128815b03f40828153015a018c05e810f045a04bc0ba86c703220d3c1a692b1106613a439081330be2238c08d813b06520c8c088867303da04d43678ddb0afa22b209ac10502a602f40878063065e03da097d2b1105a213c27486b106ae459a082c66903161974255811081fb03dc07e8153176e05d40828109024f1cdc1c1812582f61f7a082c0bd021e07c4273806322be20b43c082491ad103f605e822d021e2edc908817481a717c409940bd817a02440a940bd809a4ee408880bd0956062a05ec04d05de01340a680d32772044407b80bd132a046a069c6af0d6203cc0ba84f5040102f6339836909ca018c2e9872d180e074c0e1886b10ca1f3441c92e30bde17c410e815b253604ca026c0f709ca018c2e98109009a20b442786eb02ea0b6c056c063026617c4043824b012f163407b404d80c6092c470403d89620132016d15f105644f441988370be218646ba872d0ec205748b28873005a025c1998335051e07b401e816b0d220c543e98584808b19f495b844701fa011486392d70b8902760108004808b111c12081d5098d00f62f880d305520dac05e809c8073245c54d9182806f37ec085402180e600dc01087c900e600dc01c8045007a00841248fb90a8e0e943f987451f260f6c7db83d10c1e19ba01cc073006e00843e48073006e00e4010824907a20f6c7d78fb70abe036c056818681b70e7406d81b9081207847da40ad8c1e3e4a01cc02100e600dc12487c91f710086039803708c611b4010845f073a092402f808900723ee48359067270241e421f90be807300e40218095815a0514137403980e600dc2a3839d00724e0433c90bf17ea10fc7834039808601cc01b839d1f66036c773810526f2025401c410b821648f2056c18d02a10036056800c8247004c1604119802603da08bc0af0cf21034158404d81220c2c026811722e2317a08bc091009a0c2c1868c11022e0f6c1e7899918de375a08bc091009a0c34608801d0616092408b404d809a0c2c0488c2d0cc612b4627404d81220c34256804d0cc63032026c091009a0374508404d8cfe0924026401980320b241414117a2ee01341da8d5a82171bfc0d141078ba60092004c0090471040e004827881f300246d340ed80120b1a06ec00902450366004810681af002418e40d180120492064c009048d030e004823a8183002448440bf8012207a05cc00903ad02de00481cc8143002456e409f801206fa04cc009216d021e00481b4810b002458b40798012067203bc0090e7d018e004818880c30024553405b80122a1202bc00915cd01560048a96809f002452c404b80122f7a020c009178900ee0048ae8806b00245f040138026092401240138076344442e93610082004c7948edb1cd2101c9908f430f2a0f2408c87431e8214547a24013807635ac0098d1126c201042a08035009e012c203805500ae04640f48e9280af101c0f48e9080ab3e742128f9a809f00ec9b0804f07923bda027c03b1ad6004c20383c9205610948144035807634449b080410a82045c23283c9006a3e6477b8be9202d00d62328117009600d473c8be900c9012e72e839f1dc501061ea803b027e3bf403f8119207621746888f49006a3a5a01dc3d510ba17341e483d700763a5c7a48fa102d240ba01dc04b00920f5c1e48caf08f6117c42e854100763e647478f41205605bc09e403b809601241eb8caf08f6117c42e803b1cf23e7c7948f9d022e1454246880109a6206c220403b8b9a012c02483d710ba32bc22f847b0076059c0578041221e0d7c1c28cc9080607cc2da92728077157c05281c70382065420b8cc91cd23a4c01d8117091a0ecc3f78804809717340258ee3010e0f2477b885d1db60f5c1cf8e5c8097103c7cf903f079240b4020c85d07ae3a544ce835e80670024076402b801224242e9830115d500960128033204d00967d180251d3200fc015901307b6410c34b914707a240c2015c2d300550096012803390ba00aa012c02508ce3e8a012c02b10ba0092015cf4b006601040138fa307aa410c74c835f0055010601381ae80570f2481840279e9601048218027079a40c42af804b202600ac7d1404b9e9601048218027079a40c42878fa31fda00ec167804b106a451c25087c480973d2c7d1803b0a1e3fb40209043004e0f348189005106a451c68080d90f29009e013902680830f64019cfa30136) (ReplayFast.packedGroup 6 0x4e0088013001a00040af84590f3a1d5c3b3854906320c9c1918249000a05bc01e9049022a04e499e819508de1194849908f00ce388c84380a907da01c4096403d802605bc026800f015e0034000815f08b21e5c3a2879d0eae152418c83270646092434a805100a601d40f88251007a2444307805502fa18446bb853f034e01841b486730ab605e201ed0151b7a065a009c00f001a00040af84590f2e1d143ca87bf0a920c8c12480051e9a0d140088f7326d63db41288f3f015201bc3078d77050a020413d8085034e145c3dc826f06aa044c15d400f81ae000616983d504920014006800100263b647518e770a8a1f7c9b080e51dae02c400740138a9200040068249000a1f7c9b08065008a00f47508e7501962cfc0ca80c680030f5412480050fbe004c000904d1f1206c423793612159000612480130fbe00c410a87970e8a1e743ab87670f2a1d0c2a28469008205bc34a8bf30001004e3ef83d504920014009936100960a64022c04504f5012e0028f49200640fc23781b080271f7c024803107aa0034193832304924d842ab80130c1e37ec0d386cb01be032c59f890700d602a40ff807c808b155c0e391bd1996241c035404187923dea009c031042a1e543a187970e8a1e743ab854908d2004c07b816f028100f60348799109a001400686d321ea39c474f803b833e003e2378974800b006400283d5001d00b61aa80608057183c076400580320b3c0158005001a093411586410a9e09248d2817280570064007c00d059e095a002c2cf0032003412b82d10c82003c39d93d727d200d422f87c90009003e0068257049a15bc320854f02e60924015824301d6003c00d826d026100ae0068137057a095c126856f0c82153c0b982491bf609ec34f924503d6047c03b866900790016353800502e239ba006c00d05a60034124801907b6093c1da81d8801b0f5c006402781224d8416780df1216005a006c3d10032023c044802b07b60a843ca87430646091432982490066105c94d802d0fbe0a1c0ca818304de09ec089800d01863f4401380fb083a01fc02c9039011a12bc9a2402d848a008c9c08803203a01747f4402b849200b41ed862f07a200cc0158019011e0224039809d0076010406e899b037a074405f82a709be057401480e7015a1172020c03b005601b201dc3d1005600641248669007626240d0403ba6a6040c04c8107017500b68b881d880570f6c00c808f049201cc04e86630cba0ca4789803307a200b41c6803b0142055c01580250556013425681e2807709246fd871e805b072407482068057020c2e980a080330064166802a803b008c012401980c6115c076801902ee008c78d8b890076347c42c8273003a2ddc8f48b81099e055402280b2803b4fcc5c04019849200ac03181f501da115c140915f105644f40208313017247a400c8b6b043e09ec12c826522ca00a200cc02b00c607d40ca828108ae010418980b923d203b4025802d00520074186830b0492013c00c80e2809f0a04076818513ba2d84355820a809700ac031845703ea010418980b904920322020c0ed0502457c41b87ed0492018c30a8727229e07bc29f82108077018c22b80ed02ee2e240dd805b016602f45c0402b81da00ac01a803b148a49b4531812f024e29d201dc02b006a0414936809114c629d435880f701a2301a015c02b0cba02dc124803a8057010405b806301ee0a04359830b0056219c522835906a6034c53a4041816e018c8f4828101ed00ee0688024806b00d401d831f19f500ee01a81ef01da041401485f1012e29d201ac0f70052345c1248035020a00ec13d88890fbe0c8c02780a3046e484412b838101ea0184335859903960aca01ac04d04920aa401285d305e2222452e402981e600d40208329005200d402080cf14f500d6014803501fa2f0201ac0f30652012a014c029016a022a014c663006a042415581f903fa043c27080290ba612b407b410f8cba043a084c04d019f12b4084405b89ca0b6201ac05b01fa00d202dc05b019e198c020410f819e2a22084c66303f9022e04581088097012c05a810980822f8a07ec65d0169033e25681fc816b19a4476408b808203f2025c04101fa345c07940418082043c095404181e60104444808b177e01e402581fb130a2f1c2c688f90c3e4eec157408b8266022c0fd84b101ee139408d408b808203cc44480c28083010458384b1148d010605a8041019e02d468f808a819f02d436580cf021204cc0978bae819f03cc1918249247a09b437e92c903962a841a682c30342098c12b40b589d207ec12480f3016a0564067882d101604a409a82ab0ba610541ce813b00f22ed413d826b150e0c8c3ef81d903b612b449a811c827712c453d824901e60c8c53c87df0e8206dc0ec823c825304a409ac04b026712c402d412989d207ec08dc5d30051043e258804c8213012c5838bb5025e2f8a082c1fb03ee013207ec4b1151103ce14e824901da07bc012865d16aa174c5a640e380c6216407185d112ad029e053824903d609ea02ac04d151a0aac02a40d384ea298a060c30b19f2089c12a408584ca021201ec0dd00d900ae12491b90182018c10282ab0122009401585d3007902f612480d3004a024405e80d101a6017c0a6899881a702e425880b6817b024412480bd009a12c405c80c98192)))) (q (q (ReplayFast.packedGroup 5 0x32c483890b002e006c6588251004e018412d807680570f74013c25104ee0212005c03f024a0b4c124800b1fa201440268027032a0b3c3b68046804f01340058051004e092401282cf008e011408a82cb009601144a893ed09f9002e005809101961f7a005c027049200943ef878501be155c9b08dfb008a01240d2804b0da6002a013c03f05a60924012805d0a82117c026802b00be022404782cf0fbe011c13d8dfb022a009c02885d7032a3342013c027019500ae124802500ba1504020802f08be05bc08c8051074a46ac3fd800702190086010803f009e016412b802a80270a140094035850a00d2014c0c10051000600080da810f0a140f74085835600a2004c28500110206040802881070a1407c407f800209c203ec285074d01e614280c280ef0a1403e40758002085a038d179005101be000881480d714fc0144069850a027a033c285010d0196142807880c7000470040618bfa00a202ec0011f41016e0008fac80b300047db405584d200a2029c0011f9d01460008f96809f00047dc404d80023ca2025c0011f3d011e0008f90808b00047ca4041800239e201fc0011f2500f60008ee2807700047cc403180023cca016c0011f3500760008f9c80270364010400f864e0062006c3230031000e0008221018a0d147d2829b2389000600c82490002000c141800d049a001602382928007000400282d480030b4c006800304920004009825f0f3a1dd401f854b0b9e39da000c2d300060924007801304be1e743ba87950f52152c0008319064e0034008825107ba24443e4845f08fa1f7c0bd8785084200748c7845f050a09241938323068a3e0403683250a7e124c14b820d12a100768c782b48027000c000831906460924002800d1d96412c01882150f3a1d9c3ef82d31eea41cc008817b04a224440b78139032a04b2007c249003a000e1698001001a057c22c879d0eea003c009802d007a25a41ff809b0002003473a8e71000608d43e4402d8026003c006800102be11643cb87450f2a1efc2a48319049200147378e9d022a00447648065005a3b1c74682510c1e094c13d803b1d8616cc32185870ab2145c12182bb050a0d543dc403b9d922c4437d8ec0805b000400680131cde01940028e9d0a9200ea009c00f001a00041938013002200b40bd938100fe02943e4845f0f0a03c41fb402d801a004c000815f08b21e743ba8549231e004c3e4845f064e003c006800102be11643ce877519de05ec4d987850812092400882510f2e1d142a48319068a01041298243050a0f74210841d01aa162c0d387b90a7e02ac0164041801a0ad4210828c807b1e743ba840912d1) (q (ReplayFast.packedGroup 4 0x1cc124825d076a00849bc8121003a011c00982d721ee0ae403d8ab30f821d14080858a80270c2c009402180060c2c00f8019004e095a00fc003002e0c2c00c825700e6007c033806502e21a5c018401f8616002c10e805d009a1a5c0b88ab900ae0404088401780060c2c124801704ba002c010801900e200a41da81bd017e0aac1e8802b02a2007c559402b8032009e0a481a08043000c185800b002e0924012805d00d60ed400c869700e200a40de82f5067201cc1eb83d100a200ec08b9337007a03fc4218847044a1d8c3d4884d005a1f540bf885b2455005e0018249002e00640388029017e01fc1eb817104661a5c01081d108e2014a010c0030616006e0058019049219ac32b808504f5005e001830b0016013400b801900e20744037808108e2037c028401784920094001830b00160174026806b0cd6006403881bd017e0bd432b86690c1a05c434b8061010a00e455c80cd04fa0d5444a40038492000c010400b849e0062001c2d30492002c00b82cf0fbe09ec59f8fd11bf6008c0bd80030f0a006c2878c4500c60efc36e80328037064c49980328007092400581d90106000c0358950802f092416787df001619ac32b827b0032005c6fd802b011e068403c810300aa112c0d24017849237ec13d86570cd6002c1d58d6b08f6) (ReplayFast.packedGroup 3 0x2c00780430006006491e81a10dfe052400a806c8017003400182490016003c16a864115b209ec1c1820900be1bfc01b870d1529003e00682570031002e001800d0492003c005827b002e017c044808f05aa37ec085870d00f9005e0068257001a002c00780871562048c1ee400f8036003600680038006092400b801d04ba003c0058663237e0254141401d803a002c124827b000637ec16a8661003219449df81a101121c3404282bf00f900760078002802f000c12482830cc62cfa009c0670109000e001830b002e007c009806700ca0c4403482d121ee01da009c00300ba007c34b80170616002c10e801904ae))) (q (ReplayFast.packedGroup 2 0x6412680050016000c2a78019049a1664000824904f60f5416a800d0c8200940208051009a46642a384d1005a001c1ff80e08003000c005824904f60f54027805b007e153c00c824d0002003616a80750c82004a000c0010045002e00880038006002c006917080170054007800b00060ca43318092802b) (q (ReplayFast.packedGroup 1 0x153c05383d5049248f43ef838104f61bf407a81cb039e117c32b8061233200d407780751a16121428d80630012187430d400180060f6c124800b0fbe) (ReplayFast.packedGroup 0 0x60f6c00180190b320004005917127ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34477 : (runProg 6 (evenMask 217) (s34477,get4 s34477 0) p34477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h44 h48 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7491 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z4835,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1931,(R Z5622 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2849 127),(R Z6500 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z3976 u76 76),(R Z7728 u94 94),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4959 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u122 Z2179 122),Z5817,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3056 127),(R Z6762 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4182,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1388,Z5094,Z1388,Z1388⟩,⟨(R Z2399 u102 102),Z6078,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3250 127),(R Z6971 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4546,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5279 u20 20) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2658,Z6246,Z2658,Z2658⟩,⟨Z3452,Z7150,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7525 u88 88),(R u65 Z29 65)⟩,⟨Z935,(R Z4871 u102 102),Z935,Z935⟩,⟨(R u104 Z2004 104),(R Z5677 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2888 104),Z6564,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z225 65),Z4042,Z7794,(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R Z4995 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2245 44),Z5954,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u122 Z3108 122),Z6814,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4242 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1429,Z5146,Z1429,Z1429⟩,⟨(R u113 Z2526 113),Z6118,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7014,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,Z4652,Z691,Z691⟩,⟨(R Z1734 u36 36),(R Z5312 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2687 100),(R Z6294 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3498,(R (R Z7212 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R Z7562 u88 88),(R u65 Z62 65)⟩,⟨Z967,Z4901,Z967,Z967⟩,⟨Z2105,(R Z5723 u102 102),Z2105,Z2105⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6624,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4078 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1265 90),(R (R Z5023 u76 76) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2327,Z5990,Z2327,Z2327⟩,⟨(R u127 Z3163 127),Z6839,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4368,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1471,Z5186,Z1471,Z1471⟩,⟨(R u49 Z2542 49),Z6162,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z7086 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R Z4738 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),Z5463,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2738 113),(R Z6364 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3555,(R (R Z7244 u82 82) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,Z7658,(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R (R Z4924 u20 20) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2137 44),(R Z5789 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z6720 u94 94),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4116 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1351,(R Z5046 u76 76),Z1351,Z1351⟩,⟨(R u48 Z2360 48),(R Z6034 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u122 Z3208 122),Z6898,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4496,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5246 u20 20),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),(R Z6202 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7119 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),(R Z4772 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1873,Z5507,Z1873,Z1873⟩,⟨(R u86 Z2788 86),Z6428,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3613,(R Z7290 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3671,(R Z7502 u88 88),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4840 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,Z5632,Z1941,Z1941⟩,⟨Z2859,(R Z6524 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u100 Z177 100),(R Z3984 u20 20),Z7744,(R u100 Z177 100)⟩,⟨Z1133,(R Z4965 u76 76),Z1133,Z1133⟩,⟨(R Z2184 u108 108),Z5841,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6794 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4194 u20 20),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1393,Z5101,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6090,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z6978,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4552,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1657 u88 88),(R (R Z5284 u20 20) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6254,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3458,Z7170,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7531 u88 88),(R u65 Z34 65)⟩,⟨Z949,Z4877,Z949,Z949⟩,⟨Z2029,Z5692,Z2029,Z2029⟩,⟨(R u104 Z2899 104),Z6580,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4050 u76 76),Z7837,(R u65 Z233 65)⟩,⟨Z1192,(R Z5000 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2252 44),(R Z5962 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3122 u108 108),Z6820,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4318,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1438,(R Z5159 u102 102),Z1438,Z1438⟩,⟨(R u113 Z2530 113),(R Z6128 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7039 u82 82) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z695,Z4686,Z695,Z695⟩,⟨(R u100 Z1752 100),Z5440,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2691,Z6316,Z2691,Z2691⟩,⟨Z3517,(R Z7219 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,Z7594,(R u65 Z68 65)⟩,⟨Z1006,(R Z4908 u76 76),Z1006,Z1006⟩,⟨Z2112,Z5732,Z2112,Z2112⟩,⟨(R u113 Z2956 113),Z6664,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4087 u76 76) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1280,(R (R Z5028 u76 76) u102 102),Z1280,Z1280⟩,⟨Z2344,Z5998,Z2344,Z2344⟩,⟨Z3175,Z6845,Z3175,Z3175⟩⟩,⟨⟨(R u90 Z495 90),Z4428,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1494 u94 94),(R Z5210 u20 20),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6174 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R Z7092 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4743 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5480 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2745 113),(R Z6372 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,(R Z7249 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,Z7682,(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),(R (R Z4929 u20 20) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2143,(R Z5799 u102 102),Z2143,Z2143⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z6734 u88 88),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4124 u20 20),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1362,(R Z5055 u76 76),Z1362,Z1362⟩,⟨(R u48 Z2364 48),Z6042,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u122 Z3215 122),(R Z6907 u82 82),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u44 Z569 44),Z4510,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5256 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R Z6218 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z7125 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z758,(R Z4781 u20 20),Z758,Z758⟩,⟨Z1896,Z5591,Z1896,Z1896⟩,⟨(R Z2800 u102 102),Z6454,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3617,(R Z7310 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7509 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4852,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1946 u40 40),Z5652,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2877,Z6540,Z2877,Z2877⟩⟩,⟨⟨(R u100 Z186 100),Z4002,Z7757,(R u100 Z186 100)⟩,⟨Z1153,(R Z4983 u76 76),Z1153,Z1153⟩,⟨Z2229,Z5854,Z2229,Z2229⟩,⟨Z3080,(R Z6798 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z400 u88 88),(R Z4206 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1404,Z5127,Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R Z6102 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z6989 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4610 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5295 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2679 100),Z6264,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3465,(R (R Z7202 u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R Z7537 u88 88),(R u1 Z38 1)⟩,⟨Z953,Z4886,Z953,Z953⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5705,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u49 Z2926 49),Z6592,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z249,(R (R Z4055 u20 20) u76 76),Z249,Z249⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5005 u76 76),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5970,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u63 Z3128 63),Z6826,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R Z4334 u102 102),Z459,Z459⟩,⟨Z1454,(R Z5164 u102 102),Z1454,Z1454⟩,⟨(R u113 Z2534 113),Z6136,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7047 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z712,Z4708,Z712,Z712⟩,⟨Z1783,Z5447,Z1783,Z1783⟩,⟨Z2700,Z6328,Z2700,Z2700⟩,⟨Z3524,(R Z7230 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R Z7639 u94 94),(R u1 Z89 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4913 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2122,Z5740,Z2122,Z2122⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6692,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4095 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5036 u76 76),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u48 Z2349 48),Z6014,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3192,Z6860,Z3192,Z3192⟩⟩,⟨⟨(R Z507 u76 76),Z4464,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1499,(R Z5219 u20 20),Z1499,Z1499⟩,⟨(R u113 Z2570 113),(R Z6184 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z7108,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R Z4748 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5491,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2764,(R Z6388 u88 88),Z2764,Z2764⟩,⟨Z3579,(R Z7255 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R Z7694 u94 94),Z139⟩,⟨Z1063,(R (R Z4934 u20 20) u76 76),Z1063,Z1063⟩,⟨(R u44 Z2151 44),(R Z5804 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3024 63),Z6740,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,Z4142,Z349,Z349⟩,⟨Z1367,(R Z5062 u20 20),Z1367,Z1367⟩,⟨Z2368,Z6054,Z2368,Z2368⟩,⟨(R u63 Z3232 63),(R Z6914 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4520 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5261 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6226 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z7133,Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4802,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1917,Z5601,Z1917,Z1917⟩,⟨(R u63 Z2815 63),Z6472,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,Z7333,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,(R (R Z7518 u88 88) u94 94),(R u65 Z24 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4858,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1989,Z5661,Z1989,Z1989⟩,⟨(R Z2883 u40 40),Z6556,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z4020,Z7772,(R u1 Z201 1)⟩,⟨Z1168,(R Z4989 u76 76),Z1168,Z1168⟩,⟨(R Z2238 u108 108),Z5862,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3093 u58 58),(R Z6804 u88 88),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4218 u20 20) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1422 90),Z5136,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2518 49),Z6110,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),Z6998,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z683,Z4644,Z683,Z683⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5302 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2683 100),Z6280,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3491,(R (R Z7206 u82 82) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R Z7553 u88 88),(R u1 Z42 1)⟩,⟨Z963,Z4892,Z963,Z963⟩,⟨Z2086,(R Z5718 u102 102),Z2086,Z2086⟩,⟨(R u49 Z2932 49),Z6614,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4070 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1259 u26 26),(R Z5010 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2317 u47 47),Z5978,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3152 127),(R Z6831 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4360,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1465,Z5178,Z1465,Z1465⟩,⟨(R u113 Z2538 113),Z6148,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),Z7080,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4732,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1789 u36 36),(R Z5455 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6354 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3546,(R Z7236 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,Z7646,(R u1 Z101 1)⟩,⟨Z1023,(R Z4918 u76 76),Z1023,Z1023⟩,⟨Z2133,Z5746,Z2133,Z2133⟩,⟨(R u122 Z3002 122),Z6704,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4104 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1343,(R Z5041 u76 76),Z1343,Z1343⟩,⟨Z2356,Z6022,Z2356,Z2356⟩,⟨(R Z3200 u58 58),Z6881,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z524 15),Z4472,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,(R Z5236 u20 20),Z1516,Z1516⟩,⟨Z2594,(R Z6194 u82 82),Z2594,Z2594⟩,⟨Z3359,Z7114,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1860 100),Z5496,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2775 u22 22),Z6414,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3593,(R Z7269 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3884,(R Z7708 u94 94),(R Z162 u20 20)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4954 u76 76),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2169,(R Z5810 u102 102),Z2169,Z2169⟩,⟨(R u127 Z3045 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z365,(R Z4156 u102 102),Z365,Z365⟩,⟨Z1376,(R Z5071 u20 20),Z1376,Z1376⟩,⟨Z2393,Z6066,Z2393,Z2393⟩,⟨(R u63 Z3241 63),(R Z6951 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4532,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1621,(R Z5266 u20 20),Z1621,Z1621⟩,⟨(R u113 Z2636 113),(R Z6238 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,Z7142,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),Z4811,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),Z5606,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z6486,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3639,(R Z7401 u88 88),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z7498 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z4836,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1932,(R Z5623 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2850 127),(R Z6512 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3978,(R Z7730 u94 94),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z4960 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2180,Z5826,Z2180,Z2180⟩,⟨(R u127 Z3057 127),Z6767,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4184,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1389,Z5095,Z1389,Z1389⟩,⟨(R (R Z2400 u102 102) u112 112),Z6080,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3251 127),Z6972,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4548,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5280 u20 20) u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2668 u36 36),Z6248,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3454,Z7161,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7527 u88 88),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z4873 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2006 104),(R Z5678 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2891 104),Z6570,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z226 65),Z4044,Z7812,(R u65 Z226 65)⟩,⟨Z1181,(R Z4996 u76 76),Z1181,Z1181⟩,⟨(R u44 Z2246 44),Z5956,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u122 Z3110 122),Z6816,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4246 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1431 90),Z5147,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2527 113),Z6122,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7031,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z692,Z4662,Z692,Z692⟩,⟨(R Z1735 u36 36),Z5431,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2688,Z6310,Z2688,Z2688⟩,⟨Z3500,(R (R Z7213 u82 82) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R Z7564 u88 88),(R u65 Z63 65)⟩,⟨Z969,Z4903,Z969,Z969⟩,⟨Z2107,(R Z5724 u102 102),Z2107,Z2107⟩,⟨(R u113 Z2952 113),Z6658,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z284,(R Z4080 u76 76),Z284,Z284⟩,⟨(R u90 Z1267 90),(R (R Z5024 u76 76) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2329,Z5992,Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z6840,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4422,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1490,Z5190,Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z6164,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R Z7087 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R Z4739 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1800 100),(R Z5474 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),(R Z6366 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3557,(R (R Z7245 u82 82) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7663,(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),(R (R Z4925 u20 20) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2138 44),(R Z5790 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6727,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4118 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,(R Z5049 u76 76),Z1355,Z1355⟩,⟨(R u48 Z2361 48),(R Z6036 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u122 Z3209 122),(R (R Z6903 u82 82) u88 88),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4502,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,(R Z5247 u20 20),Z1553,Z1553⟩,⟨(R u49 Z2606 49),(R Z6204 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3392,(R Z7120 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),(R Z4773 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1874,Z5508,Z1874,Z1874⟩,⟨(R u86 Z2792 86),Z6436,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3614,(R Z7307 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7503 u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4843,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,Z5636,Z1942,Z1942⟩,⟨Z2860,Z6534,Z2860,Z2860⟩⟩,⟨⟨Z179,Z3990,Z7745,Z179⟩,⟨Z1136,(R Z4979 u76 76),Z1136,Z1136⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,⟨Z3068,(R (R Z6795 u88 88) u94 94),Z3068,Z3068⟩⟩,⟨⟨Z390,(R Z4196 u20 20),Z390,Z390⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6092,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3255 127),Z6980,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4593 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,(R Z5290 u20 20),Z1659,Z1659⟩,⟨(R (R Z2672 u20 20) u36 36),Z6256,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3460,(R (R Z7174 u82 82) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7533 u88 88),Z35⟩,⟨Z950,Z4881,Z950,Z950⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5693,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 Z2902 104),Z6586,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4051 u76 76),Z7840,(R u65 Z237 65)⟩,⟨Z1202,(R Z5001 u76 76),Z1202,Z1202⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z5964 u82 82),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3124,Z6821,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4322,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1445 u76 76),(R Z5160 u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2531 113),Z6130,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z7041 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,Z4688,Z702,Z702⟩,⟨(R u100 Z1753 100),Z5441,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2692 100),Z6318,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3519,(R (R Z7227 u82 82) u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7595,(R u65 Z70 65)⟩,⟨Z1016,(R Z4909 u76 76),Z1016,Z1016⟩,⟨Z2113,Z5735,Z2113,Z2113⟩,⟨(R u113 Z2958 113),Z6666,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4088 u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1287,(R Z5030 u76 76),Z1287,Z1287⟩,⟨Z2345,Z6000,Z2345,Z2345⟩,⟨Z3177,Z6846,Z3177,Z3177⟩⟩,⟨⟨(R u90 Z502 90),(R Z4434 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1495 u94 94),(R Z5211 u20 20),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2551 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R Z7093 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),(R Z4744 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1847 100),Z5481,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2750,(R Z6378 u88 88),Z2750,Z2750⟩,⟨Z3572,(R Z7251 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,Z7683,(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R (R Z4930 u20 20) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2145,(R Z5800 u102 102),Z2145,Z2145⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6736,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,(R Z5056 u76 76),Z1363,Z1363⟩,⟨Z2365,(R Z6046 u88 88),Z2365,Z2365⟩,⟨Z3217,(R Z6909 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z573,Z4512,Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5257 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6220 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3399,(R Z7126 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),(R Z4782 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,Z5596,Z1897,Z1897⟩,⟨Z2806,Z6456,Z2806,Z2806⟩,⟨Z3618,(R Z7311 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R Z7510 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4853,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1948 u40 40),(R Z5654 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2880 u40 40),Z6546,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z188 u76 76),Z4004,Z7763,(R Z188 u76 76)⟩,⟨Z1154,(R Z4984 u76 76),Z1154,Z1154⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨(R u44 Z3081 44),(R Z6800 u88 88),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨Z406,(R Z4208 u20 20),Z406,Z406⟩,⟨Z1413,(R Z5129 u102 102),Z1413,Z1413⟩,⟨(R u49 Z2512 49),(R Z6104 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3259 127),(R Z6990 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R Z4616 u102 102),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5296 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,Z6270,Z2680,Z2680⟩,⟨Z3467,(R (R Z7203 u82 82) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R Z7542 u88 88),(R u1 Z39 1)⟩,⟨Z960,Z4887,Z960,Z960⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5706,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u49 Z2927 49),Z6594,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z251,(R (R Z4056 u20 20) u76 76),Z251,Z251⟩,⟨Z1235,(R Z5006 u76 76),Z1235,Z1235⟩,⟨Z2295,Z5972,Z2295,Z2295⟩,⟨(R u63 Z3136 63),Z6827,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z460,Z4342,Z460,Z460⟩,⟨Z1455,Z5173,Z1455,Z1455⟩,⟨(R u113 Z2535 113),Z6138,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z7050 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z715,Z4722,Z715,Z715⟩,⟨(R Z1786 u36 36),Z5448,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),Z6336,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7232 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7640 u94 94),(R u1 Z90 1)⟩,⟨(R Z1020 u82 82),(R Z4914 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2125,Z5741,Z2125,Z2125⟩,⟨(R u122 Z2997 122),Z6693,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4096 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5037 u76 76),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R u48 Z2350 48),Z6016,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3197,Z6870,Z3197,Z3197⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1503,(R Z5220 u20 20),Z1503,Z1503⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6186 u82 82),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3353,Z7109,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),(R Z4749 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1854 100),Z5492,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2767,(R Z6390 u88 88),Z2767,Z2767⟩,⟨Z3581,(R Z7262 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R Z7695 u94 94),Z141⟩,⟨Z1064,(R (R Z4935 u20 20) u76 76),Z1064,Z1064⟩,⟨Z2154,(R Z5805 u102 102),Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6742,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨Z1369,(R (R Z5064 u20 20) u102 102),Z1369,Z1369⟩,⟨Z2380,Z6056,Z2380,Z2380⟩,⟨(R u63 Z3234 63),(R Z6947 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4524,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5262 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6228 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z7134,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),(R Z4804 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1918 u102 102),Z5602,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),Z6478,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,(R Z7349 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R (R Z7519 u88 88) u94 94),(R u65 Z25 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4868 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5662,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R Z2884 u40 40),Z6558,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z4028,Z7773,(R u1 Z211 1)⟩,⟨(R Z1176 u88 88),(R Z4990 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2240 u108 108),Z5868,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3099 122),Z6806,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4228 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1424 90),(R Z5139 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2522 49),Z6112,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),Z6999,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,Z4646,Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5305 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,Z6282,Z2684,Z2684⟩,⟨Z3493,(R (R Z7207 u82 82) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R Z7554 u88 88),(R u1 Z43 1)⟩,⟨Z964,Z4893,Z964,Z964⟩,⟨Z2087,(R Z5719 u102 102),Z2087,Z2087⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6616,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4072 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1260 u26 26),(R Z5011 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2318 u47 47),Z5982,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3153 127),(R Z6835 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z481,Z4362,Z481,Z481⟩,⟨Z1468,Z5181,Z1468,Z1468⟩,⟨(R u113 Z2539 113),Z6156,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3297 127),(R Z7083 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4733 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1796 100),Z5457,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),(R (R Z6358 u88 88) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3547,(R (R Z7238 u82 82) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,Z7648,(R u1 Z103 1)⟩,⟨Z1037,(R Z4919 u76 76),Z1037,Z1037⟩,⟨Z2134,Z5750,Z2134,Z2134⟩,⟨(R u122 Z3003 122),Z6713,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4110 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1345,(R Z5042 u76 76),Z1345,Z1345⟩,⟨Z2357,Z6024,Z2357,Z2357⟩,⟨Z3201,(R Z6887 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),(R Z4478 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5238 u20 20) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),(R Z6196 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3373,Z7115,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),(R Z4759 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5497,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2776 u22 22),Z6416,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3595,(R Z7270 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3885,(R Z7710 u94 94),(R Z163 u36 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z4955 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R u122 Z2170 122),(R Z5814 u102 102),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3049 127),(R Z6752 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z374,Z4158,Z374,Z374⟩,⟨Z1381,(R Z5072 u20 20),Z1381,Z1381⟩,⟨(R (R Z2395 u102 102) u112 112),Z6068,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6955 u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4536,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,(R Z5267 u20 20),Z1629,Z1629⟩,⟨Z2645,(R Z6240 u88 88),Z2645,Z2645⟩,⟨Z3437,Z7143,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4827,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1923,Z5607,Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z6494 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3641,(R Z7412 u94 94),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R Z7499 u88 88),(R u1 Z8 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4837,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1933,(R Z5624 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2852 127),(R Z6518 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z173,Z3980,Z7737,Z173⟩,⟨Z1129,(R Z4963 u76 76),Z1129,Z1129⟩,⟨(R u122 Z2181 122),Z5838,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3061 127),Z6781,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4186,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1390,Z5099,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6086,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z6974,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4550,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1655 u94 94),(R (R Z5282 u20 20) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2669 u20 20),(R Z6250 u94 94),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3455,Z7167,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7528 u88 88),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z4874 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2007 104),(R Z5679 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2896,Z6572,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z227 65),Z4046,Z7813,(R u65 Z227 65)⟩,⟨Z1190,(R Z4997 u76 76),Z1190,Z1190⟩,⟨(R u48 (R u44 Z2248 44) 48),Z5958,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u122 Z3112 122),(R Z6818 u94 94),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4248 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1433 90),(R Z5157 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2528 113),Z6124,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z7032,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,Z4666,Z693,Z693⟩,⟨(R Z1736 u36 36),Z5432,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2689 100),Z6312,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3501,(R (R Z7216 u82 82) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R Z7584 u94 94),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z4904 u20 20) u76 76),Z1004,Z1004⟩,⟨Z2108,Z5730,Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6660,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4085 u76 76) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1268 90),(R (R Z5026 u76 76) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2342,Z5994,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6842,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4424,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1491,Z5191,Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z6170 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R Z7089 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R Z4740 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1801 100),(R Z5478 u102 102),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2743 113),(R Z6368 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,(R (R Z7246 u82 82) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,Z7665,(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),(R (R Z4926 u20 20) u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2140 44),(R Z5796 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 Z3008 122),Z6728,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4120 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1356,(R Z5050 u76 76),Z1356,Z1356⟩,⟨(R u48 Z2362 48),Z6038,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3211,(R Z6904 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),Z4506,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5249 u20 20) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2608 49),(R Z6210 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3393,(R Z7122 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4775 u20 20) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1875,Z5587,Z1875,Z1875⟩,⟨(R u86 Z2794 86),Z6438,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3615,(R Z7308 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7504 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4847,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,Z5637,Z1943,Z1943⟩,⟨Z2870,Z6536,Z2870,Z2870⟩⟩,⟨⟨(R u100 Z180 100),Z3992,Z7746,(R u100 Z180 100)⟩,⟨Z1141,(R Z4980 u76 76),Z1141,Z1141⟩,⟨(R u44 Z2191 44),Z5850,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3071,(R Z6796 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u104 Z392 104),(R Z4202 u20 20),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1400,(R Z5118 u102 102),Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z6094,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6982 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4594 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5292 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6260,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3463,(R Z7176 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7535 u88 88),(R u1 Z36 1)⟩,⟨Z951,Z4882,Z951,Z951⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5696,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2907 u88 88),Z6588,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4052 u76 76),Z7849,(R u65 Z239 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5003 u76 76) u102 102),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5966,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 Z3125 63),Z6823,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4326,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z5162 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6132,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7042 u82 82) u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z706,Z4692,Z706,Z706⟩,⟨(R Z1763 u102 102),Z5443,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2693 100),Z6320,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3521,(R Z7228 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3813,Z7630,(R Z87 u82 82)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4910 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2115,Z5736,Z2115,Z2115⟩,⟨(R u122 Z2992 122),Z6668,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z300,(R Z4092 u76 76),Z300,Z300⟩,⟨(R u90 Z1317 90),(R Z5034 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2347,Z6006,Z2347,Z2347⟩,⟨Z3185,Z6853,Z3185,Z3185⟩⟩,⟨⟨(R u90 Z504 90),Z4458,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1496 u94 94),(R (R Z5213 u20 20) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2568 113),(R (R Z6180 u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,Z7097,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R Z4745 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1848 100),Z5486,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2753,(R Z6380 u88 88),Z2753,Z2753⟩,⟨Z3575,(R Z7253 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R Z7689 u94 94),(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),(R (R Z4931 u20 20) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2147 44),(R Z5801 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 Z3012 122),(R Z6737 u94 94),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R Z5058 u20 20),Z1364,Z1364⟩,⟨Z2366,Z6050,Z2366,Z2366⟩,⟨(R u122 Z3220 122),(R Z6911 u82 82),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z579,(R Z4518 u102 102),Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5259 u20 20) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6222 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,Z7128,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),(R Z4783 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5599 u102 102),Z1911,Z1911⟩,⟨(R u63 Z2811 63),Z6458,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3619,(R Z7318 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R (R Z7512 u88 88) u94 94),(R u65 Z22 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4856,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1950 u40 40),Z5656,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2881,Z6548,Z2881,Z2881⟩⟩,⟨⟨Z194,Z4006,Z7764,Z194⟩,⟨Z1155,(R Z4986 u76 76),Z1155,Z1155⟩,⟨(R Z2236 u108 108),Z5856,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3088 44),(R Z6802 u88 88),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4210 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5131,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),Z6106,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z6993,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4620 u102 102),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5297 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2681 100),Z6272,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3488,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7543 u88 88),(R u1 Z40 1)⟩,⟨Z961,Z4889,Z961,Z961⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6596,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z262,(R Z4062 u76 76),Z262,Z262⟩,⟨Z1248,(R Z5007 u76 76),Z1248,Z1248⟩,⟨Z2300,(R Z5974 u88 88),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6829 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z470,Z4350,Z470,Z470⟩,⟨Z1456,Z5176,Z1456,Z1456⟩,⟨(R u113 Z2536 113),Z6140,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z7051 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4728,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1787 u36 36),Z5452,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),Z6338,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,(R Z7234 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7643,(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),(R Z4915 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2130,Z5742,Z2130,Z2130⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6696,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4098 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5039 u76 76),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u48 Z2351 48),Z6018,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3198 u58 58),Z6878,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z518 15),Z4468,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z5221 u20 20),Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R Z6188 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3355,Z7110,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z747 79),(R Z4750 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5493,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2770,Z6410,Z2770,Z2770⟩,⟨Z3589,(R Z7266 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z146,Z3882,(R Z7701 u94 94),Z146⟩,⟨Z1075,(R (R Z4936 u20 20) u76 76),Z1075,Z1075⟩,⟨Z2167,(R Z5806 u102 102),Z2167,Z2167⟩,⟨(R u63 Z3031 63),Z6744,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z356,Z4148,Z356,Z356⟩,⟨Z1371,(R Z5066 u20 20),Z1371,Z1371⟩,⟨Z2381,Z6062,Z2381,Z2381⟩,⟨(R u63 Z3237 63),(R Z6949 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z586,Z4527,Z586,Z586⟩,⟨Z1606,(R Z5263 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6234,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z7135,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z764 15),Z4806,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1919 u102 102),Z5603,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),Z6482,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3635,Z7359,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,(R Z7522 u88 88),(R u65 Z27 65)⟩,⟨Z917,(R Z4869 u102 102),Z917,Z917⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5673 u102 102),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R Z2885 u40 40),Z6560,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4032,Z7791,(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R Z4991 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,Z5890,Z2241,Z2241⟩,⟨(R u122 Z3101 122),Z6808,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4232 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,Z5141,Z1425,Z1425⟩,⟨(R u49 Z2524 49),(R Z6114 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z7006,Z3264,Z3264⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨Z1712,(R Z5306 u20 20),Z1712,Z1712⟩,⟨(R u100 Z2685 100),Z6286,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3495,(R (R Z7209 u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R Z7555 u88 88),(R u1 Z44 1)⟩,⟨Z965,Z4896,Z965,Z965⟩,⟨Z2095,(R Z5720 u102 102),Z2095,Z2095⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6618,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z275,(R Z4074 u76 76),Z275,Z275⟩,⟨(R u90 Z1262 90),(R (R Z5021 u76 76) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2319 u47 47),Z5984,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3154 127),(R Z6836 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4364,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1469,Z5184,Z1469,Z1469⟩,⟨(R u113 Z2540 113),Z6158,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R (R Z7084 u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4734 u20 20) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1797 100),Z5458,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2732 113),(R Z6361 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3551,(R (R Z7239 u82 82) u94 94),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,Z7649,(R u1 Z104 1)⟩,⟨(R Z1044 u22 22),(R Z4920 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2135,Z5751,Z2135,Z2135⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6717 u88 88),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4112 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1349,(R Z5044 u76 76),Z1349,Z1349⟩,⟨Z2358,Z6030,Z2358,Z2358⟩,⟨(R Z3202 u58 58),Z6889,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4480 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5240 u20 20),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2596 49),(R Z6198 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,Z7116,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),Z4766,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5502,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2778 u22 22),Z6418,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3596,(R Z7287 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3886,(R Z7720 u94 94),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z4957 u76 76) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2171,(R Z5815 u102 102),Z2171,Z2171⟩,⟨(R u127 Z3050 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4172,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1382,Z5090,Z1382,Z1382⟩,⟨(R (R Z2396 u102 102) u112 112),Z6070,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),(R Z6956 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4542,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1630,(R (R Z5277 u20 20) u102 102),Z1630,Z1630⟩,⟨Z2647,Z6242,Z2647,Z2647⟩,⟨Z3446,Z7148,Z3446,Z3446⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4829 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1929,(R Z5618 u102 102),Z1929,Z1929⟩,⟨(R u127 Z2846 127),(R Z6496 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,(R Z7440 u94 94),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R (R Z7501 u88 88) u94 94),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4838,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,Z5630,Z1934,Z1934⟩,⟨Z2855,(R Z6522 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u100 Z174 100),(R Z3982 u20 20),Z7738,(R u100 Z174 100)⟩,⟨Z1130,(R Z4964 u76 76),Z1130,Z1130⟩,⟨(R u122 Z2182 122),Z5840,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3062 127),Z6789,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z380,Z4188,Z380,Z380⟩,⟨Z1392,Z5100,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6088,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z6976,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4551,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5283 u20 20) u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6252 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3456,Z7168,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7529 u88 88),(R u65 Z32 65)⟩,⟨Z948,(R Z4875 u102 102),Z948,Z948⟩,⟨(R u104 Z2009 104),Z5682,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),Z6578,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z232 65),Z4048,Z7815,(R u65 Z232 65)⟩,⟨Z1191,(R Z4999 u76 76),Z1191,Z1191⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5960,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3115,Z6819,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z447 65),(R Z4250 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1435 90),(R Z5158 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2529 113),(R Z6126 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z7034,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,Z4668,Z694,Z694⟩,⟨Z1737,Z5436,Z1737,Z1737⟩,⟨(R u100 Z2690 100),Z6314,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3505,(R Z7217 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,Z7593,(R u65 Z66 65)⟩,⟨Z1005,(R Z4906 u76 76),Z1005,Z1005⟩,⟨Z2110,Z5731,Z2110,Z2110⟩,⟨(R u113 Z2955 113),Z6662,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4086 u76 76) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1277,(R (R Z5027 u76 76) u102 102),Z1277,Z1277⟩,⟨Z2343,Z5996,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6844,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z492,Z4426,Z492,Z492⟩,⟨Z1493,Z5192,Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R Z6172 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z7091 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4742 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,(R Z5479 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6370 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,(R Z7248 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,Z7676,(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z4928 u20 20) u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2141,(R Z5797 u102 102),Z2141,Z2141⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6731 u82 82),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4122 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,(R Z5054 u76 76),Z1357,Z1357⟩,⟨(R u48 Z2363 48),Z6040,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u122 Z3214 122),(R Z6905 u82 82),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4508,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5251 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6212 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7124 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),(R Z4777 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1885,(R Z5589 u102 102),Z1885,Z1885⟩,⟨(R u86 Z2797 86),Z6442,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3616,(R (R Z7309 u88 88) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R Z7508 u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4850 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,Z5650,Z1944,Z1944⟩,⟨Z2872,Z6538,Z2872,Z2872⟩⟩,⟨⟨(R u100 Z183 100),Z4000,Z7756,(R u100 Z183 100)⟩,⟨Z1142,(R (R Z4982 u76 76) u102 102),Z1142,Z1142⟩,⟨(R u44 Z2197 44),Z5852,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3079 44),(R Z6797 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4204 u20 20),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1401,Z5125,Z1401,Z1401⟩,⟨(R u49 Z2510 49),Z6096,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z6984 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4597 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5293 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6262,Z2678,Z2678⟩,⟨Z3464,(R (R Z7188 u82 82) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R Z7536 u88 88),(R u1 Z37 1)⟩,⟨Z952,Z4883,Z952,Z952⟩,⟨(R u104 Z2066 104),Z5700,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2912,Z6590,Z2912,Z2912⟩⟩,⟨⟨Z247,(R (R Z4053 u20 20) u76 76),Z247,Z247⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5004 u76 76),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u44 Z2258 44),Z5968,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3127 63),Z6825,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,Z4328,Z455,Z455⟩,⟨Z1452,(R Z5163 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6134,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R Z7043 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z708,Z4704,Z708,Z708⟩,⟨Z1765,(R Z5445 u102 102),Z1765,Z1765⟩,⟨Z2695,Z6326,Z2695,Z2695⟩,⟨Z3522,(R Z7229 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7633 u94 94),Z88⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4912 u76 76) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2116,Z5737,Z2116,Z2116⟩,⟨(R u122 Z2994 122),Z6690,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4093 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5035 u76 76),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨Z3186,Z6859,Z3186,Z3186⟩⟩,⟨⟨(R u90 Z505 90),Z4462,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1497 u94 94),(R Z5215 u20 20),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6182 u82 82),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3351,(R Z7107 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R Z4746 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5487,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2756,(R Z6386 u88 88),Z2756,Z2756⟩,⟨Z3578,(R Z7254 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7693 u94 94),(R u65 Z130 65)⟩,⟨(R u86 Z1059 86),(R (R Z4932 u20 20) u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2149 44),(R Z5802 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3018,Z6738,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),Z4140,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,(R Z5061 u20 20),Z1366,Z1366⟩,⟨Z2367,Z6052,Z2367,Z2367⟩,⟨(R Z3227 u94 94),(R Z6913 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4519 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5260 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6224 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3413,Z7129,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z761 15),Z4800,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,Z5600,Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6460,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,(R Z7321 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R (R Z7513 u88 88) u94 94),(R u65 Z23 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4857,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,⟨(R Z2882 u40 40),Z6554,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z4008,Z7766,(R u1 Z200 1)⟩,⟨Z1167,(R Z4988 u76 76),Z1167,Z1167⟩,⟨(R Z2237 u108 108),Z5860,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3091 44),(R Z6803 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4212 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1421 90),Z5135,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2515 49),Z6108,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6997,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z677,Z4628,Z677,Z677⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5301 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2682,Z6278,Z2682,Z2682⟩,⟨Z3489,(R (R Z7205 u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R Z7544 u88 88),(R u1 Z41 1)⟩,⟨Z962,Z4891,Z962,Z962⟩,⟨Z2084,(R Z5717 u102 102),Z2084,Z2084⟩,⟨(R u49 Z2930 49),Z6608,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4064 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1256 u26 26),(R Z5009 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2313,(R Z5976 u88 88),Z2313,Z2313⟩,⟨(R u127 Z3151 127),(R Z6830 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z472,Z4358,Z472,Z472⟩,⟨Z1464,Z5177,Z1464,Z1464⟩,⟨(R u113 Z2537 113),Z6146,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z7056,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,Z4730,Z719,Z719⟩,⟨(R Z1788 u36 36),Z5453,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6350 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R Z7235 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z7644,(R u1 Z92 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4916 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2131,Z5745,Z2131,Z2131⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6702,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4100 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1341,(R Z5040 u76 76),Z1341,Z1341⟩,⟨(R u48 Z2352 48),Z6020,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3199 u58 58),Z6879,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4470,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R Z5235 u20 20),Z1510,Z1510⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z6190 u82 82) u94 94),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3357,Z7112,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4751 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5494,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2774,Z6412,Z2774,Z2774⟩,⟨Z3591,(R Z7268 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z152,Z3883,(R Z7702 u94 94),Z152⟩,⟨(R u86 Z1112 86),(R Z4953 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u122 Z2168 122),(R Z5808 u102 102),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3037 63),Z6746,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z359,(R Z4154 u102 102),Z359,Z359⟩,⟨Z1375,(R Z5070 u20 20),Z1375,Z1375⟩,⟨Z2384,Z6064,Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z6950 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨Z1617,(R Z5265 u20 20),Z1617,Z1617⟩,⟨(R u113 Z2635 113),Z6236,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,Z7141,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4807,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1920 u102 102),Z5605,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z6484,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3637,(R (R Z7400 u88 88) u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,(R Z7523 u88 88),(R u65 Z28 65)⟩,⟨Z934,(R Z4870 u102 102),Z934,Z934⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5674 u102 102),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2886,Z6562,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z221 65),Z4040,Z7792,(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R (R Z4993 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z5942,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3106,Z6810,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z437 65),(R Z4234 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,Z5145,Z1427,Z1427⟩,⟨(R u113 Z2525 113),(R Z6116 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7012,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,Z4650,Z690,Z690⟩,⟨(R Z1733 u36 36),(R Z5310 u20 20),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2686,Z6288,Z2686,Z2686⟩,⟨Z3496,(R (R Z7211 u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R Z7561 u88 88),(R u1 Z45 1)⟩,⟨Z966,Z4897,Z966,Z966⟩,⟨Z2096,(R Z5722 u102 102),Z2096,Z2096⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6620,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4076 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1264 90),(R (R Z5022 u76 76) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2326,(R Z5986 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R Z6837 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4366,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1470,Z5185,Z1470,Z1470⟩,⟨Z2541,Z6160,Z2541,Z2541⟩,⟨(R Z3316 u112 112),(R Z7085 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4736 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1798 100),Z5462,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2733 113),(R Z6362 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,(R (R Z7242 u82 82) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,Z7650,(R u65 Z115 65)⟩,⟨(R Z1045 u22 22),(R (R Z4922 u20 20) u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2136,Z5752,Z2136,Z2136⟩,⟨(R u122 Z3005 122),Z6719,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4114 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1350,(R Z5045 u76 76),Z1350,Z1350⟩,⟨(R u48 Z2359 48),Z6032,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3203 u58 58),(R Z6890 u94 94),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),Z4484,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5245 u20 20),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),(R Z6200 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z7118 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R Z4769 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z5506,Z1871,Z1871⟩,⟨(R u86 Z2783 86),Z6426,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3602,(R Z7288 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3974 u76 76),(R Z7727 u94 94),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z4958 u76 76),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u122 Z2172 122),(R Z5816 u102 102),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3051 127),(R Z6754 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4178,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1383,Z5091,Z1383,Z1383⟩,⟨(R (R Z2398 u102 102) u112 112),Z6072,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),(R Z6957 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,Z4544,Z643,Z643⟩,⟨Z1631,(R (R Z5278 u20 20) u102 102),Z1631,Z1631⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨Z3451,Z7149,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z786 79),Z4831,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1930,(R Z5619 u102 102),Z1930,Z1930⟩,⟨(R u127 Z2847 127),(R Z6498 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,(R (R Z7490 u88 88) u94 94),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34477 ok34477)
