import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29565 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 9003056040948131495986) (lf 90117)) (node (lf 3020251149) (lf 6715389547731715719196) (lf 3020251149) (lf 3020251149)) (node (lf 133605361377491) (lf 105013292859412) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 76969572335628) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 864783491727163427) (lf 8560262131081817030716) (lf 1155085)) (node (lf 16443220147) (lf 8855401018067335692328) (lf 16443220147) (lf 16443220147)) (node (lf 67626072694859) (lf 127550328660004) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 882786895388934164) (lf 16846315739) (lf 16846315739))) (node (node (lf 1777825) (lf 1135014320964337722) (lf 9002956974950468698186) (lf 1777825)) (node (lf 16980091067) (lf 1008911876090232878) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 120959097602104) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 846770192460890148) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346513) (lf 94561087356944) (lf 4362346513) (lf 4362346513)) (node (lf 7047094341) (lf 9298167925027583557696) (lf 7047094341) (lf 7047094341)) (node (lf 1117024664621465828) (lf 1098989367538212938) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 91264834273318) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 105564055560256) (lf 972886377069330488) (lf 1335431)) (node (lf 59926403915789) (lf 9150404801462079504412) (lf 59926403915789) (lf 59926403915789)) (node (lf 5570600981) (lf 909808494965243924) (lf 5570600981) (lf 5570600981)) (node (lf 8121147447) (lf 972854491232010252) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 1008900885470511148) (lf 7969903274725300846660) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1080958476085477420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 105014501179430) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 846758101054357524) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 981897981551394894) (lf 1098997064119550032) (lf 1286173)) (node (lf 516151) (lf 1117024657037197358) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 909834883244310596) (lf 1990819) (lf 1990819)) (node (lf 3260685) (lf 7248216100) (lf 3260685) (lf 3260685))) (node (node (lf 1466531) (lf 123151745138704) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 8265123247394833252438) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 134148203872319) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 990883184735125542) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1613957) (lf 113260637044752) (lf 972892974139195448) (lf 1613957)) (node (lf 4362461225) (lf 9298140883638609985564) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215151126) (lf 1044957719029415956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122617) (lf 1044912086343876620) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161191059) (lf 113262784528430) (lf 990899677409542212) (lf 14161191059)) (node (lf 67624059232307) (lf 9150449846254446313516) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980386013) (lf 891817740988891178) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 9002902902068126203924) (lf 1007735) (lf 1007735))) (node (node (lf 103914386137229) (lf 1117012567442522202) (lf 990910672525819992) (lf 103914386137229)) (node (lf 581699) (lf 8043744286519220420662) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 107759388057668) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522847) (lf 108857020432420) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981128999074) (lf 927847081589604368) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535523139655) (lf 105014769737770) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 1098993765584724050) (lf 16175194347) (lf 16175194347)) (node (lf 3473751) (lf 882798992701292586) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384581) (lf 878301993364799516) (lf 7969876248729490063420) (lf 1384581)) (node (lf 11216124835160998084624) (lf 1134999473395974184) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 729175) (lf 108864469516324) (lf 729175) (lf 729175)) (node (lf 141303956185305) (lf 945837291111481364) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838921751) (lf 878307492667850806) (lf 9002956972751445442630) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 963870381587218478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106389051217826615441096736) (lf 97862910869554) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958111) (lf 972858890620960788) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 927827290380009488) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 9298276008120105762874) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1044943972181205062) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 990910671452045348) (lf 3162419) (lf 3162419))) (node (node (lf 1400875) (lf 1008926169741606928) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 891817738975625228) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541480) (lf 120953527591004) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342691) (lf 1044928579286925354) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 90119) (lf 3375485) (lf 1098981670956531768) (lf 90119)) (node (lf 59926403964965) (lf 819740897712652316) (lf 59926403964965) (lf 59926403964965)) (node (lf 981902380672499858) (lf 860280997248581652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131123) (lf 990868890009763852) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887652997285959254020) (lf 1080956277062172707) (lf 9003002003250161090620) (lf 9887652997285959254020)) (node (lf 16376103090) (lf 8855446054063609479208) (lf 16376103090) (lf 16376103090)) (node (lf 121510733439179) (lf 7248535588) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 945837291111645204) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 981891934036115520) (lf 990902975944425546) (lf 6107144219)) (node (lf 16980123837) (lf 1008919572671741998) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 134153237332024) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 990885382684229668) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329821) (lf 927836086473162768) (lf 12953329821) (lf 12953329821)) (node (lf 1477237858288402502) (lf 8043744299713359953998) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 1117024664621449384) (lf 122609640030288) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522881) (lf 8560136018197622521894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 92369915805712) (lf 1098987168514752568) (lf 1597579)) (node (lf 12617883818) (lf 7600923335263932383260) (lf 12617883818) (lf 12617883818)) (node (lf 6241853461) (lf 122605479264276) (lf 6241853461) (lf 6241853461)) (node (lf 16712130791) (lf 7305757406889440149516) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973581) (lf 1116987276527599660) (lf 972885277557784644) (lf 1140973581)) (node (lf 1107989974220161174) (lf 7600878308063751618604) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369947) (lf 1004421475300212774) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719037) (lf 882786896194338836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569869) (lf 1117005968225271886) (lf 127550597431376) (lf 51131384569869)) (node (lf 1564855) (lf 8264979114614571089974) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 107758515519556) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 972880879511109668) (lf 3490065) (lf 3490065))) (node (node (lf 10773348921001831055364) (lf 837769590141796368) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 8855446079352376918102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 972892974609006674) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457359) (lf 7748434245155675324458) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 119859854393360) (lf 1098993765584617528) (lf 1105927)) (node (lf 7583834159) (lf 9298239962830412316700) (lf 7583834159) (lf 7583834159)) (node (lf 119311441748119) (lf 1098959680724262932) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 9002956940865608237068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 123156241842222) (lf 1098986069003436100) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 9150512896649229615148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 972882534281707562) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 945837291111841812) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 1117015863829921888) (lf 1098997064119713880) (lf 8117288054694580748428)) (node (lf 1630403) (lf 7600923351756606799930) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1099000917779185732) (lf 7449927751) (lf 7449927751)) (node (lf 3260709) (lf 108858899480612) (lf 3260709) (lf 3260709))) (node (node (lf 2751782949) (lf 1080969471201902608) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465358) (lf 115461539487826) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1004423677678944344) (lf 16040911055) (lf 16040911055)) (node (lf 3490139) (lf 9002920928561263624234) (lf 3490139) (lf 3490139)))) (node (node (node (lf 5033271307) (lf 963877533110681628) (lf 891816085681651772) (lf 5033271307)) (node (lf 11289920813158002606098) (lf 9297978760649094119464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120901719) (lf 12818448420) (lf 8120901719) (lf 8120901719)) (node (lf 1121531563521933528) (lf 81371108507668) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1761431) (lf 1008913531129298998) (lf 9002983994349209714758) (lf 1761431)) (node (lf 68723839311931) (lf 1116992771199516718) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474265) (lf 990896933328093234) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067577) (lf 9003001981259928535060) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 1116978477548142608) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 9150512907644345892928) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274537) (lf 1099000917913403462) (lf 7047274537) (lf 7047274537)) (node (lf 3326259) (lf 1044956066809085988) (lf 3326259) (lf 3326259))) (node (node (lf 90068884532266470469812234) (lf 1080987063388209168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7584096337) (lf 945860934504169484) (lf 7584096337) (lf 7584096337)) (node (lf 17181843688) (lf 127556167499880) (lf 17181843688) (lf 17181843688)) (node (lf 3244397) (lf 882803388868755506) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 945863679390810168) (lf 77978150488493595035746308)) (node (lf 4094009381) (lf 963856087935991836) (lf 4094009381) (lf 4094009381)) (node (lf 6241853523) (lf 860290892853379092) (lf 6241853523) (lf 6241853523)) (node (lf 16712114419) (lf 6936741460621285212172) (lf 16712114419) (lf 16712114419))) (node (node (lf 95118293049477) (lf 94568939110444) (lf 891820483728162884) (lf 95118293049477)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 134155384815652) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 81371108671508) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550643867) (lf 1080971125838446656) (lf 972892974139195472) (lf 12550643867)) (node (lf 12684992669) (lf 1080981565829988398) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 945860937725395004) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 97861903990820) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15101075617) (lf 1116987273641295888) (lf 15101075617) (lf 15101075617)) (node (lf 58829979607051) (lf 8265123242996786741326) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742795) (lf 122610042732624) (lf 7315742795) (lf 7315742795)) (node (lf 3375433) (lf 9002893904764476096550) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1409392645) (lf 10939121680) (lf 1044946171204288568) (lf 1409392645)) (node (lf 3154468903) (lf 8855301932278463594524) (lf 3154468903) (lf 3154468903)) (node (lf 7852499013) (lf 972882532805312532) (lf 7852499013) (lf 7852499013)) (node (lf 16577880247) (lf 846753703007846412) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 100066497314862) (lf 7969939303522319876164) (lf 1204243)) (node (lf 66524279136297) (lf 8855274919476792344620) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321693) (lf 105014501408806) (lf 6510321693) (lf 6510321693)) (node (lf 1153060609606975676) (lf 8560172037099036901396) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663780156267462668) (lf 1008923975214694486) (lf 8560262143176444936274) (lf 85837127663780156267462668)) (node (lf 8657575993) (lf 7600923349557583544374) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 1004418178778546244) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 891820483057057828) (lf 3391773) (lf 3391773))) (node (node (lf 56628540203047) (lf 981884780365135888) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832672909) (lf 9150593986731289870426) (lf 14832672909) (lf 14832672909)) (node (lf 13429788191944845590572) (lf 1004423677276291154) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162451) (lf 909820588183715882) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1368199) (lf 131954482479120) (lf 1098997064119550008) (lf 1368199)) (node (lf 7583670313) (lf 8855211866882985787432) (lf 7583670313) (lf 7583670313)) (node (lf 118211661586583) (lf 93464864047140) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 990868891083964428) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243008891726479364) (lf 131948912074798) (lf 9002920943954426413126) (lf 1243008891726479364)) (node (lf 103916399583387) (lf 9150566939844758159404) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 1044940128319766570) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 81371108868116) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 1117024662070427760) (lf 1099005860212736104) (lf 270363)) (node (lf 827461) (lf 8855301948771138011194) (lf 827461) (lf 827461)) (node (lf 6912794663) (lf 108864469598278) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 118753162035236) (lf 3211559) (lf 3211559))) (node (node (lf 7046766631) (lf 1080977167783411728) (lf 7046766631) (lf 7046766631)) (node (lf 131405532684431) (lf 105012755988492) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211053) (lf 118760074477656) (lf 7584211053) (lf 7584211053)) (node (lf 3440993) (lf 1098971775352045610) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11476770955) (lf 1116999920441557020) (lf 972880879511273532) (lf 11476770955)) (node (lf 16308953267) (lf 7896071247040891846696) (lf 16308953267) (lf 16308953267)) (node (lf 8120967257) (lf 115455096930340) (lf 8120967257) (lf 8120967257)) (node (lf 8389615723) (lf 747678907372978196) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 864793393975787578) (lf 1098987168515063878) (lf 14429642887)) (node (lf 68723839311917) (lf 963872580610506798) (lf 68723839311917) (lf 68723839311917)) (node (lf 1013431976714764448) (lf 1098983324385181746) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034801) (lf 91263223513124) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 837761893560287248) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8855401031261475225664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 1004418179181199434) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211577) (lf 1099005860212703268) (lf 3211577) (lf 3211577))) (node (node (lf 837764100167843978) (lf 1135039055815114768) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396716473473078771728) (lf 972854491702034444) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7718199347) (lf 1099005867393450088) (lf 7718199347) (lf 7718199347)) (node (lf 3482023) (lf 9002902918560800620594) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 107759387836472) (lf 1335429)) (node (lf 7315365933) (lf 1116978477548290076) (lf 7315365933) (lf 7315365933)) (node (lf 6241804357) (lf 891817739512496148) (lf 6241804357) (lf 6241804357)) (node (lf 16980549861) (lf 801717704855011340) (lf 16980549861) (lf 16980549861))) (node (node (lf 774704907278172292) (lf 864785697394393132) (lf 8560181070686570725444) (lf 774704907278172292)) (node (lf 31339772698647) (lf 864785690750468140) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 1004410480183771174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 7453331363877431509012) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 1116999922857476160) (lf 1098993765584617552) (lf 12550627467)) (node (lf 9298023808194401632412) (lf 1117012562409111598) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892515) (lf 1044938474623066172) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 5369167908) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 105557411610640) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 9150593980134220103758) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 127550328922192) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 1098969576328790054) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 102265520603152) (lf 120952453726264) (lf 4630683653)) (node (lf 3154485289) (lf 8043744272225569259548) (lf 3154485289) (lf 3154485289)) (node (lf 12544308438262711205908) (lf 990873288258060308) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2039929) (lf 909804095912099852) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 105557411610659) (lf 8117540277710028996676) (lf 5570453523)) (node (lf 1405189058262908968) (lf 7896071249239915102252) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 139103322218715) (lf 105014769418282) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609204125884) (lf 7748524305053594992660) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730843) (lf 1135024766928781398) (lf 990907373990936658) (lf 121508719730843)) (node (lf 1153027620231151776) (lf 9150449851752004452406) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 1044942878508122180) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 990899676335603748) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 1135007169977434128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14765605004) (lf 9150666047623862812768) (lf 14765605004) (lf 14765605004)) (node (lf 7584210991) (lf 115461539594322) (lf 7584210991) (lf 7584210991)) (node (lf 3490133) (lf 846770193803214890) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208417415) (lf 138551552344080) (lf 1099005860212703288) (lf 11208417415)) (node (lf 4362412049) (lf 927833887449923624) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061472918) (lf 103360468844580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 81367618846740) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1286293) (lf 136347495456814) (lf 1044943972181082182) (lf 1286293)) (node (lf 7010609527555859234970) (lf 9298239971626505338924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 105015306289202) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 945837292856688660) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 774704900767711248) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 8265105217603160948794) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 972886377539240006) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 134148203872292) (lf 3309867) (lf 3309867))) (node (node (lf 57728185999397) (lf 1008923970718318608) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998018190) (lf 105012756152332) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194641) (lf 1099000919121363032) (lf 7584194641) (lf 7584194641)) (node (lf 3539297) (lf 8560262121186212380714) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11476885643) (lf 92369915854888) (lf 1098981670956695612) (lf 11476885643)) (node (lf 102816619585683) (lf 9298023796645367906344) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950553) (lf 122610042732580) (lf 16711950553) (lf 16711950553)) (node (lf 16980599027) (lf 6936741465019331723284) (lf 16980599027) (lf 16980599027))) (node (node (lf 1777815) (lf 981891933633462330) (lf 111057922818122) (lf 1777815)) (node (lf 12953559227) (lf 1135009369000722478) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 12818448440) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 1044926379994693668) (lf 8657969217) (lf 8657969217))) (node (node (lf 8191210140627507527822) (lf 1008898681950502928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973352519) (lf 8855419045659984740416) (lf 5973352519) (lf 5973352519)) (node (lf 136905372803301) (lf 1044946177043005514) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473723) (lf 8117333095634495160358) (lf 3473723) (lf 3473723))) (node (node (lf 1053944578863022218) (lf 8264898035527627112476) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7718264915) (lf 76973062479884) (lf 7718264915) (lf 7718264915)) (node (lf 16443662515) (lf 666609716033650700) (lf 16443662515) (lf 16443662515)) (node (lf 3408249) (lf 1098976173398556722) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 972880879511109688) (lf 155653)) (node (lf 7315234859) (lf 7084324429206577840156) (lf 7315234859) (lf 7315234859)) (node (lf 120410953375891) (lf 81370236092436) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 846753699786424332) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 864783498371137576) (lf 972880880853516348) (lf 24740957921293)) (node (lf 16443138197) (lf 9150548923247225389096) (lf 16443138197) (lf 16443138197)) (node (lf 50033349713947) (lf 127556167467044) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315707) (lf 891794094777892884) (lf 16846315707) (lf 16846315707))) (node (node (lf 118757994446996) (lf 927847087293972544) (lf 8117540281008563880010) (lf 118757994446996)) (node (lf 103916399599773) (lf 1080969471201902638) (lf 103916399599773) (lf 103916399599773)) (node (lf 942187) (lf 127556167467064) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 882798990016725028) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830161) (lf 819749693805658128) (lf 6509830161) (lf 6509830161)) (node (lf 7047159877) (lf 9150666030031676768320) (lf 7047159877) (lf 7047159877)) (node (lf 1080992019110461608) (lf 1099000918181838922) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375425) (lf 972868784883171366) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 136352529055779) (lf 990900775847247928) (lf 1597575)) (node (lf 59927477723149) (lf 7084387479601361141788) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852417045) (lf 1004413777510744084) (lf 7852417045) (lf 7852417045)) (node (lf 7986798647) (lf 1044912086343680012) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706443) (lf 1008913530458210348) (lf 8117477227315245695044) (lf 13892706443)) (node (lf 135801968418983) (lf 1116987273641312300) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 91265841102886) (lf 6510321755) (lf 6510321755)) (node (lf 139105067245789) (lf 9002857866071852417044) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 1008919577168183374) (lf 1044956066809086032) (lf 33537050976269)) (node (lf 516143) (lf 1135039055815114798) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1004413780731969604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 134148203675684) (lf 3293453) (lf 3293453))) (node (node (lf 10773096719422698307588) (lf 131948911902736) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15772377291) (lf 8855419057754612645974) (lf 15772377291) (lf 15772377291)) (node (lf 15772246187) (lf 134148203995216) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 9003056034351061729318) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000375941) (lf 113262784528400) (lf 990907372917112888) (lf 10000375941)) (node (lf 3154452497) (lf 8855446047466539712540) (lf 3154452497) (lf 3154452497)) (node (lf 103367511432038939215052822) (lf 105013293449236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 76973062357004) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 117660831105070) (lf 9003002007648207601732) (lf 12013723795)) (node (lf 67624059232299) (lf 9298023798844391161900) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101304989) (lf 105014769614890) (lf 15101304989) (lf 15101304989)) (node (lf 1007711) (lf 7748542319452104507412) (lf 1007711) (lf 1007711))) (node (node (lf 121506572181645) (lf 1135026965952036954) (lf 9003002018643323879512) (lf 121506572181645)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 122608700719172) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 972886377069330468) (lf 3178789) (lf 3178789))) (node (node (lf 1035920284480454790) (lf 963875879145439248) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028331806795) (lf 105015306608690) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 1099000918718709842) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 891806190077001770) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11275387012) (lf 864780749122306076) (lf 8560172059089269456956) (lf 11275387012)) (node (lf 1466419) (lf 7084369471799921393704) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 108858027065380) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812360920) (lf 972858889278357524) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1237139) (lf 927848737836482614) (lf 8117540278809540624454) (lf 1237139)) (node (lf 1548349) (lf 981884780365135918) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 945860937054306354) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 9002983966861419020308) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 963856087935844368) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 7896134310629814681664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 108864469827654) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 1044953867785797668) (lf 3195187) (lf 3195187))) (node (node (lf 32438747504683) (lf 1080983764853276688) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 891789698409218060) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175186152) (lf 1098999268176199772) (lf 16175186152) (lf 16175186152)) (node (lf 3211625) (lf 1098971775352274986) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155655) (lf 3391869) (lf 891820483057057848) (lf 155655)) (node (lf 33538124898317) (lf 837755296490569756) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089988771729391762) (lf 1004396185324437524) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389599349) (lf 1044912086343516172) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887652997286160605188) (lf 1080956277062393896) (lf 1044938474891575356) (lf 9887652997286160605188)) (node (lf 16376021140) (lf 9150593959243499175976) (lf 16376021140) (lf 16376021140)) (node (lf 138003542139091) (lf 14966161444) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 972858889278521364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 1008911880586788928) (lf 9003002010946742485066) (lf 6107389979)) (node (lf 106115557073053) (lf 1117005965339246638) (lf 106115557073053) (lf 106115557073053)) (node (lf 1925349) (lf 882810542942093372) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 1044928579017981988) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813469) (lf 963864884028997648) (lf 15100813469) (lf 15100813469)) (node (lf 1477237858288402500) (lf 8265105228598277226574) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1925227) (lf 118753162035263) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 882796791798988838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 107213658325008) (lf 111056043720760) (lf 1335443)) (node (lf 11611226252) (lf 7896071240443822080028) (lf 11611226252) (lf 11611226252)) (node (lf 7852466245) (lf 945860935041040404) (lf 7852466245) (lf 7852466245)) (node (lf 16712130775) (lf 7453331359479384997900) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 1116999921515298860) (lf 1044942872669454404) (lf 5435957261)) (node (lf 1107989974220062870) (lf 8264961094718503436332) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869853) (lf 990896932522786854) (lf 6241869853) (lf 6241869853)) (node (lf 141304224522429) (lf 7748515297854340235284) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127537679366701088780) (lf 1117005970372755534) (lf 1099005860212703312) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 8855274924974350483510) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 122608700489796) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 990895278289027108) (lf 3277077) (lf 3277077))) (node (node (lf 10773348923200854310916) (lf 864791188308672528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832722117) (lf 9150593984532266614870) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 1004421478253002834) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 8117369126630537445418) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 123156241842192) (lf 990910671452045368) (lf 4765048839)) (node (lf 7583686673) (lf 9298275991627431346204) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415303) (lf 1099000914557960212) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943320) (lf 8117540246923703418892) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161436819) (lf 123158389325870) (lf 909835981749305414) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 8265105209906579554348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 990896932791222314) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 972858889278717972) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 1117015865977405536) (lf 1044956067077619804) (lf 8117414157133615939732)) (node (lf 1663171) (lf 7896071256936496496698) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 909835989198389318) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 111056043720740) (lf 3309861) (lf 3309861))) (node (node (lf 31338833174565) (lf 1116998268757737488) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 118760074371160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796814) (lf 1044953873624399960) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3318163) (lf 972870983906623530) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033517067) (lf 981891931620196380) (lf 7969885255928744820796) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 7084387486198430908456) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 794713) (lf 6375997476) (lf 794713) (lf 794713)) (node (lf 1153058410315186392) (lf 1098959680723779604) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 990900776921169990) (lf 12282159251)) (node (lf 68723570860077) (lf 1135007169977434158) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890961569) (lf 1044940128856637490) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 1044916484659019796) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 774711497837576208) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 9298086860234290741312) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 111063492853834) (lf 8121098345) (lf 8121098345)) (node (lf 3359031) (lf 120953527566372) (lf 3359031) (lf 3359031))) (node (node (lf 102815948431499) (lf 1117015860944044048) (lf 102815948431499) (lf 102815948431499)) (node (lf 6510223377) (lf 945832893937762316) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 127550597431391) (lf 1990771) (lf 1990771)) (node (lf 3342701) (lf 7748515314347014651954) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 972885277557686328) (lf 1106053)) (node (lf 3020201997) (lf 981870486713909276) (lf 3020201997) (lf 3020201997)) (node (lf 5973368901) (lf 882810540257738772) (lf 5973368901) (lf 5973368901)) (node (lf 16980549875) (lf 765688907835981836) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246853) (lf 107213926809644) (lf 7748524331441874059332) (lf 10537246853)) (node (lf 31339772796967) (lf 9298275998224501112872) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 860280998456541222) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 1098959680723943444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 1116998268757737507) (lf 990907372917112912) (lf 14698127515)) (node (lf 16980091053) (lf 1117010363385823278) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 945859282216828988) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 103358120001572) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 1135001672419213328) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694914) (lf 9150566958536455831630) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 120952655151184) (lf 7315742763) (lf 7315742763)) (node (lf 3424585) (lf 972868784883367974) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483134469) (lf 13086605328) (lf 1098989367538040888) (lf 2483134469)) (node (lf 7449468971) (lf 9150449837458353291292) (lf 7449468971) (lf 7449468971)) (node (lf 6241689621) (lf 972858889748545556) (lf 6241689621) (lf 6241689621)) (node (lf 16577781975) (lf 882782498147827724) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 107214597963822) (lf 8117513256112264724548) (lf 3422724115)) (node (lf 66524816023593) (lf 9150422824656682041388) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 1098983323579875366) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 882786898073387028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 1008923977362178134) (lf 972892975481421906) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 7896071254737473241142) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 972885278027612228) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 107757508788260) (lf 3473693) (lf 3473693))) (node (node (lf 88858040197222780681601030) (lf 1008906378532012048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14765605060) (lf 9298167939321234718810) (lf 14765605060) (lf 14765605060)) (node (lf 13429788193594314358828) (lf 1044950575089516626) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227987) (lf 972870983906426922) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1630343) (lf 136350381572112) (lf 1044956066809086008) (lf 1630343)) (node (lf 4362444817) (lf 819747494782418984) (lf 4362444817) (lf 4362444817)) (node (lf 9076798002144061571270) (lf 105015306240036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 1044912086612508684) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537312403) (lf 131954482479150) (lf 945864778902536262) (lf 10537312403)) (node (lf 102816351084699) (lf 8855446056262632734764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 1044928579018416170) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 1098959680724140052) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 565253) (lf 9150449853951027707962) (lf 565253) (lf 565253)) (node (lf 16040927463) (lf 108858027147334) (lf 16040927463) (lf 16040927463)) (node (lf 3260711) (lf 120952453726244) (lf 3260711) (lf 3260711))) (node (node (lf 57728185999399) (lf 1117005965339246608) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998051014) (lf 860278797688422412) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129722695761) (lf 118754504335448) (lf 62129722695761) (lf 62129722695761)) (node (lf 3473761) (lf 7969939289228668715050) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13624254603) (lf 1135014318951071772) (lf 990895278289190972) (lf 13624254603)) (node (lf 12550824083) (lf 8265006128515753967656) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930391) (lf 122609640030244) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615707) (lf 7748380189865518874644) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 878307492936286266) (lf 945866977925791818) (lf 14429905047)) (node (lf 68723839311901) (lf 1008908577555300398) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 107764957872184) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034785) (lf 846767993437601828) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564823) (lf 864783491727163408) (lf 1564823) (lf 1564823)) (node (lf 5436399685) (lf 9150548936441364922432) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803303) (lf 972888583004946506) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 134148204101668) (lf 3277113) (lf 3277113))) (node (node (lf 1053944578930204834) (lf 1135043453861691408) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1728595) (lf 990896930777956364) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 134148204101727) (lf 16577896691) (lf 16577896691)) (node (lf 3277173) (lf 945853783786258482) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1098986069003108408) (lf 1597573)) (node (lf 7315234829) (lf 1134992876326207516) (lf 7315234829) (lf 7315234829)) (node (lf 7852499027) (lf 891794096455729172) (lf 7852499027) (lf 7852499027)) (node (lf 1135043461982863588) (lf 882782497342423052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140973575) (lf 878307491996762156) (lf 9002902928456405270596) (lf 1140973575)) (node (lf 65424767508503) (lf 927836086473179180) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675162) (lf 891817740720455718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 846758099175309332) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 1135012670153392192) (lf 990910671452045392) (lf 14698111115)) (node (lf 1564735) (lf 1080987063388209198) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 891820484734795844) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 115454224302116) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 113254932529168) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 9298167932724164952142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 12818677840) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 7969939287029645459494) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 107214866432016) (lf 127550328799288) (lf 4630814725)) (node (lf 4362461229) (lf 8265105201110486532124) (lf 4362461229) (lf 4362461229)) (node (lf 1761367) (lf 1004423673115541524) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 945832893065330700) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 105564055535662) (lf 8560262135479863541828) (lf 10134659219)) (node (lf 1405189058732695592) (lf 8043645201829859950636) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16980353243) (lf 882810541734133802) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 7969885233938512265236) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 1008926174237950042) (lf 9003002015344788996178) (lf 88521223348365)) (node (lf 140750441922720) (lf 9298023804341949300790) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443580645) (lf 1044942872669577284) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 1044942872669356068) (lf 3408159) (lf 3408159))) (node (node (lf 100616656707719) (lf 864793387331960848) (lf 100616656707719) (lf 100616656707719)) (node (lf 120959836651660) (lf 9298240000213807661152) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449927759) (lf 115455969452114) (lf 7449927759) (lf 7449927759)) (node (lf 3359063) (lf 8560136020396645777450) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 878296495806578716) (lf 134148204101688) (lf 13355901063)) (node (lf 7583834153) (lf 1008898681950552104) (lf 7583834153) (lf 7583834153)) (node (lf 9076798001593970114710) (lf 107764957872164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 846758097832935444) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220741) (lf 136352529055790) (lf 108858899562566) (lf 1220741)) (node (lf 9224227824150620029098) (lf 837769590141796398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 882810542271004722) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 9002956945263654748180) (lf 2023663) (lf 2023663))) (node (node (lf 778263) (lf 85764994203664) (lf 778263) (lf 778263)) (node (lf 5839118407) (lf 8265123232001670463546) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 1004421477447696454) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 972892974139195428) (lf 3359023) (lf 3359023))) (node (node (lf 7046897705) (lf 1080981565829988368) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092016033906830) (lf 882810539720867852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161873) (lf 1044956072647655516) (lf 7584161873) (lf 7584161873)) (node (lf 3162467) (lf 972870985248866346) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624369291) (lf 92363473403944) (lf 7969939299124273365052) (lf 13624369291)) (node (lf 133603213598867) (lf 8265069178910537269288) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354476007638) (lf 120959097602084) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 765693305882492948) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319061) (lf 1008913531397734458) (lf 1098989367538090058) (lf 1319061)) (node (lf 106115557187741) (lf 927847081589604398) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 115461539381304) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 91266713174052) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830097) (lf 1080956277062172688) (lf 2214830097) (lf 2214830097)) (node (lf 7047094343) (lf 9298140903429819285568) (lf 7047094343) (lf 7047094343)) (node (lf 132506789388457) (lf 1044946171204460618) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506491) (lf 846767993437749286) (lf 3506491) (lf 3506491))) (node (node (lf 1417261) (lf 8855193845887406506012) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1098983321835044876) (lf 6107586579) (lf 6107586579)) (node (lf 16577880275) (lf 7969660049559096819724) (lf 16577880275) (lf 16577880275)) (node (lf 3424633) (lf 7969939293626715226162) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 990895278289027128) (lf 286725)) (node (lf 33538124898341) (lf 8855211860285916020764) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 122605478903828) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 76971182948364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652990688889487364) (lf 864783491928686632) (lf 9002983988851651575868) (lf 9887652990688889487364)) (node (lf 16443220117) (lf 8265123222106065813544) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357961242) (lf 127550328922148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 909808493555810324) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 927848738507571264) (lf 9002983996548232970314) (lf 1269787)) (node (lf 12953559213) (lf 1116998268757737518) (lf 12953559213) (lf 12953559213)) (node (lf 876579) (lf 127550328922168) (lf 876579) (lf 876579)) (node (lf 17249018097) (lf 93463857414180) (lf 17249018097) (lf 17249018097))) (node (node (lf 6510092321) (lf 837764092583575568) (lf 6510092321) (lf 6510092321)) (node (lf 7047159889) (lf 9298239982621621616704) (lf 7047159889) (lf 7047159889)) (node (lf 1117020816129425576) (lf 115461539381328) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408193) (lf 1044926379994841126) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 89620666875920) (lf 1044943972181000248) (lf 1204363)) (node (lf 103915460059277) (lf 8264979100320919928860) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241853509) (lf 105013293219860) (lf 6241853509) (lf 6241853509)) (node (lf 7986667575) (lf 76973062160396) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 1080958479508570156) (lf 9002920942854914785348) (lf 13892706439)) (node (lf 855784546461073558) (lf 1135001672419229740) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057755) (lf 945860936248999974) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 7305793440084505690132) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237020685) (lf 1008919579315667022) (lf 120953527566416) (lf 51129237020685)) (node (lf 1581247) (lf 1135043453861691438) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 107757508788287) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 882808885621522468) (lf 3326221) (lf 3326221))) (node (node (lf 10773348923201055662114) (lf 136347495284752) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14698504331) (lf 9150566962934502342742) (lf 14698504331) (lf 14698504331)) (node (lf 1126030764498567338) (lf 134155384815696) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408207) (lf 1098969576329019430) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221601413) (lf 117660831105040) (lf 1044950569250865208) (lf 13221601413)) (node (lf 7583686697) (lf 9150593952646429409308) (lf 7583686697) (lf 7583686697)) (node (lf 119311441748167) (lf 122605479493652) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 1098955282677628940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 119857706909742) (lf 1044942872938086468) (lf 14161207443)) (node (lf 94902964506261946789871642) (lf 8265069181109560524844) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353181) (lf 93464864358442) (lf 16980353181) (lf 16980353181)) (node (lf 974943) (lf 7969903248337021779988) (lf 974943) (lf 974943))) (node (node (lf 121508719730829) (lf 1080987066810892384) (lf 1044953868054364248) (lf 121508719730829)) (node (lf 680003) (lf 8265123229802647207990) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1098986074036666436) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 990900775847247908) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981061849222) (lf 981890277923356688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028197556295) (lf 12818571320) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 990910678095855704) (lf 16175194319) (lf 16175194319)) (node (lf 3359067) (lf 7969885246033140170794) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 878307490923020316) (lf 882808888305942588) (lf 1138699)) (node (lf 11289668611578869858322) (lf 8264961092519480180776) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510288983) (lf 122608834625572) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410315284712) (lf 990873288056274964) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237127) (lf 963877534855512118) (lf 8560262136579375169606) (lf 1237127)) (node (lf 35738222026797) (lf 1008906378532012078) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095471648) (lf 1004418177570586674) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 8560280123490093989908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 1008892084880637968) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 8043708263219759530048) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 108858899685446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227955) (lf 118754504278052) (lf 3227955) (lf 3227955))) (node (node (lf 32438747488267) (lf 1117012562409111568) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750412305) (lf 909832137485139980) (lf 53331750412305) (lf 53331750412305)) (node (lf 17181843694) (lf 1098999263142862940) (lf 17181843694) (lf 17181843694)) (node (lf 3309929) (lf 972875381952938034) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 909834881834975288) (lf 155659)) (node (lf 59927477723179) (lf 864776894657445916) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970752647314) (lf 860285395295158292) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131109) (lf 76973061996556) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537246859) (lf 1116999921246863400) (lf 9003056046445689634876) (lf 10537246859)) (node (lf 134153036513428) (lf 9298167911833444024360) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439131) (lf 134153237332004) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 990873288056438804) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 1008913531800387648) (lf 1044946171472969802) (lf 10537361555)) (node (lf 139101174472877) (lf 1135020364117164078) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990885) (lf 882808887433527356) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 93465736462372) (lf 17248952513) (lf 17248952513))) (node (node (lf 1581217) (lf 1008900880973791248) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 118760074313808) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 7748515307749944885286) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 94568939094032) (lf 945866977925742648) (lf 1597587)) (node (lf 103365704237196) (lf 8043645193033766928412) (lf 103365704237196) (lf 103365704237196)) (node (lf 5973254165) (lf 945837291984273428) (lf 5973254165) (lf 5973254165)) (node (lf 16712130743) (lf 846753701128798220) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436088337) (lf 1135001675037114412) (lf 107759387934788) (lf 5436088337)) (node (lf 35737953558569) (lf 9150404810258172526636) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 1044940128051331110) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 7969876226739257507860) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 1135020368882270286) (lf 134148204101712) (lf 85837127663781805736280084)) (node (lf 4362575929) (lf 9150422830154240180278) (lf 4362575929) (lf 4362575929)) (node (lf 7047258149) (lf 945863686705791044) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 1044938474622779428) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 927841584031383568) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 9298167937122211463254) (lf 13624713357) (lf 13624713357)) (node (lf 13429734148749317144620) (lf 990907379560972370) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293521) (lf 9002812842170206535722) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1171591) (lf 123158389325840) (lf 1044953867785797688) (lf 1171591)) (node (lf 4362444841) (lf 774711497971826728) (lf 4362444841) (lf 4362444841)) (node (lf 119311441649815) (lf 105014500835364) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 972854492574449676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7748434236364146507923) (lf 131948911902755) (lf 7748542346939895201862) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 8265123224305089069100) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 990885382885965866) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 990873288056635412) (lf 2105583) (lf 2105583))) (node (node (lf 8117414155484147122316) (lf 1135030262339436640) (lf 9003056064037875679324) (lf 8117414155484147122316)) (node (lf 1728707) (lf 8043645209526441345082) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 909835982755938374) (lf 7986798663) (lf 7986798663)) (node (lf 3326245) (lf 1098989367538040868) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 1135012667535654928) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 120959097626716) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 1044953867785855064) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 990885382684540970) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597722763) (lf 1008913529384468508) (lf 8560181066288524214332) (lf 9597722763)) (node (lf 12550856883) (lf 8855274917277769089064) (lf 12550856883) (lf 12550856883)) (node (lf 8120967257) (lf 14965932068) (lf 8120967257) (lf 8120967257)) (node (lf 1153058410180968664) (lf 6936723450620822208532) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14429642899) (lf 1116999922186387510) (lf 9003002008747719229510) (lf 14429642899)) (node (lf 68723570860061) (lf 864793387331960878) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474209) (lf 1044932977064927282) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067553) (lf 9003056024455457079316) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 92362064068624) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 8043744292016778559552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161833) (lf 111057050402890) (lf 7584161833) (lf 7584161833)) (node (lf 3424567) (lf 1098999263142838308) (lf 3424567) (lf 3424567))) (node (node (lf 129205167038635) (lf 1135030259721961488) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965201) (lf 1004418175020449804) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 1099005865245966440) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 7969876243231931924530) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 990899676335603768) (lf 1138821)) (node (lf 7315234853) (lf 1008892084880785436) (lf 7315234853) (lf 7315234853)) (node (lf 7852466259) (lf 882786897200971796) (lf 7852466259) (lf 7852466259)) (node (lf 16980582645) (lf 8117333081340843999244) (lf 16980582645) (lf 16980582645))) (node (node (lf 11610988677) (lf 837764099630121004) (lf 7969885260326791331908) (lf 11610988677)) (node (lf 31339772796951) (lf 819749693805674540) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410684874907) (lf 860290894061338662) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 7231970434992514236436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 1116998271643877440) (lf 1044950569250865232) (lf 12550627475)) (node (lf 16980091037) (lf 1135024762163740718) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 972882535489667132) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 107756703383588) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 100059182383120) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 9298140911126400680014) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 122610311200848) (lf 7449960523) (lf 7449960523)) (node (lf 3457353) (lf 990883183661285414) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 100066497314832) (lf 115454224498744) (lf 4630618117)) (node (lf 7449468967) (lf 7896134290838605381660) (lf 7449468967) (lf 7449468967)) (node (lf 7852498965) (lf 1004421474092253204) (lf 7852498965) (lf 7852498965)) (node (lf 16577781943) (lf 891789697402585100) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 102265520603182) (lf 945863681135755332) (lf 5570207763)) (node (lf 1405158271937331240) (lf 9297996777246626889772) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8389369885) (lf 1099000915765919782) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606779068) (lf 9002893894868871446548) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86322065875085) (lf 1080981571400237142) (lf 9002984000946279481426) (lf 86322065875085)) (node (lf 106115624304800) (lf 8265006136212335362102) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564549) (lf 1004421477313478724) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 945863679390810148) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120685952419553314) (lf 1080963973643681808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120959836651660) (lf 9150666044325327929434) (lf 120959836651660) (lf 120959836651660)) (node (lf 1957999) (lf 1044950569250971730) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 1098971775351849002) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 136352529055760) (lf 1098999263142838328) (lf 11208351879)) (node (lf 7583834157) (lf 837761893560336424) (lf 7583834157) (lf 7583834157)) (node (lf 8191327264458147414166) (lf 12818251812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554793) (lf 1098955282677858316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220755) (lf 136347495284771) (lf 972886377069412422) (lf 1220755)) (node (lf 138001260109995) (lf 9150593961442522431532) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 105014769844266) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7969939277134040809492) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 15369543813) (lf 8265069188806141919290) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 122608834707526) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 127550328799268) (lf 3162411) (lf 3162411))) (node (node (lf 3825541157) (lf 1135020364117164048) (lf 3825541157) (lf 3825541157)) (node (lf 999912930287337614) (lf 860280996711710732) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194665) (lf 1098997069152944216) (lf 7584194665) (lf 7584194665)) (node (lf 3490145) (lf 8117513241818613563434) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11476787339) (lf 774711505823563816) (lf 1044938474622943292) (lf 11476787339)) (node (lf 16308986035) (lf 8855301938875533361192) (lf 16308986035) (lf 16308986035)) (node (lf 15101272279) (lf 118760074313764) (lf 15101272279) (lf 15101272279)) (node (lf 8389615675) (lf 8560036929110215540756) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237141) (lf 927848738104918074) (lf 972888576092667978) (lf 1237141)) (node (lf 11658900736126696767532) (lf 1080966172666970158) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1153045214564941984) (lf 107758515421240) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 91264834125860) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826967) (lf 927833887449874448) (lf 1826967) (lf 1826967)) (node (lf 5973270597) (lf 9298122889031309770816) (lf 5973270597) (lf 5973270597)) (node (lf 132506789404841) (lf 972888576562495562) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 765703201487142950) (lf 3359035) (lf 3359035))) (node (node (lf 1053936882281627786) (lf 756690502392545308) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107619411) (lf 990868890211549196) (lf 6107619411) (lf 6107619411)) (node (lf 16846332147) (lf 134155384815724) (lf 16846332147) (lf 16846332147)) (node (lf 3252619) (lf 972875381953134642) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 108857020432440) (lf 1138823)) (node (lf 33538124849165) (lf 6863008536317934354460) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241804309) (lf 1004411578487455764) (lf 6241804309) (lf 6241804309)) (node (lf 2023543) (lf 891789696731381772) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 927836092177694764) (lf 909834882237677636) (lf 3154255887)) (node (lf 65424633258007) (lf 963864884029014060) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029609626) (lf 909832139229970470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 7969840197942238478356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1135014321366990912) (lf 1044953867785797712) (lf 14698373275)) (node (lf 532543) (lf 1117015860944044078) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1004411581708681284) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 118753161838628) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 117653515911184) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 9150666037728258162766) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 7248535632) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 9002956955159259398182) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155205) (lf 105564055535632) (lf 7248412728) (lf 1155205)) (node (lf 3154485265) (lf 8265123215508996046876) (lf 3154485265) (lf 3154485265)) (node (lf 48934106587207) (lf 1044940126843371540) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393785) (lf 972854491232206860) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403094675) (lf 105557613084718) (lf 972885278900027460) (lf 10403094675)) (node (lf 1531963) (lf 8265006130714777223212) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 882798991828877354) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 8560181044298291658772) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 1008926176385433690) (lf 1098993765584830546) (lf 103914654638221)) (node (lf 1597507) (lf 7896134305132256542774) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1044957722250641476) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 107759387836452) (lf 3440927) (lf 3440927))) (node (node (lf 127005875314855) (lf 1080966172666970128) (lf 127005875314855) (lf 127005875314855)) (node (lf 14765555852) (lf 9298276029010826690656) (lf 14765555852) (lf 14765555852)) (node (lf 7449927727) (lf 122609640243282) (lf 7449927727) (lf 7449927727)) (node (lf 3408215) (lf 846770195682263082) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 89620667023388) (lf 7305793462074738245692) (lf 13356032135)) (node (lf 7583637521) (lf 1080956277062221864) (lf 7583637521) (lf 7583637521)) (node (lf 1777753) (lf 107758515421220) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 882786895388770324) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1237015) (lf 138549404860462) (lf 1098987168514834502) (lf 1237015)) (node (lf 9224227824150620029082) (lf 864791188308672558) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 1004410480989077554) (lf 53332555735073) (lf 53332555735073)) (node (lf 2023647) (lf 8117540251321749930004) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 819740897712504848) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6912860231) (lf 9150593969139103825978) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 990900775847247935) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 990907372917112868) (lf 3457327) (lf 3457327))) (node (node (lf 15637749927) (lf 1117010363385823248) (lf 15637749927) (lf 15637749927)) (node (lf 6510223439) (lf 882782499154460684) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184976) (lf 1044956066809110620) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3228003) (lf 990885383758381098) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13624500363) (lf 107213658374184) (lf 8560235109484052758588) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 8855364989270316662824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 120952655151140) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 9002776801278559600660) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563942549) (lf 1080971125435793466) (lf 7969939306820854759498) (lf 14563942549)) (node (lf 12685107373) (lf 963875879145439278) (lf 12685107373) (lf 12685107373)) (node (lf 942181) (lf 118760074313784) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 1098969576328445988) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 1116985074618007568) (lf 4362346525) (lf 4362346525)) (node (lf 7047159879) (lf 8855446067257749012544) (lf 7047159879) (lf 7047159879)) (node (lf 136904835899561) (lf 111057922941002) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522875) (lf 882796790993584166) (lf 3522875) (lf 3522875))) (node (node (lf 3020251173) (lf 9297915703657241051164) (lf 3020251173) (lf 3020251173)) (node (lf 7718199315) (lf 1098955282677751820) (lf 7718199315) (lf 7718199315)) (node (lf 16577880243) (lf 9002677717688710758412) (lf 16577880243) (lf 16577880243)) (node (lf 3449251) (lf 9002983983354093436978) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 1044938474622779448) (lf 548869)) (node (lf 24741897609229) (lf 9297933718055750565916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970954113218) (lf 860278798225293332) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 972854491231846412) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997286160605194) (lf 981891932425502760) (lf 8560280145480326545468) (lf 9887652997286160605194)) (node (lf 12617924756) (lf 8855419032465845207080) (lf 12617924756) (lf 12617924756)) (node (lf 104576584825608357357895706) (lf 12818677796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 81369229623316) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 963877535526600768) (lf 8560280153176907939914) (lf 3959660571)) (node (lf 12953559197) (lf 1135012667535654958) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 12818677816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 972870983906312228) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319069) (lf 864785690750451728) (lf 1319069) (lf 1319069)) (node (lf 1477237857751449668) (lf 9298276011418640646208) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1117024664621465768) (lf 115455096930384) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506497) (lf 1098969576328593446) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 107212852920336) (lf 108858899480632) (lf 1335435)) (node (lf 103365704237196) (lf 9150422815860589019164) (lf 103365704237196) (lf 103365704237196)) (node (lf 7852499033) (lf 81370236452884) (lf 7852499033) (lf 7852499033)) (node (lf 16712130803) (lf 1098955282677432332) (lf 16712130803) (lf 16712130803))) (node (node (lf 113259295359110) (lf 1080971124496269356) (lf 945863679390908484) (lf 113259295359110)) (node (lf 1107989974220161190) (lf 7084369473998944649260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555816989) (lf 972882534013272102) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 7453367392674450538516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569877) (lf 1080977173353726030) (lf 1098999263142838352) (lf 51131384569877)) (node (lf 1564859) (lf 7084387493895012302902) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 107764957970500) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 103359462211620) (lf 3457297) (lf 3457297))) (node (node (lf 88255274378863047984037892) (lf 138546786975760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439435) (lf 9298140915524447191126) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 972892981051457618) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440975) (lf 7231925411090868355114) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221666949) (lf 119857706909712) (lf 115455969345592) (lf 13221666949)) (node (lf 4362461201) (lf 9298167905236374257692) (lf 4362461201) (lf 4362461201)) (node (lf 135804250415315) (lf 1098983322371915796) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305946681) (lf 7969939272735994298380) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 119859854393390) (lf 9003056050843736145988) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 8855364991469339918380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520860) (lf 945860936517435434) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 9002920916466635718676) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 1080987068958376032) (lf 9003056061838852423768) (lf 6936696433977169445004)) (node (lf 1614019) (lf 9150593966940080570422) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1098986069003329604) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 1044943972181000228) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 1008911876090232848) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 107764958093380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 990910671653404760) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 909820588586516522) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2885787659) (lf 927848736091652124) (lf 9002893916859104002108) (lf 2885787659)) (node (lf 11289920815357227327522) (lf 8855256902879259574312) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526963769431) (lf 122609103093796) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284696) (lf 1044916484390027284) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1499287) (lf 981891933365026870) (lf 972886378411655238) (lf 1499287)) (node (lf 35738222026781) (lf 1080963973643681838) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 972882534818578482) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 990873289130475540) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 1080949679992307728) (lf 1826977) (lf 1826977)) (node (lf 118211393151111) (lf 8265069192104676802624) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 1098987168514957382) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 1098997064119549988) (lf 3277107) (lf 3277107))) (node (node (lf 90068884478223274941366282) (lf 1135026961187029008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 76972189941772) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 1099000919389798492) (lf 140753663541480) (lf 140753663541480)) (node (lf 3178861) (lf 7969840214434912895026) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 286739) (lf 3506557) (lf 107757508788280) (lf 286739)) (node (lf 59926403964941) (lf 927827290380156956) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 105013293023252) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 765688906225369100) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11610988683) (lf 1135014319756378152) (lf 1098981670956924988) (lf 11610988683)) (node (lf 16376103060) (lf 9150666016837537234984) (lf 16376103060) (lf 16376103060)) (node (lf 138003542139083) (lf 134148203995172) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 1044916484390191124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 1080969474624847936) (lf 1098989367538319434) (lf 10537361547)) (node (lf 139101174472861) (lf 1008923970718318638) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876163) (lf 103360469008444) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 1098971775351734308) (lf 17248821441) (lf 17248821441))) (node (node (lf 1843361) (lf 1080958476085461008) (lf 1843361) (lf 1843361)) (node (lf 58829979639883) (lf 9298122896727891165262) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255283307) (lf 118753631862864) (lf 8255283307) (lf 8255283307)) (node (lf 3227975) (lf 7969876236634862157862) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 107213926793232) (lf 972888576092618808) (lf 7158066364012550996100)) (node (lf 12617883788) (lf 8265006121918684200988) (lf 12617883788) (lf 12617883788)) (node (lf 7852466197) (lf 1004418175557320724) (lf 7852466197) (lf 7852466197)) (node (lf 16577880279) (lf 8560136003903971360780) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728588) (lf 1135014320024813612) (lf 1098986069003206724) (lf 10035389081661512728588)) (node (lf 66524816023607) (lf 7084387488397454164012) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 1044926379995160614) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 8117450179329202356244) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 8117540285406610391122) (lf 85837127663781805736280076)) (node (lf 4362543137) (lf 9297996782744185028662) (lf 4362543137) (lf 4362543137)) (node (lf 7852630117) (lf 945863680263340100) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 103361341259812) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 963870381587218448) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722061) (lf 8855446081551400173658) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314407980) (lf 990907373118521426) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342673) (lf 882798990016839722) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 131952334995472) (lf 118754504278072) (lf 1237127)) (node (lf 3020234769) (lf 7084324435803647606824) (lf 3020234769) (lf 3020234769)) (node (lf 135804116164807) (lf 105014769303588) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643491687329514818043960) (lf 9002983962463372509196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1220629) (lf 131952334995502) (lf 8117477228414757322822) (lf 1220629)) (node (lf 103916399648923) (lf 8855419034664868462636) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 1004423674591936554) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1044916484390387732) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615890572) (lf 1135030264486920288) (lf 1098999263142969436) (lf 8117414157133615890572)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1004413780866187334) (lf 7986798631) (lf 7986798631)) (node (lf 3162407) (lf 115454224498724) (lf 3162407) (lf 3162407))) (node (node (lf 3825541159) (lf 1008919572671741968) (lf 3825541159) (lf 3825541159)) (node (lf 113813078204559) (lf 860268902083624972) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 1044957723592818776) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408225) (lf 93465736773674) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10403029131) (lf 1080971123422527516) (lf 7969903270327254335548) (lf 10403029131)) (node (lf 12282388627) (lf 7600923341861002149928) (lf 12282388627) (lf 12282388627)) (node (lf 991321) (lf 115461539381284) (lf 991321) (lf 991321)) (node (lf 2056315) (lf 7231871355800711905300) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 9003056051943247773766) (lf 12282159239)) (node (lf 35738221912093) (lf 927843783054671918) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564942040) (lf 105015306715186) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067521) (lf 1098959680724369428) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826971) (lf 819747494782369808) (lf 1826971) (lf 1826971)) (node (lf 1035945575395639430) (lf 8265105220901695832128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032745) (lf 945866978798223434) (lf 8121032745) (lf 8121032745)) (node (lf 3178809) (lf 127550597431332) (lf 3178809) (lf 3178809))) (node (node (lf 129204227498123) (lf 1117024657037197328) (lf 129204227498123) (lf 129204227498123)) (node (lf 62128917192721) (lf 972882532268441612) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 1099005860212703327) (lf 7852679219) (lf 7852679219)) (node (lf 3457393) (lf 9002893911361545863218) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1044942872669356088) (lf 1204357)) (node (lf 4094009357) (lf 1080949679992455196) (lf 4094009357) (lf 4094009357)) (node (lf 5973368853) (lf 1004410478975811604) (lf 5973368853) (lf 5973368853)) (node (lf 16712114405) (lf 765688909715030028) (lf 16712114405) (lf 16712114405))) (node (node (lf 11611119757) (lf 878304193461829676) (lf 8117459212916736180292) (lf 11611119757)) (node (lf 65424767508531) (lf 837764092583591980) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 882810541465698342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 7305757411287486660628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 1116998268757762112) (lf 115455969345616) (lf 14698111123)) (node (lf 139100905906333) (lf 1008926169741606958) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 990895278490615868) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 108856349229092) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 102258474074128) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 8855446074954330406990) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266891) (lf 127556167467088) (lf 8255266891) (lf 8255266891)) (node (lf 3490121) (lf 91266713518118) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 107214597963792) (lf 118753162035256) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 8265069172313467502620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852302357) (lf 990896931314827284) (lf 7852302357) (lf 7852302357)) (node (lf 16577650871) (lf 8117459182130410602508) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 107214866432046) (lf 9002956971651933814852) (lf 5570256915)) (node (lf 11511308769138242404392) (lf 7600923344060025405484) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101305051) (lf 860285396771553322) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054572732) (lf 891794095449096212) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386186381) (lf 1117010368419266646) (lf 8560280157574954451026) (lf 103914386186381)) (node (lf 1153027620231151776) (lf 8855301946572114755638) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564517) (lf 990899676537126980) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 972885277557686308) (lf 3522845) (lf 3522845))) (node (node (lf 88859811084653856798556166) (lf 1116992771199516688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13557596300) (lf 9298239996915272777818) (lf 13557596300) (lf 13557596300)) (node (lf 7584211023) (lf 1044957723190165586) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 7231970447087142141994) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355835527) (lf 138549404860432) (lf 127550597431352) (lf 13355835527)) (node (lf 7583670289) (lf 864783491727212584) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061571222) (lf 105015977410596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 747678904554389524) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537312389) (lf 136350381572142) (lf 990900775847329862) (lf 10537312389)) (node (lf 138001260044443) (lf 9150666019036560490540) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 122606955888682) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 756690501989793808) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 8043744288718243676218) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 1004418178912763974) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 7248412708) (lf 3244331) (lf 3244331))) (node (node (lf 7046766629) (lf 981902372551442448) (lf 7046766629) (lf 7046766629)) (node (lf 1071978770998050958) (lf 860285394758287372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969261) (lf 1098997064119607384) (lf 8657969261) (lf 8657969261)) (node (lf 3514795) (lf 8117540263416377835562) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 92362064068643) (lf 103361341423676) (lf 13624270987)) (node (lf 16308920467) (lf 9150449844055423057960) (lf 16308920467) (lf 16308920467)) (node (lf 16711885015) (lf 118753631862820) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 9002758786880050085908) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563860629) (lf 963877535123947578) (lf 1044946171204337738) (lf 14563860629)) (node (lf 11658900736126696652828) (lf 1116994970222805038) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1153045214564909216) (lf 122608700391480) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969249) (lf 972868784883023908) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564815) (lf 963862685005709328) (lf 1564815) (lf 1564815)) (node (lf 7047012421) (lf 8265123235300205346880) (lf 7047012421) (lf 7047012421)) (node (lf 136904835915945) (lf 1004421477716131914) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391803) (lf 7969759143044550311974) (lf 3391803) (lf 3391803))) (node (node (lf 8633913990596238000266) (lf 7084306414808068325404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839151123) (lf 1044912086343999500) (lf 5839151123) (lf 5839151123)) (node (lf 16443662547) (lf 666609714423037964) (lf 16443662547) (lf 16443662547)) (node (lf 3375481) (lf 990889780731052082) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 945864778902454328) (lf 1204359)) (node (lf 59927477723173) (lf 7084369465202851627036) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852417093) (lf 909832138022010900) (lf 7852417093) (lf 7852417093)) (node (lf 8121147479) (lf 945832893065134092) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 981891932693938220) (lf 7748542345840383574084) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 1008900880973807660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1004413778718703654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 8560136008302017871892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 963883583041880142) (lf 118754504278096) (lf 8043618171440365453450)) (node (lf 516155) (lf 1135030259721961518) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 909834889686761540) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 127550328602660) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 119852807602192) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 9298276019115222040654) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 14966161488) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 8117540261217354580006) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1220741) (lf 107215269134352) (lf 134148203872312) (lf 1220741)) (node (lf 7583686701) (lf 8855419025868775440412) (lf 7583686701) (lf 7583686701)) (node (lf 103366625961301253300994070) (lf 1044916484390510612) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926621122665) (lf 990868890010124300) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 107215269134382) (lf 9002983993249698086980) (lf 12013707411)) (node (lf 33539064487979) (lf 8855301941074556616748) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 1004410480452206634) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 891794097328144404) (lf 1056863) (lf 1056863))) (node (node (lf 121508719763613) (lf 1080983770423492698) (lf 8560280160873489334360) (lf 121508719763613)) (node (lf 565315) (lf 8265069186607118663734) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 107764958199876) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 1098986069003108388) (lf 3490079) (lf 3490079))) (node (node (lf 819747502366670982) (lf 1116994970222805008) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1695823) (lf 9298276037806919712880) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1098993770618060882) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 882798990822244394) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384583) (lf 107212853067804) (lf 882808886426894396) (lf 1384583)) (node (lf 7583834129) (lf 1116985074618056744) (lf 7583834129) (lf 7583834129)) (node (lf 6510288983) (lf 122608700391460) (lf 6510288983) (lf 6510288983)) (node (lf 136905641238745) (lf 81369229459476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838659603) (lf 138551552344110) (lf 7969939304621831503942) (lf 5838659603)) (node (lf 9224227824150619963546) (lf 927841584031383598) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 105015306485810) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023615) (lf 8560262109091584475156) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 864776894657298448) (lf 1319067) (lf 1319067)) (node (lf 6912925767) (lf 9298167921729048674362) (lf 6912925767) (lf 6912925767)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 1098993765584617508) (lf 3244337) (lf 3244337))) (node (node (lf 15570641062) (lf 1135024762163740688) (lf 15570641062) (lf 15570641062)) (node (lf 7583965263) (lf 1004410478438940684) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541480) (lf 120959097733212) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309923) (lf 9003001993354556440618) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7453250302387237781643) (lf 878301994170105896) (lf 9002956967253887303740) (lf 7453250302387237781643)) (node (lf 12685041813) (lf 8265105207707556298792) (lf 12685041813) (lf 12685041813)) (node (lf 51133398278219) (lf 122610311200804) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 846758097833099284) (lf 16980598971) (lf 16980598971))) (node (node (lf 1777813) (lf 1116999922454822970) (lf 8117513259410799607882) (lf 1777813)) (node (lf 12685107357) (lf 981890277923356718) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 122610042732600) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 93462246801444) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 1134999473395925008) (lf 6509830173) (lf 6509830173)) (node (lf 5973352517) (lf 9150593972437638709312) (lf 5973352517) (lf 5973352517)) (node (lf 136905372803241) (lf 122609103372362) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277117) (lf 891803990382542886) (lf 3277117) (lf 3277117))) (node (node (lf 4094009387) (lf 774704900902060060) (lf 4094009387) (lf 4094009387)) (node (lf 102158438020456222074355730) (lf 1099000914021089292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 765688905285795852) (lf 16846315731) (lf 16846315731)) (node (lf 3473785) (lf 9003001997752602951730) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p29565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ce2ac8584a3d7060c8f551f18b86170429151ef8652039c15251ed82fe12c48f5c4cb0de646dc32591e98fa21fee3fe87faa3cf132c0bf84b109c541fe75a90bf082e42da833cee92186108489d440b8c06102a7cec6ff0d613e4673b8f9d08423e42751cea320fe1084833440b8196102a8f2c6ff0fd2475c29151e38696168c29142dd864e0b728f0c18702d2052a8efc0c1081947768ee841908223cda8eecf5b084a3cd28edcc7f18e6104463c51d989aa135c20351d78ac215743724269833609a28eac24b1609474e1a680c10815474633f82dca39f473c73084191cc9473e21984211eb91fa637f87e8a39b0d3420551cb81ce0aaa8e4c3490aae0db28e3d09b214a0f0485741c1833a15640e04337864a0634184833685bf0c9c16f51c58b4601f40fb51c3864a062419a51c183fe385a19dc70f067546fe36986c90cd546f6375869ca37703a422b51b9833201ac0f4472d8f961cb28dbc46d09c546d6387819106710c3e1878703067146b637783328fc714bc3f151aba2f61d0a8d3c06b03cd1d864028760a343091412d8998a33f467c29b85332191467e79e852f1e7d103e065840e853f0c8414f475b902a1d6a095c4cb09ca04ac8cdc7cf0e63203439846798cf619e429141c3833a070a8c4c3250675461e3c387d58fae1f52710c67702160b223f4c5c10dc91e6626a83270d121b920a7c191067505360a6815f029d1c6629681a8874f14948c3904d0a7a3c74809819500760e9c0d5919f1e391c5610f81aa874f461c826853b20a21c6480191a11fca17bc3a187150f321d8429e9013209e466c710833f1e3a0654288850f0a1a142c8d583a7083e4624820902f081a164423e8399001a01ac1358fb3057a08940fb47198e8e1c643f49187209a14f48098f1d0a76414482785250d2a087c2d891890b2240ba8d0d187209a14f4809853b20a210dc13f8e8a8cdb19fc37246698cda1b2c334519d8dfe1aba8c8d1a30e8d462621b8431083e3a2c8259041018246228c5c6930b614626287850d083e46428c3d04f1e3a46848ce85670a8246242c89186a313468481780731c4201f47d9859323120654292918b231f463c3a351a19e3a075c78e91a11d1600dc8ce9051032a14940d487470e321fa48d69013209e10d48da51a1a3421444287919d20a23c748d69013008200bc058904f032a149428580bf1fca17bc8db91a70e861c543b0826b057a46e40fc8fb2a37346e48ce90512342144428791ad2026010401780c12082106c82581e1076208aa8dccf1d233a41448d091ad2026413c288850f008200bc05f8fe5016206542f78525236e469c3a187150ec209ac15e826905221f6c0609041068a142c28481f71f66164c2838547038a3e0a8d3c195233238840d281fb043e469c80151b783ae3c728ccc195006646628dad04b07620eac7109037205e46ce11091b18ba646be2c885aca35b467482891ad007e10dc74551ada342467482885110a1e00bc8d5c4371d16107c0609040a353061c08151a78282026209dc099026a04ec0bc51a586ee404a8d1c7f50fd14686029902106f640da8cfc215209d467629f9013070240da8cdcf1d044200cc82881950a4a06ac19f850f0a1a1d0c38a8799086e10c420f8e8b20964104060840d08fa122481780690b220e628ccc2210355465631b80f305510e9e8ca83a7205d46568ca8cfd19fe00d401c8e211d16460e0379182a32f0e048265195867e14942848065005200748ca90510a76413c8268f1d0b220ddc8c4902106da0efc1cb87990e2a1d0c3f381a70ada16b28cac41f208246548c9d19320414656014850d004a103423e833f0a4a1424032801d06da0efc1ca87990e2a1d0c78e904f032a46240d5519386e640da1d3c50d005200941d3902106ee413429d90510862107c8259191a082122420643a78a1a14240148025003a0db41d39037081a0e04820904d083e14ec828518f8e321fa48c2518d838e018a8c5cf1d006606aa8c3d04f1e3a462429e904d0a4a14240328343206e174c8c385ad22ee0e5a8c4c20904423ecc0388e20a30f00a400e83bf07820db481051858baa16b28c1c06d230303ec07a8178a2ff14dc0d5517982fe05742718739102a1f32395c7ed0e5545d632a865b0dc91ae62e285e48bd319f424d45b380e2026227bc4d309ed16be2d984fb0b5d178e2f186cd0bd102f62c885b0817702f405d81788d6f1adc36486b8800f001c000917887af13641eb4755a2ea1d528bec8050f311e3638a878ca2f720143aa4005800a00042c981e68fc71a542d847b581d205e238dc71b0f691c5e38b87e28ecf1c6c3b351798b220e5a3a8c751100e1d8a3acc71d0eb145de3cc9175900a1f9a3cfc8070ea11c7638e879e8e9f20143a75173868e0d5a3abc7650fea1d5a8b8c7d30e4f1fc439340f181da03c4017516f81de03ac01740e581ca038c0174339864a0ce28b6c67d0226126a8b5c4d5073a0f5a8b4c775102a20228b3c215042607f470b4e079eca086c703516584023ef28b1d163082210948085163a02610648205161833a008c28b81c4a2bf0e1483141a7832a069a8aec6d10d92044416e515990a2244441f824b117d21468ac88d3048e21428adc24904be265a8acc24904be20ca02cc05500b205e28abc24904be26928aac413084a3b5a8a9c1850665) (ReplayFast.packedGroup 6 0x1e9a947c11702f14a3638784f4a5171b24366849d251305ac1eb5287a46204ba942c7350ef54a0e0218098890f0b2c24387970ef54a060b5849ca4ff158c02e836ea4fb00fc8bc802ea4f7468427152798b460f5a90ec67d243949de398812ea4eb039c0815273823a0b7213cc1eb04f149c63e387cea4df1f34273526d81d2116a13cc279005d4936083924ca4d70434087802ea49b0bb492652698d961b4c35a47258e4a1faa933c62f0dc949962df83c88bfb17f43725263831249863868338a4bf1c5c3a2525d8f0e1f54273525b806a022292cc5a103f1495e3a181aaa4ab041c173812ea4a705ec92885bd85da16f2928c4b30dda1392927c703241d493633a82caa49714fc8b947b589ae1ed2924c70b2315491e38685e6a48b1fcc3c252438f2a1f4a06bc0d701a600ba920c1e3059548fe3d587e0a47b1efc221523b8226487291cc0a1079548de344849e903b1194311c35b0c4a038422145bd8cea041c18f84b30dda05fc26587cd0f9e1dd439887f305960b24096812f0d3e1a7440e80670b2617bc05985ad0fce45ec3b087db03ce09a431185bd0fb948d607382a8a4670ea41db52318e6e2042917c1f9045548b60f0822aa45701440e152298b6a17928d3d1a709c9489e2ac81c2a44b130427a518b8316462a911c113093948863398486a43f1e5c407521d873a127290dc533243308848cc9203a32216c203fc3a100fd47ee1ce91f7823a1a2424e51eda33604ba8f5d18709c9479629d8584a3970d6c1c451b7a2f2018a399c1090ce60fd424247278e4e1cca8d6c6730909469e34f91a18fe61f3a19dc3250675462e26184f4a2ff06248c45179809a013c0bc5153831a462283fc5c50bbd207e37684b309c51df63be87d8903b1a74297869e903706748f2413b808604ea40cc4cb22f1205630f91fa901b11b48f5480b8652472a095c17f0255201e23691ec900b3e3483f47fd8de646da3fac52f23151fc612692028fd313348fb467b8cf61fa23ebc25d23411f2e18e91ac8f9316648d3414f8e16053a38cc03722fd0e6e0ca871884cb066c13241a3832a068a0f4c19903d1079e0cc81e686870d0c1cd44e589961392150c321054106e60cb81b8836b065c0da41b7832e06da0d9c19703650e5e1a18396858f0c7c1634237864608da0d4c195035106960ca81a4835706540d5426b833609aa133c19b04cd1e2e18e915286670c74199436386820d8a1ffc34507fd121e2668486879313441e4473d8f161cf23c4c78b0f111df63c5877c82bb1f5c0ae47b98fae1ee239ac7d70e691eae3eb87aa8f2f1f5c3e447298fae1ca23c0c7d70f2d1d363c0874c8e4b1e0439247698f021da23d6c7cb0f591c8e3e587228f6f1f2c3db47ef8fe21fba3d4c7f10f511e563f887948ebb1fc43ae47bf8ffa1efa3c9c7fd0f251fce406880a8f8f20343e34777901a1dda3eec8150fb91c4e40a87128f8b20543e247bb902a1eea3d1c8150f451dd640a87748ed720543b547ed8fda1fca3bfc7ed0efd1dce3f687728f371fd43cd475f8fea1d7a38fc7f50e3d1dc640387708fb720143ed4011900a00423d8c8050f611b1e40d86c6902f207c3634813902e1b1a3f0c81d0d8d1f7e40c86c68fbb204c36345078fba141a3edc7db0a0d1d063f085068e7f1f7c283415d8e7e057239ec74102b91ce639e815c8e271ce40ae40118e26004238ac1950a5e1c52162c31f05890b2618f82c885970c7c1654485899a1212220c4cf088110fe267843e8887133c22143c789a20f1a1e5c4d107950e561a1839487330d0c1cc439386860e4a271c4cb09c5137e26584de89c3132c2705155885a4552902c1852409473e19391ce86af0d1c1ab45e989aa17a219dc191067546ee26b91baa3c7067c8f151d1864e47428efc34d23bd46e62cc91b8881f180c20751998a664662710c31f1c41485e29e9172a2db12fc8b643db89b20f6a0f8c19f03e107d60cf81f483e7067c0f9449789aa125a1d4c34b07510f5626c83d487a713641e943d989b20f62153c329054d0aae19482aa880f0d3420342e1864e0b8216dc32705b50b6619382d8838b06740e241f7833e07da204c34d081106fe0ce81be86df0d241b7445b89ae116a22cc4d708b1115e26b8456854b0ca415242a986520aa213ec1a104f907e60cf81f886db0d241b6436986920da21b5c34906d510361a6840c88a7135c229445589ae115219ac325066913ce26984f2a42b17148b5449f89aa127a24dc4d50935126626a8498893b135424e44f189a613c2277c4d309dd13d626984f486e30d241b851d9869a47628e2c19f23890c3e0c4830ea32b0ca48ca473b8e7605723e1c7d70f851db63fe876ca42704440a34f919cde3e42908c1890671483e0c68338a41b01540e1520b8ac21564332437180ba158c1b852098a2e008c0e15207865218b407382a8a40b132c37d84e2a407093c12889c89f1b3e3420a842f08563aaa7c6cf8d0846107c7564f8d9daa10dc8584e738cfa12fc359440b869a102a737ce6f1ce610dc7c64e6f8846107c737520182fa0b9c8ffc107025947f621190b2a3f71bcc26791f707ea1f143e38815101a1f343de91b702a611028fcc17f0fb204b439bc78b0e6d47de085867707ea12128e7c67f05b53ce68e78f351cba107479c44e78996139a1abc04106ad47d626b84d308f5)) (q (ReplayFast.packedGroup 6 0x1a3430d4d518a7602642c085131aa1358e98282811a7230aa6a5c009036534e620f8c469a5b07240df4d0b9982309469c8bdb1826342c0fd8d2d1976330c69f858b037e07248c78d278bb2349a696d3051a5a342c0f084231a8a0a041144d0b837e072419483250e5632ec0fe82311302293454c8a9504be2a842bf8aa3055e33ca660d2ef0a3609fc6608bdb19e6342c6618cbb040a330c65d8d0b1a96354666182289a9706fc1928231065a2a62660c283260a3302661c327195533066608dbf082603fc6ea4cc18856107c07f8da6984b33046128381070603fc6c64c259982330c1c08c2499873304982842107023612660cbdb037e0734660839b034a00dc0fd8c130e5609fc97c4cc18e8a1c5c69f85d5037e151c0e68567035a1b8c36883250ae233046a282811a1633cc2f081df065a29d2660c64519e5324e11081a698c301a423f8398837f06fc6b147f5804a09f20dfcc61037e1fd46498d971a96327410a8cc31aa2164c1bd8cc09aa306fc2e98c610a5a463a661cd971a96327466185931b35352e63081bf0a5a1fd46498d6b1aa2352c2e98591231e07ec1048bd31981463e0d28de9a32216b26b5c1bf06f631843fa8d6b0b22366c0fd820917a6330a6cdc1bf18c214b48c781a49b2f06fc0eb8c609af3075c0d34d638fea06fc6498d6306f6366a0dfcc6126321fd40df81c7264237a42998d79034a1d1c8d185ad0bb2365a990d3190fea31840fd81fd17a633426bcc5930b22334464e8d78a63f08f41298b0298c34c6464187f5192631841bd8c68a63b17dc8e6531b8a7645ca98cc3290fea07060ee81c0995b1a5c65653118a3607e2987c65f0b014c26143828b0a761ab49844bd3864e0ca40f98bd303e14c365268247149d4c0638b8570a5f332ec1028d0aa5df0c9c194925f817e09f26f6c489080d32ce2fb91d29963497c2b84cab80e207e2653c1450451329603380849943144c0e24c9d864e326e2d1807d03f1325e2cc8396992b1f0c2214c93865231362b1805d0389301e6038c4d1baa19146e54c4d8c92191c6f64c0799fa340c3218d0897a7144c00e81c48feb3134658853325f232543fa917d0fce324c2d847f5994e325c62687f500662f4c65892f902da328436c83ad093a32740008cab1936301c1cc847f194a477c28683568feb32c46538c97189a1fd45e983ad193a32546568c93a5de08246494cad8a6606ac8c880bc992b32846558c9b180e1a4c64a47f5a5f231342998ca11956326c603822123321d1c8d185b10fea325634b8c95050a32ca650cca1260231346538c9707560ec46588c9d17a614cc97c8033233201a41f3c7430e961d1c8be872323460e5c04283e70b59329e6508c9b180e0dfc07f8ca69937328464d8cb3086e325c65892f926024c349748cad0e8e468c62685372617174c2d64c9b993632ac219930e99374c2c98885090a7614fc6568c97084232941bb8c9b262f111498ac05306dd4c2e988930d0e8645f4067832706ae325c2108ca50bee4c1414386ad261632b41bb8c9b088a101c8e6847d0912009400f8c9d06de144c0fc8c93262701ac2cc8398a623329c216930fa5d6325a986d301189a00dc98681aa8fdb1d2c39180888c1f1d243f6860ea603313498092ef83f6313439592eea61b14cc658530b8a7610b42108ca7194a4c2632f93078bee186a982c32706524c0e065860304f948b6040922ca60307f464952ff808e485a97cc59325f2324a97bc1a30e3e02123abc001000607a43ab826a8e570c9c97b47218e421cac06852fd8a4e461297dc06701114be6193858b0b2207e403e8c9c8e3f1c7c3a352f780e207c297ac7450e2e1d1c8d1852d042a17542d684ff0ae14bce22291d2a5e300fc92552ef996208845e952ed808e45ca975c53f06ad4ba629e8356a5cf17dc8ef41bf865201440df52e5863e19d43ee529d82c605ac94e52e38e1a454a300c7050afe17822fec6010bf94b8659a83eb13554b7e33a869ea5bb09dc06685f705154b6e0c780e909e61b2c22c52d98c3e11a432552d78e1613da96ac169093d499605092648f831b2c36d85e08f5301dc03683b68793060c04f83c909cd1af604f87c10f761ea43e683cb0d7a4b1a969c18d06694b4608e86890935468637691a0a59f1c1c3335225831e1c0491252cd820e4a3633a82c88323064494652cb8dda129427252c98df64b1e0c183eb09cd0a8631280e105414b16259812ea5871d343a052c18e1246228b7d16f005e09bc15452bf82fe042425391eda3da138a705c21b042a382a8d2c21b042a3802712ce2504263c82729cf6f0426394a726c21904223dba703ce07042a084c726504da09a469481052bd81e6116a95dc61f0c994ae60868146a56f03240628178a56b48d4073827f02054ace18391c2a563044417f8146a55f0c9c0888178a55b044416f4b9da55a0f841f68b9ca55b27bc1ef89d2a557044c1d1849ca5531b242f2527983ea171c93c407f814601fa948c0e125214a9e3bb8784a54b2dfc1ee8b688b130fac1ee89d28b0f161c2848588a54700f404c52a18ce61a7a1e4c3c9253f1ea43e9529d812e051a710c7751c414a6e0798458a53303a422c51a189c6468434e5297813e027458551a78dda469a94ac34d06961262949c11102954a46312829ea5170e9408d849ca47b0e7494547a7a47a) (ReplayFast.packedGroup 6 0x318420a8dc898c31b3c36e8cca9847310461192f119c5308e6348c3b184630bc6748c450a4e1644630917d0fce4612677c033035533ae0ec839a99d3084c6024ce381020eea66cc64b0ff61f7a63dd1e90ca11ce63df87389883336469e8c7b1882311c6db841301fe373a66cccd11b6e4bac6f886cf0dba10546658dce99ab164423f839299a3135c26a840923b2005c2869172999719948fa4cc789aa1364661c07d0b460ea2660c6ad098d32e626b84d9188532de15482ab04e232360de8522990703642634c7b886e10846f88c691b6d31be11881b6988f135c26a8c4698d317dc8ec4c4781821022621c05306d530f6344811d05bd30de0ce81de9857132c257860b0ffa47a43264c1f8602474260cc7050cd519b637f866c8137026c0ae4c13a3320f9e034859107cd303e3498c0d8b5e1fac604c74d23313006115822f05fa07e25fdc06901092fce089849e97d301a42c8839697cb1b4c3658be18c321ac25ecc63725791d5e0f5811905b113f605c826b0ea206aa0f4c75709fa06943a1917b0ec207a23abc2670eae1d9c3a481a284cb07240d341e984ce0994281800d03d12f5e29c8d3897ab1bd427cc3330ed219320f2c14305ee06fc60081e519b62f6c6098c57006e02cc65d8bd509f208c40da47518ec21d0a27cc1bf039633ca0dacbd70e8606a427e84f904d21d440da4bd78e9e1d846604bd585ee336c0df829319e528865108cba979f05cc0b2810283cb30040a182f7037e05cc0b2803b0a7230245eb8bcf016607945ea8bd90526072c0d487430e9e1d8413485010bd617c40dc8be90092012c5f08103064e11141b791cd0a2600940fc41e5816614e401d8421086610b421b8be917e62fbc5fd85f717b206fc14981cb03521d0c3a7876122fa09a413285030a0206d40dc81e50092012c5f0844506d6101c1df847d09120d0c5f24c09837e06b437186d118ae30246068cb7084210cc2168ce319d2339c66c930919de072c67585e118dd302629c803b037e30246348c19086610c420c8425187a311c6158c310a7617dc32f861b0d1a303c62181cb0412164c90181a89833302463481bf06523064210842d086e307c6f18ddb1b5a371429d85f70cbe186c1898d011bbe0a4c10482311529307e6048539007634b40d4874322f61d841458145037e065c0d6832706520c94356831903f608c43e48c1f1a06077c1498a52983f10dc2168421016606fc29d8c1f1a2233ec30d82930bd609a260fd309075e35ca60cc1bf186e320c62381c9085630c420f8c2b0a7200ec0df81a918f61d0c27f85430aa245f460c844506d20dbc1df801f081211f42448c1f00d60d0a641c1450a7200ec0df8327064a1ab418c81fb0356303c62187430526072c2c9823122f61d3c6a581e698f714e401d833f037e065c2f781a90e861f6c2cc83af183d31a60df81cd0a7200ec0d487430e9e06fc2a38c690dc61b442b385e1037e06b46838c6f83be08c42ea8a5c98d306fc14982310369302662b81bf035a1b8c368832918121084219842d198e332c66493091972334466a85e103be0a4c0e585d514cd315e112872a989f14e401d81aa98030bdc1434bd18e5632ea596c29305712cae2c985b08ed31e24401474184d61da43a04a21846206fa0a1c2f718b6050c62a47658d1a16c20a1cbd10eca050c6378421083e30041428c8c82871d940a18c53037e0a4c0d6832706520c945108c01086610b463d8c75028a4c2418c8c83044a35aa510c28519851d963b28c53037e0a4c1938329064a315c1438a2118de0d340608b2b1ac6313a595c043037e0ca4192819f00e200bc0e7832d00be298a510c1bf052617c405c82690ec61dc40e7832d056d050e3b28c53037e0a4c1938329064a31a462b828705122cac30a8c6f165a2ce420c82e718f6050c5104b2b98a60a1c1448615165531a663482850c2a3612634cc8d18d20a2a3b2c6391b0a314c0df82930eca330e6468c69885603fc63a4765990e2cac63785f1017210641348c7b0eca050c8d18c69050a315c50e82bf189e330c597c50b0a36186a50ec32706520c945938b2f05e62872634c5310d1a1ab462b8c69189e164c10685b098d314c43958cc303f6162c2d84b2b990e1b64368816d018217dc2068b2b18f6127464e8c4f18d20a1435a4c69864e0ca41428c570d2e0afc5974b2b8bee03042068c87064e1b8c3688329050a315c25d8c690c36142c29d8cc31906177c62785d3057e2caa6c2cc01084210dc219842d18de323463d8c751b0a1ab41434d858bee314c0df8293035a0ca430d93090a16320c6618d6b83a6313c0ef823114a5358e15f832d164d342e2ab9316998306d4280826885ef4c1417b8c5b18de3304646828308423002660c2f718b64c1420f8c6e984b08c40f34c118e9e06da17bc2f70a7214cc69f42f7a60a30946608d0b05ee2fa42108bce85ef0bdc6089305084236ca608cc11086e4c146884d518b2616b269cc03b1a5a06a2688c42d0842369c32f8dbe982300ec98281bf084210cc21b8dbf1b5a14ec2fc861b19f61a3435681cb035234446dc8747043e468c2d8858b0b26330c66342f7987a303c9828c2b1ac634e40df81cb007630440d487490efe1dcc19383290bf209f400b8025065a084417b863905750bde608832d0a760bdc37186d10bca354217bc12105ee))) (q (q (ReplayFast.packedGroup 6 0x4c644bd823913454c6611e824f14b94c2e02d844d06dd480e98f89c90476268a3f8d2030fe225ea97cc5d521594b6e97c92daa5531b5436692a8a61344742ea911ea5f3176c2ec8eeaa5b73b442ea8ecea5374b6c36691e925354bd65288abf04822a828d9c4a10d5d3d267b791b31e914b163d58800826f04dc04c4a4d949a091412e8980949b25ac1258a4ca3b34b148ec8f6ea5df0dd47a0525d830a497296dc6cd22a64942966c28105514b2e23a9298a3970d6c8e584430f761e42962c5d90baa3d52921d24309cd4af60c2923aa5570d6c22152a989821aba94dd153157d461e90291870f15497637d925d0f154a3e1258aa2a4ab009404c5251a4a2092c1248986a4a32a6491fc25f130148ee2388c7b09cd48763918bfa8117188432840878116000404351c980a64722901c253049e29d2563c3e5158d293e527898704b625aa527c25d04be293a3f7c11105b917763e987ef0bb947ce55f91e9931e476e1238aa0a3b3176c7ab51b386ee3cf28d8c05306d946ae54882f114e9085e8d58219042e38328d5ce0304363cba8c7c7dd0fee19325f0c6d50d9a2f828c2c10d019945b68b6821903fe3f3a8b6d07704063ee2877c533231d13f62f884fc9ca71b549544ca589463292705c533236530ae3748c2a9beb149c9854df183ae4bd235ec3e10d790f261f283c89b5b382c729481582fe4b12233c467102921d643a8dac9a2305fc6884c938066324a6f3c037035119b6193866c9bc714c405e4ddf8a4e46c2399c4ab0e651ff626587fc9b57083c6d54d9783ba365a6edc70d2311358e0778d629bb311d496d4dcf85da4b326e4c4bd255536fe0bf92509b7b12ec90e47c9897a48ea0ccc1990f91053e192814e8e33065438c478b8df61e2a19bc703066d36e626a916c9b6f0dec1c08f309b670e141bd8f4290eb090c11e88749b6336c411d824110e936c64418239113136b64148239105936ae033859303cd367e1d080a307a9366e31b929a9b2f14ec32f91f29b13154c2aa86e4965b072c5964c2b88da30aa6c2c4e5253e0f2a6c1c113093535fe36d86d50c0a47c26bcc5170a1e16025cbc05b06d527460b481610291273e4e889cf07c20fb45cb49cf93a2273c1ef89e89aef166c1d449d187d60fa41ee89d09ae3156c1b64d6b80ae05e26b1c1bb0555350e1f08b669a730ddc1c08f409a5b34b41bb8373225534b6877838121b906de2a381b697af2f5c0d28cbb041234fa688c4a709c5340e26584cf175534062e3852299f712dc1ce8ce5a47a13d40af8163093a1b541eb4cd78bf2186a667c07103ed332e26a928e996b1c248a94ca9882e10bc2168d4918d234c2652c45f0fd249c42704c9182fe04b263fc18307ca4b2a63cc17f025d31960be9254959f17bc134440f959e0df42078d11159d318605a80b319c9311e1bd8d2a881f103c2b380ff187531169768c3a97ff1bcc95f4bed832a1c648d587c8881f2b3c1bb840f18d22ffc01b852d17da134c26b8d31082e34d467b81d90352311497a8d42881f2fb406784d709aa311c6a484231a620d34207828a988f0ddc5674c458c7211ea5ffcbed17fe317c21b8c9097ff2ffc6348c7297ff2fb42108c5e97db0d5c286853f23b22fb4648842318e52fb656783570a1a476429f8c4507620eac5f684231b062ffc6fa822119692fb62968bed1ae236246de83c11a7246ca622cc451bce108c6d84c45886a10746e14acf99722b3c6aa4c0b8ace1782567ccb90ace327c1c28acf1a3930163a5872d01a12b3e5678ca88e731ce42214acf8d9e1b749758cca949301c40fa4663959e29221b8c3710cc630121b8c66306e231046058c4723b631046058c7f188a318462f4c45988e10646394c0b8756317c07f838318f12b3e5db84a71775198e6208d4b0e8e468c109852d06e2331c3318c0b18ca3112331ccc7010208ac37086cf0bc231046a5874723461d2c3918213006614b43318acf19ae33ec6524acf89a613542ea91850b5e2b4c5678593094a333a632c5932309198e37086cf0bc2310462383ab193e340469843719882198c61d8c650066084c6a5874b0e460dc46bf8069010a33ee0558d9e86e3310429680330426352c3a2871703ae175469683711a06360c2b8864319f534b62c880691a59353e3a68d4b806614b41098d789a0334ac2ed8d0098c34bc46304d018156135c26a8d0099172d441258aec98cb31946454c678ec2099a632c21b18ca319a65ac5271b4a32d48d88d3d878234e63f38c6da2fa2fa2632cc410a4e31b48d887e722fa2fa41e08cb918c934b626984d50e961d1c39191a3011216c4683c1210d1a131a681cc471ae200fc681924b1a45340e20980ff1aed34064f183f513b533a629681a6993f0ddc1c08cb91aa930ee6748c40984748fc1e546639882308c3318c3b1a02327c1bb8c169a03312c668841b185d33a6614837b193f32e460e4663984633a464f8d0118c2311c62086cf0dba198c6818c471a0e11fc1be8cb91aad341e26984d709aa2ec42328ba49a07340c6ec4d0199d2308c6238d011a0d34461bd8d909a0f341c6ec84111b85341e62086431a07106c6d54d018c7247d264fcc41193e33ee6308d76993f0df465c8d4e86e3135c26c85470a8a327c1b88d4e9953135c26c8ca906e2356a65ac4d709b232d41b88d6899d3308c6f38c471b62) (ReplayFast.packedGroup 6 0x225e696935c90330cec14c465385324d0c19d91f285332a849ed846f154225ac94d8aa1264a0a6432982af0db64e4c9ce93ec8ca74c9494d8aa1053206143298819112e4fb43108c2b27a24c3244bd3932535206636d939d2725194e9928299030a1bcc36a86cd0ca6280440c93930c26225c36a86cd2365225e8c382e30d6120662e185c1115e281c258918705c60b9c9ee8ab48ca74c9436d80e727a64e7415493df23e209b43ec885b112e1e24173878a85331bcc26585c30b8a170436a85b50db62a6444c889b156e0c8c291939d154e1884329829914064f5c557898707924fac1c687cd0fba4b9433b8ac3097e2aea14cc6db1132170c2e0889b0a464e7455386211532171455b80a106461bcc26585b502fe12c48f387cd0fba0a6456193e7155e041c33b88191576037407093ef15710a6631086f30b6a132c54c832323ce1f343ee875b0fa21efc25886d50c164f3c3398aaf157609d408e82e103c207d403e8237093e0a641f9840108822ae2329c6db1132170c2e0889b0a464e7426585b50ca64f5c8c78ac327a3184c9e8518f8c16463a329c6db1132170c2e0889b0a464e7455386211532171455b80a106461bcc26585b5140605fc25891e714021f443e68ac30ca61f749f38ab9155e03a433b8abb27df100422d835907ba36129f6ca95048e260a9f5c18307ca139a9f4c17d05e61f2c3b493b8a31f1ba454c8aaf154e0c8c33a8621231d4f9e18093dca727170c2e0932527264f9c1238890a7cf170c2e09325272647c49f2c24711254c369868992a7bb170436a827527b9225e44a889723e110fe1ad843ea7c7058422b53e1880236e2939c27524e54f7e8f891e710b54f5e08882ff27ad28066158621154e4d8450053dda7ae0b6c08c81f4915f22b44578522a7b72a8c56053d9848e27fa9ebc5c10daa0b7416f81a104ea07d401491f0a6fb12d49be53d584da0b729e9c19d03420a9a9e8c6d50d9a0c5435853cfa5ca19d417693cd90121a729e5c4cf0e6619cc9e4c7c710254f1e2a98580a78b15ac32753c38e6204b29a1c6cd0b9a4d0a680c5c91a014f061258a96a4df092c4c246bb813e0d6c35e83cb08861e8c35d926ea77f1b349dec18f09ed4eee13a82dca7731ba4305864ca76f0f843d353b59db2104c75953b38c224b3a9d8d1b125954ebe07092aa8ca71fec329860725754eb626383baa75715ac9d0476d8d9a1b6c3b653a99132226c29153a7869a0d2422948ab83420d343018522915322a44558522914722844518522a74b1b349d1c47509ed09c613882a8a7430abc045539f896e125a3b6c6110cc9194e31280e10daa1b6c3df876d0ca54e761389234a73719dc0858484a7330f849cbc09f0f4d4e5607884588ca7110494883f304c61812327c6530d76193a9c9c82f105a148a9bdc3591b094cc69bd8b06a64b4cc49bb8aa104712a8e4c88247154525ae4b5898ca18f431c9925391a6ea08f4580538f88d21e9a9c6c3dd15f54e2e17486752713182c34e52658faa1eac26f91e724ca128c4af838d097e27129c3c0a702f14e160bf895e992b20041ad80e11929383e70784e0a6bf11649af8452a70701d40fa5381a23a42a41bb90d49fb7127c0b4845a9e0f3f6c783537f81421e9e07087a6a6fb1a74918d23102594dee3058b04a4f749ec96f50c783fa08547e747a786b618943d34fdb83fa08547ed501da07640741bb900e9a5b34b4863837b21354de62b7838aa6ef15ec2f1516783e638368b38e0ca6eb271c911c23b134112fe25f922295372adc1238a9aa61b2a941238ac292d72af41238a9e849f1bcc2734239849e25ac986824d04722662986c987048226024b5c24f12d625b411d8972849f4c34127825904862a62986d30d04a608f452b5263860e498a9b9d12b03ae3d629b8c0e108814dbe36686db0cc947e68fc84e49dff466c2714e0fa33631e2700c27d051508061008e0103fa383a100c21304023bfa558c2f915614db602983d4a6d708fc12b89a4a6d30dcc79d45dd87d217729b3d36704ae092c54f5367934208fc4c65365896e13ba3d3c7a707954d8e69c8f54a6c312cc1799186a6bf03b4206535d9a5a42ba69ccd391e654d6e1368c1ea6b3127424b8117239947ae37d91eb0f1517762b585dca6af480c92891f2a6ab11c41ee925c8bbb11c42ee535388ba13da2eec6f70bba139a9a8c0c702f14d3e2a88362a69b08c40cc534b823a0454206534981e60aaa9a3c59121dd4d0e8a99342a68b0fa44c65343a40649429a0c03b035130466088742800b164c2d687e70fd645ec3a68005034d4cfe0c18471267b139c8b8d171015d4cee29d828ea67305f417987ca810f00cc043871f8e3e069a099ccb50b0d04c6098815102654cde01b81a6a66b08541098e30a5eb12cc6df919b02652a863669152949b09445268a51131e090c5504a4f8fe2293c97a53318d9a454c9985333818e0a2a998d20325354cbe166828aa65b29d41578a669df3076c0e78ef8a64f2c8411e89eea407480c12a8257047e2662706d3271c1936ce7a88db31ec504de0378136a63305141d94251a632095c11f825112d94cae7ab821b1c091fc63f88255047e094452b532980ba070a783cf6504063c1a706cf0d04023832993c21b040637fa992cf5704063c12991c3330ed21942990c14501314c7e3108c2aa633)) (q (ReplayFast.packedGroup 6 0x16048ab85670d8e16d49c989b50c420abc91d82a108ba4efa150c2af0c420c749ef852527420e9c40087f708ea1f0c3b589db099e0384220844306be0a8494892e50fba0d142f880b9032e19c291dd15727be47545b8818526c248ec1f4809712cd4ff651893fb849628329fcc6d50db60bf455dc26d15760b729fbcb8504962c1a954c6d525514fd617993f38c420abc98449bf8212041c4df53f186262f829a7c04b269d4aa618892a90ed94fbe8ac93e7a7a6023c04a8d62a7a326ac4dad3d113694ede1258adca57b1bb46c24b6983062da2515c6f5257928a65148ae914552da637983eb24752ce60be9361261218844d94b139232091c46d4ae981424eda3b4d2970ed2091c59c83e116d11da694b8ae916164edc589408b8dea4c7c3b4808a922b245412388d6a7c3212c42691f0a7bf1bd437889c8a7bb213c124883ca7af091c57353d1849226523b6c3110eda08a29cad3bf23a94e4e4d3824913e11db60cf8cab0eda148a5f6c23117d926fe4df927313c94e3658889db93b626725b8d39327192c46588824b048e2dc29c9d39504be4e4a588cafd04be2c429c6d38d13d1276e4e1824913b54ea6237937fa6fe11ac9cbcb1d048e2dfa9bfc46b13d547568ab91d526fe11c49cacb7d048e2c6a9bfc25f049611c458051d5a3aa11c44f451d588e24e328abd37f22ae2e0c1238b20a2af455c8ea537fa6fe27ba9c9c24b160119460c2938481171944045861f135d350e6a189c6a71b268412489c6a6ff455c4e54fdb8daa1b6c7ed4e0f820e383a939c2fd24e54dee3748b80a6eb0d2c1a383b6a04340dc8098373204149ee259927a8eaf0bf41368756a6a31b8c37080c326a14d763fb92d8a6870c44117532580f24bd2921d24307114c8e01d80371d594c7e37a8332a61b28bc5a782ed17014c2637a9322a28b4c242ed85d92289358e6b1916e9f3f3f5c1188f9ea5eb16740fc52bb8a764f1a917c015245d4aa62ce8228a53f0c4c3098f9ca5374e9c9ca5265845608bc18181f8a473067c1154c9588c232525b9c17f25e9172e37186d50dc21b346c493c70a16172a59ccb7316d21e9c59c4a9b8dc61b5437086cd153547ce01e8062a36701bc0368178a34b011404c518f92f20f744ba4fbd8b3a07d2541ca8b08ca2a0a696c07902f11b1e14c86c70d9a454c9014c9588de2dca54dd1d703891b1e366915305324c9436d85c30b821b1c5578a9b27a634b411d8c949a5b4c942e085c30db64f4c14c8fbd192b34b464a4fbd8db64f4c2e085c305324c9411e883f192b4e742914a9b98561b348a985c5192a094c11d8a9b0dea26544cd899d0c4211a49d787bb0fee4aec7de93b9134d3ef630392a8992b17142da8c9513322b7457d8afd07c2027c9c74c95831e1b342da8323047a26ac4e18621244a13d44e69249096e1ba44af93cb138930ae2e185c50db64ec260fc91d120a241c43288f30dd2182c268861f279d1b1e366915305324c9437186d50dc21b6c3638aaf183e202c64a8d2d1855325636d86e30daa1b8411e823b107e30ae9ce881a983f17042e185c50d9a454c14c9325192a30ac6968c1f04a62a6c4cd88310a464f9c4cb82e526a9307e14c86cd22a6325469685c10b864c9445d852327ce2bb456e8621064230ac4cc85c515f60f9404f86f3099616d436d8471258e307c3e680e90f461f741e5867706b22bfc712c40108b532562e085c30d9a454c14c9325047a08ec9ba883d107e26ac29193e7137618842e289c10142170c2e0883f107a148c37984cb06461b542da86db08e20f7440c89c301d249943f08677138a4f84200895f08b605fc258937a983f266457d8add1c4a4e345804a9d842a3ef2363c5c10b861b348a98299264a1b6c55786c71a5a2a749ce93d30a452a7614c86cd22a62abc64a932527ae0a6436691530d8e30ac14c8a9d15362c1c56e8a0d0c42307a77fc05f038a077a64ac5b505321b348a98aaf0d8e32546154e25a72e2bf264ac6f309962a7454d8999160e2b7457681830c424b9425787cd0ff92a7654e8253030a325254ec999160e2a7456e410d830e03640a5806100be0434087802f03420a1a696c8bf04a620ca64ac9a7263e2652615c9a104a64e4254dc253055e2652363c5c10b860a6499286db047a08ec41f9391139a20f4291939d13561b1c615895e8d8f18842e289c101421bcc26585c30b8220f441f852306461b542da8a9b27ae26ec0f186750d8e204c3ae8777046e0b1c165829302a24c7a615c621053208f411d89cd183f182c40385670bc52b0e1368c1f157705a41544ab98c8a450a55ad16925bd2abe55789a504a62c12557c23d0476272a550c34d25a2250a40ac4b31dfe205254ec183263d2a6e17587ef1375281e33a8673169e49cc5bb4a01896e4b424c5c2031e0126268d28e248fdf0bfc3b6c2750fdd19c6338874085330a6494d89890afe1db414c8cb52536170c2e0932527264ea24c4c299196a08e2457c3dd06b6139c94f9238903302841ee87a685330a6440c93da853311bc14c46538c4232549d0429990320a6432985c30b8a16d436d93b1131622bc9f682af1312182c912930c93174c9436d93d3273a4e4c44d91f093132624457cab7130e0f8445749898dea4fb4310864d10021f0c4c48a9b048e4ebc54e498993124ebc4c548af95322adc55c937f154d) (ReplayFast.packedGroup 6 0x5e4080845906b62bc22c4c1fb12c2194c2c488d51b7d177612f824716e223444668a1715ea16f49268107096636fc3bd80ab0e6a31e2162c6cd22a61b8c2da86db0bba245c3798183058a4fdc58385c516d635c423888af16ea1ed40809298858b1bcc36691530db6091c12f8b2314362be42e28107161a11c49aa93eb055e1f344898775246a098c16246518d8e022c11782fd045619442ce922f19364ddc8b983b6936313943e687cf0fb24b943f987890d3a18f43c5465181161b1c11782fd05c626e49a186cd22a6455c5b887290ca226c433a89d58c1611b44e9c4af234126c64d889bc937f2194123885e93730c4c11745dd8bba27ca4d9c04b0371245e5c08247163d244e59d824715d5236664d822a91ab244c12388d911aa16f457b49139226245c2de8b529363456c4dd42a185424f42393c9b11695022e393808b0bc526c6576809d271e2d224d7c84b1216091c46449ad909a232c123890c93531bd49bd4969813e02745844963966a091c5724961a72e27aa4aec49d162d24562ed85d922a1203623a81028f774fdc1238b228f4f40ec321903e8edb40dc890864522391da617e82de8e731f74972867316991c9e04586c70d9a454c3934729a7262732393c6db27de077c0288a9a85430a8412f93d68d774d4401746539466091c50c45dd964a091c5c340af8e4e02ba2e5c24912b50f26065840c85434edc59b408b8d8e1b34045815d860a483a045c6db01160774405408b879248942da815d079230ac2e2808b0d9a063c27b845d0ed215ec27a82a10b821b1c2a985670daa1ce42e586bb0bba194c51446bb8dd22b745988b33013a0f84305835b25b24b141e546538dd20c84310865307c22d8c9e584b716c9194e2ee809d0c4205ec37480810c16192c4008729015d177657d939915f9172e59d8b0716d62ba45ba43c98542022c0ae857b0d8e159c36a86cd27520f2494f83131f3a1ad411486070942067c8f888e1121a2c4c310880c87931b1c2a9815d0af6022c15083c90bba170436a85cb0ca628bc486876c8ca7194c04e86ba8ca722fc9548a0c8b97057404582a10792177437480810ca62cd497085cb15b9194e363815d0af6022c15083c90bba1ba42e285670daa16d419086210ca6027435d890b16ce24348f884d10c1612d49e7864b169e1fdc17e8a070fb91aee374808107d64cfa329cb012662201a2eec5c501022e045838b6b0de60f742e5c09d267d0f262e28081252e2dfc5c392a526fe060c376933c871b033c14542a1811605742e2857b0d8e154c2b386d50b6a091c150838d253e0c4c114819f23e222cc46085cb013e0f84615846f0f4e230a1c6c55302ba15ec04582a10dea060412385c50b821b1c2b386d50d9a16d41c68c2b031e13dc22e83c90bba18849d093f310020b8c17987c3045232ac32989b50fde186a329ca0f275e28422eecadf15c2027c1f0861f06b6182c1e592c50c950f265758b0d27322c521c6c55302ba15ec04582a1048e1b1c2b380810bba172c95483c927520e322e5c2471166172c46543c99412172c50a438d8dea06042e286d50b6a0bcc9f98ae511622b7c40a8bff0792055c0828ae3071a127c45991f107ba1aec2008ae08bbb2bac58f85cb8c420abc5b442a1848e171436380810daa1b342da891511b64aa48f88a19253e2c941508c2b031e4d4c3b442a185e61bbc1238b0b07c24a5c0c085b50db64dfc9cb876909664af495f80e906b2389458c408b82ba17142bd86c70aa6159c36a808b139626ac41e883f1382188495491f112be4a7c4e686e9054230ac4e18469275e1eec3fb860b25b10a86374846f138e05fc25984e30fa21fec948408b82ba17142bd86c70aa6159c36a86cd05421bd4045929f06263e7435a82290c0e12840cf91f1108620dc310846f0c9620043ea87c3240a4ebc9f08c2b1089022e2e285c10af61b1c2a985670daa1b342e58c2b031e13dc27a845d0942177404586530e731db44da851f0c35194e37a896112ba194c4b1408b8dea0c742e286d50b6a05f4179808b055e20d441b89ad135e47c4268861f0c164f2c9e787388bbb1bd44dc89d50ca6277a2e5c5c50ace020423785dd12d2025c4b289610b9625724b4c5c50daa05f41798b39055e20d441b89ad136647c41ee84b317fe383c39cc9b124e626a22eec9ed137227542e5c3dd0c420abc51542a1863a171436380810daa1b3442a89a513a6214c4db92a909a202848f88969253e05f44df89f30dde0bcc1508c2b031e277427b862506b6038422e8738854327ac9bf881482bb1b1c36d915927ce1b1c95d89b50aa616049f885cb22ae159c36685b50542276c91d93f727fa1ba40bd85dd16e2063c9638b3716060c84310809d19f62de427b84cd021219cc23a87e1162203840ae4e0185fa3802963c18f22ae1b1c9f893f70dd2159c36685b504962b74190862119f62bfc27b84cd0ce611d43ee8b1126624d722eec6e9136a4ff496387d10ff6177459b86212523182c32545dd8dd2092c56e83210c42177291dc25f048e06045738b2327ea285a4edc45d27290a862e591570ace16d49ef82a1139226ac4e6895f0642188491d818f0d9a16d467d89c509ee11d49e589daa477455c8ea85dd16e126d6188867181b20a3a2eec3e9099605fc6df85dd0fa21f343fd84438fba1a3c32542a18aa6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc62480411be6134426684cf00624ba48b98def0a121494647837b070a08846b38dd700a64c542228dc1016a456438d83ff083a140c6f28df507561f9c6368d80a2b31d248c681a6a0db134426591588f5f41b46a387af25fe37ba3d7c7af1b0213442668c8f1be616441c9917d0fce2cda8bfc0c1005d45a623a8b88a2cb1c2c27747afa0da351c6f984d109960eb45fe87af22b3176486cc0ab07e11ebe3d7874d2332323a860c5f107fd41b61bf80ff1bad09a62f88268862f131418b5065891a1034204862f253141462c8839884cb14e41324b6588ee2d92633c6f709c907a60e58293034607a43a1850318cd40960c291ea9f730ca431686e480bb01747dc501d831e13c27f5c5790ae6148a7e0c70b0b8a13d40b183d880b301640e24fb98ac60db27d8c63308b13e76289850b0b093e1e2ff85fb0dc93ace75990c1083a42d2165d16905953e163748675249a45a434e4f6d8bea17cc3724f5d8ce612a434c4ed785ba03343448683080d33fe17984a699fb33fc67e81789d9f18a431385229ce7128427a4e658dfa18547394e318e1245fa712d04120a2107c8094e1781ce063c316920702060a0c9674e118c6e4b2c707cb0b1619380e0b883d89c031bdc0c183ef09cd322e04081e49857114402d836e96cb18ac22c4a5d808a485a28ccdc914ba25ec1238a7483172d940c584c301b205249248d7119160534183851900c2293a28ccc2b0a32293a6ffcd890b01146602f926b0a3214442c08c369b93361412f824912d9361652b824b12e535c6383847909e532de53b897d192f097c5474c93839207547c24021803200840314c8d8a1245ca645c31101b20532615c34b068e0eea58ccb191d9d301601b8c0503512ffe28f852125ba00ba5f0c34b068e0eca5bcc509169b2d341e94b758bee101a5b5c5150b012d965b292490676480c9248097067649444c74b65a492025c5b2825f04a6476a5b2c33b012e49249019251157d2d8630f846925552d7e031804d00a60f625aac20d1e592d361b7805707ad2d2e0298062862f0c5c35b4b4986261ada5a3c5750af619e2207c40f18812cee0c7847916731c1c27b45e78e0a179a09dc09702752cde2c8821525f92cce05a80b31fd52cc62a9930e964b0c148da4b199d520ddc75b455b8692156a3adc75b26192c56807838320751eee80e87bb202e0dcc81244678946119a545c1eb1515284629c8a1093531bcc4d44b138a66324a588c63127391fbe34187ee897f19f425f4b0d8c6e4d22585c56326512c263428dc88e83066c3a0455b8ab6148a578cf87039a3c8a3beca2d0ef92bbe49a83f5127d28b65168223041a087c6ff4a2d945a380c1048e10945b08845164aeb95d642441be90aa95d70e0c1ba90d895d342041c0906095cb014c6b84ae386ea0e0c1bf90d895c320147c6842d08263b6a56fc373070241b20e1c05103852b6e1038fb8951704643b44a0b9516282c7354a8b883e10dc7304039807200ec72f4a2b94560ab41598b46946f28dc1738b5493e727cc53a4a838b22164c7d84a65843a385a516c20f04463c02515cb7f05622cd2514ca7314ca0abc5454a2780d6325a512cf5d1cca108c7b64a23833e08a250dc4131ebd28667408e93083e3a22509c52d22a12846298852b1edd157629685330a7243120e1c55d0385283e507843708424122507d01b08464042505c4211ebd282679a8e5d08463cfa503c2b3261127ce53682e713f5277e936847a93b718644ed49dd8daa1b343588be113b7184c8f849b1a65a2a3a4b4ca8308d211c453f49639e7a3f0410290648d77068435d43c98c060f224b0c067040e4bda4aec5330351245e298919e92274cac10a8e4304264caa46ad05704423c7a3ddd01d07020dec80547839c5e0884796477da2ca38c23bdced7083e3aba253c109094e32423bcc6150cc91d761ce83d484e34f4c65b40f3a7a603cc9a4827119191d6e3ad82e905e628923adcb5f05ce291a393c675020e1c9a39cc673021212b42424727a4621a7a329cdbf0efa4932328c65105d20bcc513465194960b9c5b045dd9c020a3a2c4c18f27490b1637186e10b3a07e4992807502f108de3dd825f27ed022e04586c70dc61b84366822f04560bf42ce81f9264a01d411b818f02f203e427b423781161b1c115859d045e0bf40fc8075005200749928c9b03c20b8c4dc934324721b348a985b50db6194416285dd0ca617342e285890dd21c9c18f86750e7228bc4b48b0116ce493426887790eee1d7440982370c4206b440589628e731ba436691530daa132c39c87cd0eb6128425984a5093a28b23adc18308e2138a39cc6750dd216d436d877525ca4934163862104c648d450f47278dd217142e186cd22a616d436d8b4914462d3c57684d1013e0f940bd84b3064613946c287cd06b21d6c11b81ad1016077c593857b0c421c9c291873901d23892329cb7127fa12cc645924d020e1dec3ea87351b7e02ac63c45dd8d9a454c36381fb0daa16d418e82470302097c37785dd0b8a16243298a1515e62c24926867509a21dd43bb87831012204c98f863d0d3a1284256895c8ca7060436a85b50ca6244c1f588d49227128425984a52516284a46ac67509961bbc4d846538b8a1bbc0c086e30dc216d436d8a0b15de12cc04f83e509ca4af43ec83590f121e2c1578adb01ce) (ReplayFast.packedGroup 6 0x1eba60ac44d06aa003c3d78bf9001e0d2c50383a3099613441ce847512462e5431c844d06aa1ebc3058b9b0cfa0cdc5b38c1513be10042918c1b233a161a60dc575139d305622e84d102aa132c222805d25a236e44058a3727e62cfa607c6ff0dc93036380867d0d5d281e226848f08ea11341aa800f0f5e281c5fc4bfd9ac20dcc69d4a07899613343d78bfd1762182c5d9844d069611741aa833716ee2f2426584cd12761b140aa86ff0d5e1adc5a382e3140e2a125fec44d08ee123a5fccddd086210d45d1cd3b25da30fa247c4cd099e132c5d0848f1746275e385879d831e13d2247c4cd099e275a226c4cd099e132c226848f174213a43ce8bdd9746275e1f689d68f3b133426784d10d722e22247c4d1099e132c25b839d1715113622683ab075e123c23a84cd09962f7405589e089d74f1c2c0855707b1113623a848f0f3a13ac226807b07521ebc21b841f17f211146b34bf982d60f645fbc5c517eb13342658bc889d71ebc2758d8097e31b6c1e6845a89d7123c26884cd099613ac5c88163088a0f645f5c5c517932ebc1f689e0889b123c26884cd0996113423a8b90889b11342228bc902ee1b8c1ec4bc9891e1134224844506961ebc26684c9099605e403b8475127610dc26483731836030493e444d97d6123c3ce834b06aa003c3d784d1099a1324265841f1b6a2f2423a893b17222e541d0844d08b600fc078444d889a0f3c0bc4beb8f5e107c3d78605886e30b2247c79d06aa003c3d78beb091e12241a584d10992132c25b84bb073a248c5cd8437083e182c6da8dbb179230b45cc8b950d2a19846898d8904fe18142914beb891e12243ce834b06aa003c3d784d10992132c1d584b709760e7469d8bc71a5e35044918b9b08461a545ca860b182a34345cc827f0cc218145f1cd890a452e562aa862f0a451e761d1879c97271bfc2f247e586e647246b2479d8f5e134426684cb073e2e4423984c10f1b2e4c3058b9486ab15a45f5879d0f5e1e341c0835517ba41b41c08bc70ba614a42648c6d0b5645f434a87e71a1a377c01e814503f6026408080f923650d562b48be30f3a1ebc3c683810ba614a426884cb06aa33d432281db0ae21f943d690d897d715a45f1879d0f5e0e0469b841b1a5e4c5c28a8df297c70e04007837b06ae346a3cec385070215a4699478d8ad20e046a0471b86f6346a2d8c04522e515a600783568a8730e42178dc686c7109c61943558a8637ba007c7af0a12370429e800f1bd60dec1c28d651ba64c5c6dd8c890a7a37ac20d8de107620eac5fc8d7d17fa353c3d0400f8a7a14342858525001e32141b18dcd06aa0eac2138ddc86c714f40078c850a1a142c29284d1099e0d541d683ab17ee3774110803308361a4c6da91990e861d2c3a3878d0e46468c2d885af086a13fc1f68c3f010a4bcc00483631ac10d566bd859118da1e843ce917d0e9a1c6c3f3918d1a320d546da85691bba0ee434980bd086a07ec1048c3f19a6477c8fb8cce8ad30ec48cc8bf686ab133426785ed07fe108c05c8c3f04fe33b2007c52506f60e141aa8be3001e35d421180ff1841003e2f68345099a133c2c88c6d0f421e7438e874d0e360ffc211800f00061cfc2b4895d1a8e31da5f1c5d30a1614942848c0f17d6303463685ab22fa1a4c3f38bf51c160ec45f1931717e130366ba93171a9916ae2c88c6d22ee16aa5facd5f17ea4c525f5c5d31ade1644636917d0fce382c6ef85ab17d607ec1048693076229246664355870a0dec1d683550a12303c28683ab1819303e6318c77262e31c2606c5d3181e46c41ce8c0c981f2f8c6af8221181d303698a8bf5181a36a48ef8c33886a30ca606c6930ba611145f5822118192fd66d784451b8d0d561d6837b0a22143c2928509099a133c2f6835508360eac5fa8c7d1abe08840198053236245641d0871b005e02c41ff518d843e1f8a836c3af1a4137ce20d84351a5e4bcc60a4dc19b821eba5fec4d1099a2ff2627c209189d37062848dc11be60e041bf83731b9a358498a8445083e36d26f9cdc10a1234ec1bd83851a3634cc6f7d315088a34bc07f91da9b8337046a08c5d1bde346c1bc8d331be61d0c3a5874722fa1eb48d18c6d1a4241b45ee821523d60fb42d78693231947ae26884cb0bb20fc26f9cd4118ba085438c80ff182937be6e08def1a5e37cc8edc423182937ce6e08def1be634ba8c6c3af1a6d37d6039802e9be7105407f8d329bdf37046a08c5d178e14442878525099247240298def182a00fc060802f00ca028c6f98bdd044200cc8cc83e70e961d1c6908723234601f40428cbd07da35426f9c06f230137be6e08dd7085e34ca6f2c071005d375e28685091bad3706288850f0a1a13241bf83731b8235645e591c900a6107c6d48437086230cc8ef8dc7007e0304246802f014646026ebc44506de007c8e64dc19b8210dc07f8c1a9b83142498a84451b03107c21b8d6781fe30b26a3c0ff1805323e036807307ad31b626884cd0b220e4a624c1d91bcd2ff603483948f5f1ebc6248bfd1a8e0e041bf83731bde375c6b38557262a11142108dc097fb1ebc624804118da2ff46478dd722e6142429e8def06f6359c98a84451bca3702647cc6d17fa1ebc62480411be6134426683791ace0eb46c0859107261e843a68b4b038e323c2998de69bcb10741d88de498db)) (q (ReplayFast.packedGroup 6 0x15a61aa81af01ae1ebc26884cf0ad2182c49884ef09ee12e40b1916b171d24c63d7860b06aa06bc26884cf0e022e7a317c35519f606ba2b4c355035e035c3669364822f045c017444f889e10ac21384151a6e1224697444f9a66107c2188da90912371a200c6fd0ccd0e8e1d184bb07650d5606b800f06aa0d9e1ab840486ab0d541b1c00f0aae0d5c1b14355a3620d540d7856908020d3406b800f06ce10148b9839d003234041e94405880a34cc1b98d58880b0de41bf8d1a86cf06bc1ce800f06ae0d8c2b4836706ca0d5422781af08060d3406b800f099618bc1eb8163014624c46ed89af080a00ba498c4cb0b024b045b8462f8d9a171433393c68ad306bc1ce862f0ad20d8c40dc557262918be26784cb18350d560d7839d0c5e06bc06b87af13d60d5424f816b07ae1b6c366860b0cce340a1aac1af099e132c317893112660d5400787af0daa24a41e98557174518be0d780d708a618bc36d878d8daa0f3496a84568c5f06bc317817122d518be06b8453035e115c3698543a2d6123e0b583cf093d06be06b84cd099e132c0d7848f174218bc2a184570d9627841f685e5175d18be24780d7035e18ba2a1c4cd0996150a229c45508a605c436d83d88c5f133426584cf17421b6c8dd4543899e03a45d0448f899a133c24785430bff2cec5d24543899e13342a1848f174e182c3d7448f8a8606bc06b8355001e1ebc24785ff0f1a0d945d185810c0b063c96b45ff967218ac9f1454381ae13b638084c109dd123e0c78b3909ee1b2c366870108b2380c3c6436381ae0d546e6837f1a7506be0d780d70f5e133424784ef0e0e0d8a247c1af01ae4ef40d784c1091e035c1aa800f0f5e132436686d10e0e13b4385878d256e0f641eb840906ca1604317448f81ae1ebc2668163167213dc1b1c70b0e020d8c1f68bb50c162eda1b1c9e50c16279a0d7c0d7001e1ebc26884cd099e132c5d08b91091e0d9c1b2844f035e05dc05183cf13c22c5c1f68baf06ae0d8c202c03d076d0d8e26584cd1276133c5d0834d099200bc20280c10a460d8c33d8543076e131c04b823d159906be26884cd09962e4430283d7099e2e84247844f06ca24ec1a680d706aa003c3d784c9073e148c2ff862f17ea206c5d887050afe1b947dc8a85037e2d140d78b169037133426584c90c1611bc5d98bcb0dfe3e1a317cbf91b9a0eac2158d3a8c0b13342658a06891f132c26684d11722133c5d0834d01ae123c1ec86db2531123e26584cd127613445c884cf1742035c00781711f62116436d862f07a611361cf852281af134426684cf09961134247881b17422e4406b844517d60f4a06bc44d091e134426684cb10362e4449d84cf174224f41aa800f0f5e13244a4844b06ce0d945ce83d702d6058c0bb80a313c20fb45d780d7129a19e460740d789a213342658b9101ae18148b98045029213145d9860b17621c1435c4605977218146974bb9883e476a06bc4cd099624ec49e80d6974736d420f842317452e76265881b091e1334503c4d117d62e424a6c4cd099628f45d984c7096a30b45fc494987a60f5436d817108b5206e40d848f089a003c26784cb1292281c1a68b9d17722eb44a68bc69773206c2268bb9097630525dcc44d1036123c4a48a07173a172498b4b9d899e132c1eb83d302d611146de8bac940f252440d848f089a003c26589eb140e0d245dc83d7173a05ac4a6867d093d2ee6226881b091e25245cd84cb17720fb425d89ec9773113440d85c5091e25245cd84cb09762eea4f5cb9b099e132c25d8bac9293206c247844d1842252423d89eb0daa172424f816b262a0f524f5c3d707a605ac052849f06de1b4c36485570cc925262268c210f5e003c247881b0c16132c503834913d625245ce49eb891e206c3d7860b17720fb44f5494988ee25225dcc5c5099611dc5dc49eb899611dc4f54c21801e0d54226848f1036132c1a68c21088a10041e985c51a02251642583ed1289308626784cb1842306e1e985c51835308626584cf08f6102c9038b4324fe30842ab8ced1a0a0a4c6574c21899e132c1b78057242a306e5d483ed13b130561e983d50daa4a025cdc49709321b54944481b89a2132c24784cf17161ebc40d8b9b0c1611dc5cc4c0d823a48da40dc48f089a0d5400787af0976132c26884bf0cfa24942678b8b08ba1b14264815523ee125c24e8447080205b423b8bf917320cdc5b38a3727e64c2459f82b3161a29ec0de881b0b012f8e25d8496978f10046804b9f99f62e3a247cb3b08ea1ebc24784b7099a133c5d284c10c162e9a247c475091e113467284750f5e13442678b9f17191e3626884cd0f192e761e983d7088a0d940b58929093d281e7ed83d292531a043428522889b13442678929140e0e742268b9d171a132c5c587af173f30343058b8e973b133c26584d116762e2a494ca07073a113400787af09a230545e38473181a2e7c49484310d260d5c6a04929982a1344503839d178e11cc4948c1b0746113400787af09922f346108daf17c61c2c5ce4bc798363054503839d0746113400787af09a213242658923173219845e38bcd17c630b66d78c21883e108c69b92ff18712f8e1a58be2978f13442658a07073a30545cc8c1b0cc2248c1d1834b001e1ebc264843108360d5c5e38d2f17c7124c2008be2983711341aa800f17f2) (ReplayFast.packedGroup 6 0x3c29d853f0a1200ac8d8855a805717ac2b4802b0c5e11341e681af0d9a1b2400784cb247a0e743e486a707a60f5c06b861b0bfe11440b581630e1205645dd83ed13d90566265844d00561d74364800f0c0e1b0c0ac81550d7e1e340678283050a4df416e875a8f1b17ac081475d94860fb44b2462f8bd60f3401586cd0d92003c1ce83d701ae058c0b88cb3020517fe38286ff0c3517ae1e681af00561b34364800f0cba48f41ce86a707a6035c6eb861a889b33ec1e6c3cd089913e60ee8586889b132c266844d16ee2c5c12389e0889b00ac26684cb0e1a2f221e6c02b099a133c3858bdd00561c041e68639035e003c30d84750ad10f360d7802b079a00ac26684cb17621c145e443cd879a1b2c23a80e9031e040c8ef91ba879b133426784cb17421c1c5d241af8056003c30385f9035e0f3438387010e1e113422e84750d961b1426681550d7e133c5d38b6d174a17ac27c84cf099a17fc5b6444d80560f3438787010e0e06bc00785f90d96181c36184cd02aa1afc267844d174e2db45d2901d094217ac24785ff855e48d45a045eb899a133c17182f305d228e48ae8b56891f1a74922931e889b00ac1e6870b0e0e003c2fb850d0a2a1b3436584570b0205840b884f107ae0eac22743cd835e003c2fb802b0d96133426784cb174246ec26581af099a00ac00786c502aa197422692eb0799113632e86ff0e1a11345bb43cd899a132c5d8800f0bee143428a8baf0b0215ac1e68d3a889b2ecc5d8845d16222d141b182af147a4ee43f7880316b61e24174931e835f003c2fb802b0d9a1b241ce80d787a6123c1eb402b81ae1e7401584c101ad00ae26781af0056035c2668cfb174d06be06b8cfb035d0d8e15793e8835f003c0d78639089a186c66b80d70056133426484cf23160d8c0c784f708ba17ac7b685c517b917ae36284cd099e0c9419481bf17862db45a0829327d11136015800f0a7614fc28493150ab50d8e26684cf19f628e206bc1af0c7200ac00784cd099e132c5d0844d06c6035c51d85eb0c3614fc2fac39d076517ae2fa85f71b05035e26784cb175a132425a8bcd01ae133c26584cd17421b0c0ac815517522eb4303839d23f62e6c5ac85f705da186c2f5853f19c50f462b5864a86c700ac26784cb089a2eb42668ba1001e181c361815902aa0f4429f853b20fe2ea4250839d097a0edc51d80810bd60b8c1768b59023a303420583628bd74a1c8de43d1894206bc31c800f089a00ac26784cb175a13345d086070d8605640aa861b0bea17dc1ce84bd093e303451d816b16b248541768ba907a246f2226c4cd0996133c0158ba1001e12ec26684cb099e2e8433e839d26b217dc5cd4365823a0d8e34482dc835f06bc267802b09960d8c51d8d03001e18545d684b5089a0d94179920f16dd0d9601581af1a06132c26783631476003c30a8bad096a181c361815902aa1afc34e880f0e6a0d94097444d899e132c0078615175a181c361815902aa1afc171869d07a3203c39a812f099e132c1b2c0ab13b10d8e0d784cb0056133c68180d91c622dbc1b18311159608ec5874363830e133426584cf1742044c25e814a835f33ec01584cd099e17fa06bc5c51eda0d8c30d402b81ae00ac0d743638a76177a0d7c4cd099627841f686b9175d00ae01581632745035e01581770992003c06b8f6d014605c40b5839d1b7a0f4c1a4836506c611dc31586e508ae1a1424581af07650d8e007861b0a4a142c29f853b0ad2111460681f906c60f446908d3b18ba32f463685d3041245f43f38d5087a30e041e6cdb5084203fc61f40d7805605c400786db0b92171c1e8845908b60d342fb80d70cbe06bc2ad40d78db600ac0b883d108b6003c2fb816b1b7a186c29f878c805700ac8b580d7005611343ae84450b8a1b541e6849f02be132c8c48b708a431444290861a889b33ec015c0d700560f5c23a8bf6835f14fc8b980190a4500ae1a581af0bd6035c007862f089a1034222802b07b234043c6c53b0ab51c6e29d861a8bd717241b283d88ab72ff41c0871a889b035c23a84cd099611340df8c9d178208c458b444d801e06bc26584cd127603a45f883d906ca035c225834b09921b942cf85230a76177c5e441af81ae06bc00785f70bf2133426484cb08ea03a45f88f6d065206fc5e18b4505262f120d7c0d707ae1714007850d16621334265844d175e11cc007850d1662156c00785f70bf217ac0d7455b801e1434598844d099a2ed42b7808b150d113600785f70bf217ac2ed81af899a133c6bd8ced1b6a02e41ff87b30f3631b46f540d7801e035c0d786db089a114e2fb91ba889b1b6c9d385c7001e4d7c226853f22e600642ad444d801e1e342298d00835f035c00784c907ae0f640d783650c5e1e34229834b08991e3626684cb277a24ea317c34b0a7e45cc00c844c81af035c8b541af9eda17dc2f9817308ad035e2b4800f035e17dc36d93a70b8e172406b85228ad3003c29f84538a76113e2278d33070a34ea227c38106fe37321b1cd4106ab0e046f541af8db61e3422940d78b8a132c67d8944801f035c0d7835526ca06bc1aa84b7001e035c0d783550d921ebc278815f089e1272007c0d7035e0d542b486cb0c5e003c8b984b7002613c40b0845906c60db22b4c355035e1344267856912621c1c67d8b8c9263035c1aa9365035d))) (q (q (ReplayFast.packedGroup 6 0x374429981c9034a1d1c8d183b11b8a1a5c05e431b864e326c6b98dd10b2206d40fd81b11a2a14cc65681ab1b8a1d2c3a3872323460c6c3f18dd4863714cc059821b07622fbc03485e9063630c20dac327036a332464d872b1ba235cc5f7833f8d7e36320dac1b11a2a06d40df8327057e08c454b41b5843e37420d8c0b3043606fc0b9817702ca05b463a8bcf050a33f41498dd1036a06c4110820917de315c66441b598ea06fc0b2816d02e605dc5e78cfd03960a4c1428dd50a6e02cc10d81fb034a1d0c3a78761159e002c0dc854725d2372a0d8c6df0da2199c1948aad25d2301a059cdd1036237540598ce7260a0a0c6d38421186102ce63a81b522f61d0c0598c4f199106d663a80b319920824298803b03561d1c8d181b501020d3c0f281b11baa2cac10482851a2a0afc34b84fd237237146d38d7304cf122497341b5816633245f78c75041e00d429881bf24ae45ec1188daa816702cc01d8c74816706d468a8327193635cc0d88dd50a6202cc1338bef18ea0c6e03482230b22466490c87430e9645f43918399011211f417692e709fa369a133c327193635cc2c881bf0e5631d40fd81c921de17646c640b3836a34541938c9b1ae60d3c61880b319162fbc111806902460c6a0dac327193606c46ea834f18ae2fbc01a8267186202cc19f81b50d5a0eea19fc327193635cc62b8bef04ce30c4090833f044231d219fc0b300d200d418dc721011106d662b8bef064e326c6b981bf02e605dc0b2816d064a0c640fd8c7519fa072c149855b0369099e0d882851ba906c6298833f037e065c5e583270636107c6d3930519ce17bc63a803b036234541338cc91936315c6b98bef0b2201a435f9199044248643a1874b0d1e1a448be87db0e462fa42a8854f0a96021404f8c2284cf31d401d841f1b4e4c146738531037e164c10481ab0e8645ec3b08267159e00346124267837e05cc0bb816502da0a4c67e41b198ea00ec20f8da7260a339c2f786070a620cfc0df81970db20c9c36882e30d2a087c38a86b10e861d1c3b091a31bc635cc64e8cc90b260afc13387db03622be24f6c293143927ae26b926693cf14542868584861b0c3493049e5812e4d0a4f0c5fd04f9276638585e4859f0b3c13e49af810231924a6c03f22fd25160b482dc92771c2490749318e1a483a491c68327751fde18283348feb0be419a47ef83e201d469642678bde0afc13346bf8a661afa3f2ca0f14311f261e48bd884d302e413447c781721d4413447bd8db6070c15547b38afe178a3d7d06320be0dec82e478d8aee15f4291476b8da60b723adc52105111b16209842b1c911b0e809904108423a2a35fc0330442304a163c2e9156a0b1a1b3c367212918be289850b0b0117fe7078d9a8be715fc60c45eb84de0a9227ad26b028d0bde8f885e0843717ac69f8c5b0a66086c27a82290be6079417b8cdb1976164c51081fb037e33cc1498bd70e860a148bd87611a8a079c0068ace8be713d410d8081045517ae0df81c918b517a60188123011115a62998de91625156e2c88b13006643bc3a5824b243913d60df821b18b607240fd8d3f064e326c68f85911a4e43ba10dcd3f09ea086c1018bd117b513d627a8cf30ad21b8c19292510ab618048f44569837e0c9c194832515322a9c510829303e607c466d851b0fe9156e1948aa3055e4fb227ac6e30da20c942f28a4e836706d43a1800b0e9e06ca278c65f23c913be2778ee1217a108489944efa76a10b420b90b48803185420044c989a613644e744538bca273a227c65f08f5113622684d309b2273c6ca415589ae13640aa444d8dc21b3c2f244058b9a273a1e6c65f13bd0d9e874841f21bd0d5660881a6853f12cc0bf91a0835f12a43f4413b8f8e1ef206bc285020500ae0bf91ec801f133c26684d10056035c09d916901ae04ec23a800e82b70a048ca400f81ae12dc09d802b001e2cec0c884cf09a22d8c22e86c5171a063c912818b09ea2e3c51a86cb05e60d8c25a8b3d1a2e039c96641558aae0da209dc0d7001e06bc0ad84b702aa14fc27884ef02be1c1c983813a82b7003c0d7853f01ae00ac26884cd099e2e240ad84c1031e13dc59c86cb08a6186a0add01d01ad055638084b909dd04ee24d86c909dd045e08d811681e700f46fa40d7805603cc06b800f2362145409d85ff139d04ee01580f30276132c26891b10a2a2b942678b8b035e112c22280d7099a2e4400784c902aa186c33e84bb0dca05b42f44155805604ec26584d1035e133c23b8b8a8277035c1ab40f381ae0d9c00792eb09a2132c015800f02760d5406b84cf171611dc30d833716ce2e6422e84cd1722181c362815502b61afc2ad85670c961fdc3b580f326120b8c51b811d23a24d6c131829f167d03ce01584d1099a132c5c880d7124a133c5c582af05662cfc53d8637074603ca1aac5f70be618444ef41af8056113c8e48404827700ac26884cd09962e4425e802b09a213342658b9101ae04ec2d8811322e6011c0d7413b82760ef20d7c187029104ee01584d10996025c56281af0766085426784cb09a22e2c49184cd17222494584808d012603c404b84c9079a1a2409d8c7d06aa317209dc327012e023409d814127064ab21e6c4d109962b148e28c7d18ba31441068c5902820d562198c02835f00ac6a087e506a90566943869c81af) (ReplayFast.packedGroup 6 0x2b841a38349069a477420c843108660d441a990df226a3b544d781a706ee1d0c898874f03ba3e6c025855103720a4c1418ffa970b3d0c1b98f5095c30d1c1a490b921c60dcc88d49b3996a03824d7c34d2081251619692d301c124760ee920892330d2c1a690fd08423b12449c24b11252446171832d1276038210ac215268d243613682a7054a1b4c4a245f38c5a17ca484c539034d241e4d780e0920b0d1c1a5834d2142107c87e48f38aa226ca470c347069a3e3485f88bf9dc6108489a489b8c02091c46f88db0dfe302c9d04865848e237c37f85e5107f1ecc045481d91de2f6449c4777841e16f20a9c33701c30d1c1a583b7107e2f8404080e1123a13044868153098a21940bd88bf013a45c45d446d588ba2b820a9c3ef07ca24445f8890481c303844329375012e226a070c0e102f620fa070c1530daa2464374881d17ea22fc1918bb717ee243447988130eee373c1318817020e2eb41a5834d0e7a2ff448380e111c22e1448484b7092e1b4c91a4b85917e0c8c36a8919176e1ba440e8bf517ee2434479881702a6041c5d6873d170a2ff415e81210d1a12b460f4b8597ee24345fe890702a60bb436a891919f624245b0c4ad170923ce26684d1121233ec482415397ee24340a989070fbf03a45ed41539806054c5fc86d512321ba45fa88bf064620745db834d069623cc6068909099a1f7c3df8b60980720741a6834b11e6303448481090daa24643748bb7117e0c8c5fa84cd102e2fdc4868bad0e7a2ff49e5890697fb03745ed4bf9917e24145f88911049620fa40ec34b069a19d440e4bf797ea1b5448c86e9176e22fc191834b069a132c0bf84b308d6138c3e687d50fc24b9440e4bf5917e0d241a585b50b7e0f4c4824bad917e027441f46d596762434259817f0dda008c1a3851706960d345d68c0d11e6041c17686750daa241c22f84e323421f343e787750e62373c6488263019e108c21b92072022071447082931cdd2eb659d890d069a24245d684b302fe1bb422f873324e2138a5f8c34906962e725f7c081076d290e52182cd06692fae04c8e0c97c71c8442d4bdd810204ba521c18d01ce290c1544bdb86920d3423a845497af0d241a6893922a61b2c22d4bd191d22f644994837906e2f644224bcf8de611c426f4bcd868e0d3489f9131083242ea5e5cbcb12961bdc4a84bcb8de21bcc4a34bc98e120572430c86117b221a25e3c6c906712f162de8dbe978712d4257886c978303a422a4bb98c564e9a5dbc349069a188430f88e117b2241a5daceb31dce108489c4bb184da0a225d6c54f120d2ea6250846b09c12e9e0c78d70974b0bb496f4ba386960d3433e8be290fb12f45cc481d91e619cc60689088d7b0d6c40e84650d7920ae4158259048220ca415c82b048e21f25d0c347069a2e7e89790b9083e450a36ac34d0a9d0f3637f86b50daa1adc93485e106920d341e64b9d8b8a0f4a5cdc6d313bd2e660899294913720fc44d823d117d2e465c8882f047620ca5c8c25327c92e3e0c380d902952e2628485150ae60bda5c2c6730e661ba430587c527992db6997828e96cf11c49b04b638306490a5adc2e913a92d6692692a72671122e24583b4967f03a423b810289271b942498b3e96af3a3c80b842120892b2e0c18aca968b185c3344aa7954e2d0652692e304712cfe7c3840c954f014c031803d154e014c031803d00822cf61158b1799360eda587c3032425085e99a82169613157c31b931495f312c40154ae5a152448421b8eca959b3b4c2109118959711c42b79242958f12cc0bf91a6958b01ec1d446978abe18ac98a46958d2a3be434b4ab588ee4c52556c5c515c92a9e17e822e954725340814883910620a41238878950b46cc9c342c78cea0b1a527c9f104b22e12521c6cb231128ee12c8b7c94730c440a64495891a12541da4a378912131a2a0c6170a8128d64c78ac715a528864b38247142d1d566a887550331287679b8f5b0842398a508c5f7081915762ae8a111e7a149c79d430b8616470a50cca190bb64be250cd0ab0bb24312507cf630c8a3d9a4f7ccb713de097412d89ca93df27bc12c8b82940f403c0558e1a93db404420a901a8d8b3ad42138eae8407080c770842b1ddd080e21684372291079e3628e47083e393a004c203001106de0cf8053069200f46f240098462164c0db800903cd1f8e31584568e571f5c395824304822722395c9a304b22c0a390c30525a51c5666b82868d2f1a5477881d11e3d1a560eb8c928d233c7c3218f228d1f25cc157896e8bd308bc03882288ab73d9c79482851cc5153e074862b08ee115a127c183049d152e1718211042d13f624483c8867f15e4767431b8a2a14342c041e98bee06d6244840c836318b4405412f820e0bb409740bd817a25fc12f8a78817b096c12e89cc800b082429981c90462176400240b3817a339c9828da7016637140da8c31050606c20dac0bd19ce4c146d380b3083a37120d8c41b1ba902ce059821b07622fbc63a83ab1ba20cfc6b940bd98ea06c40da80bd03d202cc10d83b1045907a60f4831b00662fba18dc1b11a2a02f466482bf036a06fc0b986d902ee1b440b2816d0d6a33f404b89ec83d305940d88d15017a332415f81b503f606fc0b9817702da07a467e40bd836a07ec0d88d150166086c0df8327193635cc18d803317de)) (q (ReplayFast.packedGroup 6 0x1c5e38b8bf110851d4e17e826d050d1d4630389b48e7f0f745f8892c8e3b092c4a947178b7e22ba355c62111c91a7e2f683f7054e0e4c2b58cd88be3498c07045ed86920d3430f862117a116ee17f92928b2f133c266892e8b2b0bb48ff457186920d344718bd9123d156e1a4834d106d1536310881c8a9315ac475450586920d344598bd9118514061a4834d0c3e188443044fb812e28e21c8c92f17b2239a153c2a707210c3e18780e0872311841c844a7882e42ca241c4111d5510064368c6511f50ff64f6842b082641221fdc187028e05a408143f9870a42621fbc32311950e5649e8c0d11f50e4e2dc88ca872311ac499846f167624da1afc24b11850d7628f850f0a3a145c43688fb1146061c06c8b0e86a72c9407043518dfa185435842a788ba0a9a163c5b9124d0ae647b8c0d125d0ade33986ef0d390a9e1a4834d178104260b786e48007000c1a381092025000e00182a703aa073c77b42a78006071c90441b38a724d02001c00103f600a428e834d06a6000c15b81f50ede1d841348f5b03fa3f4a001c353054e098c00082550476000c1ae81b306a2077416341b386a60d347ad82690ec61dc415c400386920d340d98f5b00063d0a0d9c539007606cc9a0435d869a3bdc7cd853904d21d449a0435385220a4c00081fb005214748b081f51dee07f47bb4351800207ec014851d069a14e40fe93410e861d143b0871706a644c47ec80b90be20d421a9c00103f600a428e8349069a0ddc2b890df1f8a140405c835183ee0af413542a780460d1c28b82a705220a4c0e28f8e854f0d1c1538f37069a42c41a4909504c6000413487630f3e1c5c3b888f3056e3e3c16381dd2176151429682550ae10b1e446920710fd0a9e1a381d51e6d0a6e31682a68007000c13441e7868e0d2482640038ec61e7c47940018002000c084c349232502de9c083730702439204dc0b5180902161a38349069a0d9c1bb9131083e451a001c00301360214000834d016e41ec2f685f1210a3f9c21082831d3902de0008349069a02dc86f8373222102de1a38349069a17b421080b706e6079c1b340b7a2420a14765409b80020d2c837890512320a14882408580060214000829b0a7200ec346800101360d248738373223d026e0008de30fd602dc3a681d5034d021604d83f9000600041a8833d06920b1c0ca8539007607540d387430e9645f43ed8723010a0424835837320e104261a38349069a04241b990df06ce10840f3c2851d750426084837706ba15241af854d069a0e4c23e84cd03ce051426391111b162cec3ef841f0902336449b41e7869a391c0f38421050a37ea084c34921a90216000835109420d241a68069011202141cc839702f60f84054810906ba16ec1e590df0f4a10849e142c780020a6e1a48b84816f0d347ad8421083e156a04dc5911eca164404d834d2265026e04d80b70172003400081d5084200ec27d81a70e921dcc1a1874322fa16542cc85970b220fe4001835109420d2c1a683f707f60e5426883fd065e0a6c34f861d274e24bc6068ba311ee0b1c49c429b86920d340b0818f030e1154422893310d20fac8fc409b8b220d1c1a6809b01f613ba04dc001007613ec0ea81a70e861ec420f8351094216442cb85950e921dcc1a983fd065e10841a183f90006147c287869f0c3a4e9c200809b057218e430f861b11ca4ad4842409b8f620d4c2c88505067a189414d83ff1272120c1c88f5d0022203c04d884488030d4425084c10d56138c3e787310c3a4e9c3a187b106a213145d184010e3a0fd425388688e3b0ffc30f89408d5718749d3893308022e8c30f83f512811a7e2ca85970b22128428f850f0a3a145c40987e10fe61f5434f92050d561c7426088a30626420a38ec4f7129d1aae355894f10b21c2c12f89528d571aac84143fd86860fe400180230a1e145c07082bb056a32d40c686210522462440981c50e061c343f985810d3e077c44743f98dce0cc48a980e086a7133c26683fe86870c8418e82b480070b8c4a24001869a0d1c858800107f23cdc0ca834b21420cf485e85330b22404c3b387db0e861d4a000c765068e3cdc0ca834d21620d2c8508349212a0cf485e85330b22000c1a980010ece0ff439f87b70e3a0ffc1ad834287fb17b42f883fc86a70d1c79b90bd0a661d9419e834b21420d3485881ab0e861d9c1a989af0bda0ff67f68283217d000e2c88533001a000c1fe81ab06a61d0c1ae917d06851d961a387652179244657783ed10891d9647083471e6e4c8c1a590a10a3e143c299859103561d1c8d189110eca186a488c347069642841a690b11e6e4c8c470833d0ece0d4c2f88fed05021b0c48890608ecf0d1c1a490950aa215147c7891d21751d4e0ea81a486a706542998591258606aa1a8c34715c20d4479b834d068e42c41a490950036008c03181c70836107485f8ead22c60a0c7f68ba90a5a42ec0ee8f8f06a60a4c3a9876704d12ea61a683472162008c00d8063083642fc20e8ead05063fb405c9163038e2ea4000834d068e42c41a590a108fe0d2484a85f1034a1d0c8be87b107fe0d6c1ca4ba98046006c1a38349212a018c0e381a70e861d3c1a98f8f03ba2f342a282831fda26be0ca834d068e42c41a590a1067a17c43ed859121790d4e025855103720a4c1418fec86a3006c0118063038e) (ReplayFast.packedGroup 6 0xf341e2909b0842036476043cd8dd219d418f87dd10124e2c2f843938c161ba434f43358bda182c3748675063e1f143cb88090fc24e2c34e839301c20b8c498894685870b0412a82ef054e0b0c49985ed127a23a40d7c43f027606ba161c25505de182c33a851f0a1e027430d8347069a0b0c17589d5030a036407083071d450b061a4834d17b2165c17782550dd219d428f850f013a186c18f834b0c160b0449985ed127a06bc1fa8797220243843f083c5072624945f8894685830954177860b06920d345ec82910dd219d4160892f02160b0c175869d10121dd4920850485870a9c23d80008583095428f850f013a186c177846705820bac4da889e8583119c33a89d50306212212ac09d026221cc43e809d026221cc12a818b129d095604e8943099a04c4439825505de153418f86f309460b041e687cc85831bcc153873f09bd09561a5834d0cde19dc5f989428263147c287809d0c360af417782a7005a00a428e834b069a041c098831704aa253c379817f09c61f343e7873107c619bc33b8943093e05a420080e103f20cd413e82c1025a033c4708bd7087611ea160c347069a0b0c1608fa71f5a107c7d443358262027420080e105de09544a7817f054e1bcc18b84e30f9a0f8c337834b069a19dc4a1849f02be125c1718334892f04c404e82ef062e09544a7817f054e1bcc27187cf0e620d241a68bd9020e147c287861b025a033c23d88e088030bbc04e813104aa253c0bf82a70de60c5c27187cd0fb21e241f1866f06960d3433b8943093e05a40af87cf0e620d24173878b24020abc06788ef02062f6423d43e38de6132c2a6831f079b1f7446f85bf0b7224b45f8895284ab0bbc04e8131079a095437886f512a64b8c07043cd86960d343378677273e250a12ac2ef063e027409883170a9a0d241a5834d079a24b45f88cfb11be254c4a48597128616e412a8938879b0bbc04e8131062e15345f084b71286237c268831f0b7e1f843cb87e906bf1f7c49c413182620c5e2508be08263147c287809d0c360bbc09882ed0c161ba433a869d10120c3e3ba830d9b9e098c14541318a3e143c04e861b0cea0bbc37482ed0c163e1434e880f0e6a033c09882a701fe00041038f66813b2e8c04e42e5884621fa12ad3c90fd1027604e8153868e0d2c26083b2813b02740a98255113e1a34172830d01c10b96424886504b2221a12ac849047a231a0a9c09d05de054c2f68677099a1bfc15e831f068e0d2c1d983b70942131404082550dea100439792290fb909561a58347076613141db802900360384186809882a70af4014851d068e0d2c2518153098a0eec04b81f704aa0c541e64255854e00047eb8f61041245020a9c4a305de1bcc5f88677099a0c7c15381530a02219c42f85bf0fba1f341ee84de82a7128c15382ef0ece1f3c398834706960cdc1f1409d85de0a9c1a4834d179602744a3893f08ce128c49a8bd911d6095426f87d10ff6054c31082a7055e461c32682e505ce181c453831710dd09561a4834b069a25243cf409d9796027449e82a7061e21ac8f387cf0e62054c2588c6504aa02044dc889e861f0c3c12f8848813b02741af443f87ea4dc21afc84d0496232a04ecbcb013a0d7a1f1c907076d0d7e33b84cd063e0bbc1a4834b069a119c25188450ab618841af87dd0f9a2f3c1f1894910850d7e2dc8832813b042c33b831f03060fbc65282ef099a0d7c1538e010fb21f340c18349069a10fc24b87dd0c3a116c06e873d013a141224bc5b90a0910fe1538e010fa21fec9d58152872316dc2df88d286a70d241a6861f0c420e42177c8db05de2544125885485df0d4c4a58823054e0cf41a5834d0b9a0bbc6068ba311fe2554376843f097a21c40bf91e705da041c3e6927b102a1dd43bb924c887f0d4c4a582ef17462554257851f0a1e186c1a6834b054e0d2424b8b9b17410bbe1a3834b0766250421f84c510e2054c1a9894b09462fc4495817f09c21f443fd868d054e215443082ef000221541a9894b0df60a9c1a4834d08f6277c12c8bd90db6223444d88ec90c30d4c4a586fb054e147c287851d0a2e4afc1298081137222a2270c35312960a9c27047b787821eda270c4e107ca215221fc353129625042518bf112560a9c28f850f0c362554263867310aa218463f89370fa21f341fa87bf0f8a12140ab843e90ff0d1c1a690a7086e4462430c349069a2f64476867306a6252c2518bf11256215463f87cd0f8a21842428105021623fc06c832717e2135c01182ff030e03a4542814690c32fc44958353129631fc3e683210ce61bb406c8bf112560d4c4a584cb054e0d1c1a4834b069a238443084230842429484d83c50fba18744ef4861854e23845f8892b06a6252c265834706920d2c1a687b713be18743ee83c51d4e107c76348379da6107c754435397c2130425b89410fbe0d4c49b481d883e0dcc76947b7868e0d24760841f1d490d4e1a9851f0a1e186c5f8892b068e0d241a683f50f6e204c1ad90e1086e424a409c34906960d347618ec907823ae23dbc3530e16063c07f84f686a70d1c1a583b717c2215426189510052006c04c825f06a51e962b782b116d10c360c6830c8f3f0f741f489268ecf1bcc688454d86920d3430f854c8e7f1cfc3b2c3e912a50e561a5834d0fba4b9433983948ec7143c28b92e30b01))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264703415182a2054c011c0230036018a0a9c349069a35e45ec85171dfd05461a4834d01d2116c06fc6db0d96179204ec153010b05441a6834b013a2404606894301be24e41fa808504aa0d241ad90d281bf054406f87df129d0546177851f0a1e186c12a860b225a0c5c160851f0a1e186c12a82ef0c160b0c6d08151010a0b1c1e286e909a21f7c15c86730d3a0afc40487dd0c3e1aaa15cc085013a0d6c1a5834d05710afe161851f0a1e186c12a82ef0c1636840a88085058e0f1437484d10d3a20243ee87df057d0b1e1a490dc85870bbc30586e901be0214268809d06960d3447d83f70bda303449e86730d3a20241ca85bf11950b06177860b0a3e143c30d82cb0582037c171809d0a3e143c28e85170586038417982f110da228c04b835c85870d341a4818d06721b2c4ef42c185c60b048da80e085831f7c17982ef0c16021412a851f0a1e186c1a38349069a42bc86e9119084220741ad80d910d1037e06f82c0857f0274177861d0c3e23dc0f1c26d2469062617c92d281bf0bbc37984db010a134412a809d054e0d1c1a4834b069a182c30686091202153460689430946078c3e887d50f7e06241c780df11de0c8415f841f090242441e287e0857f0d341a5809d1202303404282550a3e143c30d911310fe131c06c881281bf0d341a58901181a250c153833d06922f64136893907ea434c2208ff306c2037c3a0408585de021430583351259021615f82c3010a232c5f8884d0496251a042c2c3057e095428f850f0c360bbc15383470de60cd425782e503c61f443e787fb0fe61a841718bf1058e35e404290be866b237c5f8871d10b10b9617786f305860954153834b069a12bc0f187d10ff60b945f88335181a0d4c1e8893e866b027447e88b7049620ea172c2a705de095425781e30f9e1fcc3e887fb0de60b0c15f851f0a1e186c339869d05c60b2c5f882c685970a9c000821f1ecd0b1e17782a706920d2c1a689df08f6187436586db17b2192c9dc83db0a920abc0b1833901c10b0e15f8255013a0bbc153834b069a24b447a89250dd2303426584af03c624843e887cd0f9e1f5433987bf0ff61f143f98f5d0d3a0b8c16185710c3e055e1fa844102ae46b2161c6e9054e0c84310864b0fc24ee42e782af124e24c407042c184aa147c287861b054e0d1c1a690af2232448421080ff106d0afe12a851f0a1e186c153834706920afc5f88d79112e4e0407f82e516310afe12a851f0a1e186c04e82ef06960d3449688f50c16303488c892107ea1f7c48f42558a3e143c30d825505860b041b98421054e0d1c1a4834d057e0d9a160c25506920b0c28f850f0c360b02161c2550a3e143c30d82a7068e0d241a6841f086e0dcc1b380ff1d710b061a6837321c10afe07f8ec084ab0afc5f084bd17c20afc12a851f0a1e186c177834706920d34160860b1286130c4a782c321260f044968bf10ec90b0e305834906960d3421183f51272252406c87b712590b0628f850f0c360d1c1a690b7057e2f841a58349238e0b0c1fa84c305822fc449283eb10850b06160879f12490b061a4834b069a252442282c112650b0e1a4834b069a24842618bf1129224f442482c187de2bba15fc2550a3e143c30d82ef068e0d241a5834d057e0b0416182c70c1621cc55084ab2166425c1fa83c11272252449642c7868e0d3486190b708fe21ac25a8aa08587147c287861b013a0bbc1a3890111f2182c25490c28583147c287861b013a0bbc1a3834906960d346068c15120223d430591c6857f095428f850f0c360bbc1a38349069a0afc85b90930c160f044968bf110b20fb44a942bf8a3e143c30d809d068e0d241a5834d057e471c16084c7181a23d447d8bf110760fbc47e42c1868e147c287861b057e0d2c1a491c7096e1f7c16183f512422fc4160884885870d1c1a58349238e247c5f8891085830fb457742bf813a0bbc1a5834d0c1624046068943098e0fd41af42558a3e143c30d809d05de0d1c1a5834d057e427c852860b0836108c48082551d4e30344a183f5127203643ef84c6857f0d241a5834d057e107c1b990cc857f147c287861b06920d2c1b990d084ab0d1c1a5834d214643fc20f910a83c71bcc26f4189868e0d2c1a6909d083e43ca0a8c34b21f504c631082af0c99027604e818b02a10276098809d137e209a04ec25505de182c28f850f013a186c1a383490ec6225a0a8c18902620bbc12a886d072603843058bc30dd219d40f1872110b60bac4ea869d02a20b2a0f1c13105de0954436839310be03840f18be2831309540c48b99057e24f42548334857f06245cc82ef04aa147c287809d0c360af401680290a3a0d1c1a5834d0c1612bc83382c104fa07e47ff8fdf057e42240a083b48313128425e82c305de09541a4834d066a062430e926c831312f425082c70312231c2df85b912422fc449f42c787260384265860b0dd219d418f82a7068e0d241a5834d0fc21f7466c87d51012137c34e869905c60bac2e9894924220edc3868097146906261a4834b069a06244a48391058e23020c4c10b072603840c484a10cea2fc41e182e324c10f0e30586e9054e275434e8183101e1f543cb84df24420f0c42143938cea06145ad433584aa0bbc30586750a3e143c04e861b068e0d242f6893d099a042c19a848524420e4c4a38bf1124a) (ReplayFast.packedGroup 6 0x22920a7c14f0ec6146641480230a3209042b8414f829e1d8e41f89d8829f053c011824311051d6e11e802280b7016c6b54741823a1a2417e93d48e7f047434492d108160b7239ec5cf02911cde34d81488e6b01f42d181f48e4f0294017471d8306275238bc30103da2f9429146d580a60ba235dc5230cf6160209dc13b058500060008b88867f000419f46b380022532355c0010f1903ce00080f28d430004494469f80022e5217bc00105ed045e000811689eb000427a469b800249aa34cc001168d19e60008ece8cdf00047f5464d80021aea313c00113b5183600089dc84e300041384279800209e2304c0011ac50436000810c8be3000468045ed800235fa2f5c00122dd173e000927c8b7300048f845b7800219e2072c00101c903c600080f0805f000401745238002148a2dac56b25b116a69b593268b2f1a4c2d7457180320c1441e455b861222b21e5c1a1033a0a6a0b6c3cb076d04260b68108880305fc20042b785e60ada160c4270581153631087a48a930634521426580760992290c53b166111963eb8dc885cb1194172451f80762422167c0c7059d14762968c4881d703ac2f5451990ea008a007c00f184d145e0078d288a1f003c6cc4505801e364a280c00f1945138e0078ce089c3003c66244df801e31aa265c00f17cd130e0078d9c892f003c6b64485801e361a240c00f1b45119e0078d528883003c6c7443f85da1c9a200c6ed24f50fde019896087eb1bbc9c543e39b6e34e21e8c62727650f2e1de84bd07510f0e18388988697008c1a582470496243a1a5d3dd0045006600c81a101b20a1a013c247004500665118019004e07fc0fe83d0804f20b41e18023048e0cdc44c40198786493c00c802314460f2c44c401983f6067c0138019013228b41a5819f14ca3c3211dc023047608f441e43cb848e20b21e1c3cb078630dc0118249048e068442782890afe14821e8c023033a067c78082311de50f0e1e583c300460f4461b857f121e092c41e43d183421d6a1e6c00f1a1d0f2e1e1819f045236c401143c392760f0a1e2c0dd05490f0e0d083370eb50e560748b64859307ec013819f00322faa14ac675030a0c8426581071b7e12cc3e690250eea1c4c14a82c887230c545c7424d89561fa209dc13b0fd106be31281ae8047008c448824d1176094c418438f95b638b21b3c1fd15390d7e4c58f2e8697067c3be4023833e08a4011831311b9008e171834b10ba093445d82fd116a041c1af88c9096648e4040802318f10d7e1af89d91062093445d8259107e21e2011c73700450d8633e86b286970c441a5435f849a22ec467825f10610d4e0d0819d23dd0ade25682b6869b0c4c511434b833e025c116424d8342067412691ef1161093665a872106ba217412688b5066e237433a88d7031a376c46786f1069a0d2c0ce88910b521a6c40487751b9e0d4c77d82931e410d4e1a688d7031a376c46786f10696093445a833711ba19d444885a90d3620243ba835306bb068406c8307050d0d4e448824d116a21740fe924c869b0b8c12688b503420a2419b88dd05da2174718852086970d2c19b88dc869732d430588d6849b06840cf82f905b2057c5e382da804705fc25987d9010a1bb4272881103420bcc12687870e6a0d2c067828b0c0e0adc34e88c50cea008c45a424d85e6068499c834d116a008c46282b72542181c32385d90512235c46782fd0f6622441268878869b4ce417981a1033a2e9433a85d90d3a233c32385e311ae15fc14d8879055a22c2011c11d00450d2e17984b302fe165467f8c91116a23140828022869306840cf8301239d0d1e188828e867b111493f433985ba0b642d08a48866b195c32e86e4862f49fc584880a85e310cc210904285df3e3440286d5117d0ba602080628597000434186871fd50b06215841521650afe2138425082242da153c4ab096a12c45d942578b8a179a070ce2d20e6049474d402d82fe05f40bd89c6804706840cf868905c1006e3958518800700040b880a3014a2a8a000c2bf00460a9c01680010006006c12f84791099008e01680230006224c41740238036008c5e480e08047136c01182a7005a0004160801b068e0d2492e82e30f76197c0f3c0ff051d00b6001823f04ae20ca011c00307d20fb4426400385820d241a387bb0036000c32f82c1068e0d3407f87e48007008c16582c100360a9c28f802d06960d345dc800304fa30340f390410afe2bba001c01b0c720a9c00182c11fc9079e15382c103cd0b962df881885970afc165802305820d241a3801b0afe1eea165c01b03620d241a68bd905820a9c28783470a2e0b2c172904d03ba160a172c2c100360d1c1a4834d01fe2bbc3f2901f2022197c1bb90448597006c1a5834d181a23f4163894705960b8c17482e712a6399443742cb85820a9c1a4834b24ba461c3cf84a118290b1e23c8e168587189421f42c1803626cc195801b054e0d34428882b172207ec00082c11066153c23c88c3135a0fac96487cd0f462fc4460809f06b60f2c2da860085830a9c5c881fb00022144198832f00360d34123854f08f2211438b884c857f26cc00d42b98e0a15fc33242558dfa1de20a9d17d144d05463b88744813b18b415540858dda138a014c2fb2421006e00d8085068e0d2c26283b28037027415380290036054423d800103f6)) (q (ReplayFast.packedGroup 6 0x44419c818703f607c40888019078609cc017425183f608e44988250901b1a6c0bc4805817e00ba3f7c04d26d91fb6193827309aa00ba3f4c0e52351085e2a582168fc3261c4c182af13211f7e08b849a8fb3023c1dc807d0455027615580df01391f5e112828e8f6f0a44479409d81ce02720d1c7ed0345027604e82ab0aaa16023d9c9a10482271a38fc5371bcd0f9e1f38b128427084c38f47a59626165e8c885968e3f02ac019871f0f4908562ec82148f4b00cc5fd47a38dbe1b44333479f80f601dc227478d8b8217923c5cf1903923e023bdc1cf03aa3bd23bcc1b10b0a155440542d785ae07e23bbc24304b22bf2165c32705960d123b8c3a50931083e7848e09041e3daa3b2c119022a00ba3adc6d10bc91cf68c783e107d629ea389caeb27011b9619480e702f11b8661e83c88dbb1bcc565469f8d3e4a6a36bd1e3076d1b3e38084c109e50a5625a82948d77063c074880c8cf747bc586840a8cdb18ac23b86668bfb17f43368edb08623aaa336c41908363ad22fec77b1dd117ee03c81788b9f19d4176829e8b072dac30d405b8a660692008c01100b515c6008873c8ab7004435d433580220cd228ec0111509124e00884928a3300443f744d98022278226bc0111bfd135600891b289a700447c344c980223db202cc01100b111ce00891b688a700447dc444f80224602226c0111b1110f6008866c882300442fe440f80224aba1f2c011256d0f1600885ce878700448bc4371802219ea1aec01123ad0d360089174869700448c140bb802202ea1a2c0110dc905e60088178852b1ba49c44197820e19d40ac41758482090c4e1416f8022016c1b641558bf60aa2008c011069a05bc0aa801109b247241b9837f01fe356a0b7c01102de055426c8c3b23920dcc60e416f8022055426b84d906e60e041bf8c431ab6310414a84371ad105560ba816f02aa136426b8c4300221b3c36e8c3b18820ddc8fa866518d210846ab4175802205bc6148155052a10dc6d2416f81fe05566c8801106ea055462083830021059e02881dd244d02d6179902480231b8436785e5099200440b38d90802302d400886cf09a6135c36e847b25d219920b3c0b502ce4ba4620416799720df46aa4153a32246ba06bc1530e8502d669586e10d9e134c26c845280cf14542868582802305d426984d702ce136463492eb1a6200445ef834b1a46019c8e48d1d01ae117421e81031a560f045c580b508da2e3206bc06725d60a5469a4067a5d6310465c8c471a39004663492eb1a6205d426984d70dba13640088d3500ce305c1b891c91a3a10f414182a919ba33dc0e08c99052611ac5a140b581ae113426984d50c2a320a033d2eb002232a469a4011a5d6019c14a837100620042033c06900ce05ba008cc6925d634c405a8cb91a3a0a54207804b19ee31040cb834500221d0c28e8c5e869b327c620400d81120034068434b81ae0ebc226415582aa3552184c20916550b26149826882df348c6638cbe81af05bc26984d70592107420880d70612113c29f92ed18690c260b780d70a7e0b2420e8c4481af0b2420c841d0dae035c36784a10d6a05bc1428c1685931b5c06b86cf09421ad40b78c69059234c42198285185d0b26975816f8d9e1b5c25086af01af035c26984d5054e05bc25184a9148d05be26a84d3054e29042578a3c81af0c240b7817502ce035c06c816f06120a046348121052a310461d840f05920d2c29681cd18090d2e20e8c72861303641848435083a10cc6e18cd11a910c26625841b086230bc6688c168593135c26a80b10812318214ac65f23e905be250816f171d007600e8062847b11b48f3423b8db61b342e485c70327199c042c6170c22148a013c24704b2296a011c225027a16ca010c0190042008c42b8309062608ea011c021004608f4123802700320c14189891a804f00642ad8898804300840118085049608f412380270ee22292013c023010a08f412382950496009c00c8193060a0bf41a5882110c623c42e289d912160a761f59252852b006418883c30031021600c808506220c1c11d4085904a0a540138019059220b42b8830505fa48e40be834b107202042e2860118ca27644298731109611c43e78084852b009c259884b095a33ec423423f9dba4554757414f8e0e0f5c1e9816309ee11cc1b74027829e009c11f83e1029e008c1238902847f053c0138023047a0064182889d06760f94450423b847620b20a7c841029e213c01385190ec60f74425414f804e0fb41ef8840804f009c2e6814f047e20b43bb834a847f08fc011419d853a373a0a7c0230496009e0a7819d052a0064013830500320bf44784295833a0a54011875b048e226214ac19d029e00643ad82f9112906760a780191072067441682f90475067617e8018829f1d941ae814f004600640ce8247069a0a54182890a869b00641828862852b1d9400c830500460674123876503f6064c410834d178a246a0cec76506ba053c00c80231082212c26880a10eee06741898856833b20f4412810702fe00641718023064606840ce8dbf052a1f3441a83c50e251dde19585708ecb1d943bb882d25c608ea3bbc023047a091c3b8d2e311310d7600c802306ba08ec3b88247062222623b8c23b00320c444164765909e00643b28022829f008c00c814f109e1d961a5823d060a) (ReplayFast.packedGroup 6 0x4542248ca2d092121be20585fc882b3cfc79b84151e6921863288a328bbf177c1db416982d221ba09fc13f027205e224fc117093d0cfe352844c8187030c19f485787660f6456245fd90ae17f421a88608b3f21c4446459b8b36167a449c4030fc5076e0ed81d51ea922461b98ebc891f123c78c42c587aa0f4c0b181710589223e17e88d890e315bc4388b82911b21c453a4887a0e638fc0918ecc91070b4c988827c90ff168419a46d78a26142c36b487d810a214a439c305045d097612e8872822b006403e8115238921e641883bc906b0edc41a83bc826f04dc1de4859883244d216cc85926960b6243ac52d010d21ce12d89c6822b045401748718ada15ac53b4759954e02da0ccc1990eb24c4a11cc299248e08e2437c161028d129626d84a485971c14165400382c6000a27ac01909e920a621788288dbb0fac36e41558c060552184c533061104c637a81308b6b1bc42da486d80b2494242ec05925f9098602c826090b31a0c42c481590ba205242ac6f110a9207e0bf881e8ee3046c3b8423d8de608f2132c05904c90d760d6835c822b045476b47558a621d520fec1fd17d915a6110856890d70324832482785da3e1213cc1a104f117ae9e985ea8c1b0064306429980b20a62128c11504a1198e21286628d8b21ac41386c490d742e485f84351d5921a64348e81082e4042331c42b0cc521a6209842d1d111b5e28d86d690cf41e482f84371d350b4616883b6859f0a2c167828e803b005400e414182823d42432c9a90dda2e1a431c22b10be07e2430c41d108242da42fc22b059a08ba247c1d720750d46374848e85bf0c4c1a841ef83de08aa128c01904a20b7a19fc0c702f1064e2b98705067e064a42ec1cf037d205640a81be90b70354081485984ea0b6a16ec2fd162d09460f6825105b9170637185c081e303c422b4857a0ce20fc8fe85fc90a311ac7cf46338c660d12200c2ed080120964ec847a8d6b1bfc35a4815839231523c5c81502051dee3bd878a904704643da482188d611bc56a48158cbe0a3a3bec77d1e263bcc0e98f2c8efb1df40ec81cb1f111fc606d80d5005d1f06838906906ea417a1edc69b07b50de61bf837920150d760df835c8bbf177c83f8d768efb3dec0e690068933045c24c471388160bba363c4351049193625884af13f90fe6264861a816f1c4c1fc80b7212a0dec85d43f995c60de41fc45ed86fe465a2f0c1cb1f451706326802f07ca17b228ec51d043e14741048fba8b67128c520451d96aa3c2a248c77d2382082c10e8f0c87b71d9418c43078a12145430d42d1875212441de41ffa1b642b41bb91288177039401780bb020507c6428837906fe3cc20a0d2ef1e6504f62f78f5880031c1400087c10bc21994099c5c1010901ce5348a79055e2a4a02cc05900e604f409987f0827b4b8c03981fb047104de25b923280e704f40fd9357067607ec09e9357196a01640fd813d26ae0c940ff86c700e6383439a818d0c5e215c411938305a20f6c3da881a80e704f40fd86c700b24d5c19281ff007a04dc0f8818d060e4a8c039806d0f6a206c410413d827a016497481fb102a383209ec0590afe15ec2ba92e3155e16cc02f885925d207ec0ff80f9155e16cc0a08145027a00f409b80810042079426a851d07660e7c5ff852290b307fc0a0884b807a008404687e88b6707ec0ff803d026e016404092a30b6601b442c8f0708e21814425485981fe204497481e490af01640fd862f22cd215637986e9177514d629a8539122e3dca26bc53b0d4a135a170c2e10d0620da331c8271dd1129633184b3094a28fa429c6db0d9a199a22cc6370c1105ce36f817308b1214679b83731e85016602c81fb168101662f18058909f403c32290ae8dcb3a1c81f8437201d01660fd80590b5332d49ab4549a416199431681c480b307ec37293570b52063419281ff03f626247068dad03be192470380f90a321524168805902f11b960fd935703fe0c1c95181fb26ae06340ff803d026e01b43728073067607c43638eff03be158c410c3db10410f8e1f1936326d23d1a0f8c5b300e20bec0f844d389a64732426c3a107ad212e9c8825324452126008836e86c718841b1405997a6058c02c4847a6b2101a02cd3830a260162422c52d1809210e28a91cc908310cc2fe483f8bfa10dc833463393d618cc291483d9e660e1479d483b89522dda41cc4a3095e2dea41bc6870a4520d62448cc290670f948e64831946e0eda417c82f086610d480d482fa02a10dc82a482d88623a32415ca4b095e2912414c437086a42e2413c42d085e10a486148259d1a415421190428c6318d431885229047273c489449d8d42045c24e4821939e431a2cfc59f06892076042828a903301d405348158e6a0eda1e0c3c1102a42343239080902b191432490848f5f061c0a347098f5e2b7c83a837720d1152e07b80fd02f10f0680490070c86400a12ac3510da609521b3c06f01310d7e00c86ff0c1a178219ccd4307ba27020a5c16b02c6052a13dc6d30d921992128c27b0a45086613a8288842f24c490787090b0107fe0fd81ff042e01c40f892a302220ce401e82510032017c07281870fd908467158e29078238b20ffc1ff06be0d9c0ffc21103fe08642a58f0c902702149b74811820203e40bc454b83f6152c03881f10432084464392a3007a))) (q (q (ReplayFast.packedGroup 6 0x24c17fc111030e0bfc5c783af2561024e08883b701261b3413980cc8597171c2e4881284af4c641db402984ae0364181866100524d5a12bc147004217141658256828f0bfc0c380d90222051c04680a686070c0c94e440f881e230495842cb8cb20b2a497c117081924b61bd8f1684ab09744f4416f82de0952044d1990e961c8c3a1917d0066164403483992436022423e8d069257058c0b881028b6314fc2d849298aae247e29d930e918b247c46290011ff20e041bd8fef1fe2077c36a48c5918a4ba47f748c585163fe41bf88c482a714cc02c815304c9247e48f90011ff2249c1bd8ff0924f01442b1836f124b465462649218e8e468c59b491f83ba4ba45538fef1fe20dcc7fc491d83ba246e02891f281fb014403140f781fa03da069c0d31185231607f8ffc8e8b231447444ff962615a43a284ff260124661ab85091569245e03d88109223164c2c88fc8921f19d41768ac6914314ec32f88a10e351c960348de30e4a496a0b7c0190dfa15dc2be816e9217034c8c249098452079443048a18d4e1a8c26488a08d5f10440bc460f84f61aba0d4c5370c1e06a2348d2fb0e4a2caa324c6910c92191c7b84699a39a0afa209c699085a104a34ccf35082e3972300c53b068a1a641fc4299853218049ab46cf831e11d43674907920e28149718a0327b22562483c959049627fa394c5370e51160e29d8582920b06fc6848b2d19e123762bf885908ba1812454c4c5029921a600b801f00c5029e02680a690b705ac06646c3898a1ada2a3c3b10d6d112646e88de882b3d6489682211c891046224883286c3104445483448373151c0dc42c186c20b0420a45a181c6216a1b1c8690d85089e237836283d70bf40f5822686c30d8420a45299bb221ac5e0436b8a6614a216bc0790212168416b436986d60da40098c8c9207102c14547c98f92465229ac535233d240680a82f11d1923fe32f858691fb2c340d8847a85c30a0417048fb9e0a08c477a48f984e60a1a2b0c2a50552158491541f383e6144c98548f7a0a63a3c0928e2291eb192455c45298a523dbc2978f708a5314b429485271ee5147628e908a90e306a44ae887091e305e4061883e90474c144119302819b05c406686cc91df07b411448ed84123eda474c05927b5235e4c88059251e2b5a0e8c021005e074404c4401954a27fc54b8401153d232603680a691631074808448f846e182c8ab41db83b6123a449c64d11922a32441c24316090946012825103f1104e2098e608acb1b2c2b24841a60606f445547158e2a0a3a0e8c69b019900260e880088cc71174331423f88ba08fa41fc0791105201641f84a110811bde26d86f68fdb1a1c45840ed81da224a2cec59d27051c5e0d0880488871ba422144d78d52135a1a4c1a10fd907c61a48716828307c40a04887945628a241fc34f107d21061a788408907120c46b4277894e0f5413b86cc871f0164552899304962b620d1c03303450386070888686c310ac50d420b931a2b4c12f8abc840b082c102838e843b1c0425c8360840b08741028e1284173814782820b1e4d1e9e12589ba8c671b2c319476d8eda23a43d348eb8c1627ba474c6470c9244aa473c1832709213e42790aa8c63039c138c63104e1190e82a904b0c86414a472c2b3056226aa471c3d707aa17241b748dd91ba10d420d8ec891c3097c9fd412980a20ba2018c129006200dc70241299cbe00cc6fc40e18252038205ec0bd149e2a4246fc8dd2226108c76648dd9da6446420e912691b711fc4f148d9886e2c64448c3811121235636683d8894b0fa4252484d805e1b3442647298c1e069211bc2370e510b1664d82c48253049c0948df889cf05fc273482b905612c425a8bbc90ab05ac0b181468e4f0fac1f4897a8def215437686f7177d1b3605187268acb1b342b2485988d611bc2308baa85833d6c20f8f66857f0b0415f88590862235242cc2bf10b242fa16ccc3d07920b62160cb9f0582430c209913a907720ec5c048d7948e12a451e487990f220f2369c0351c0918ce36986db0dbe18ca46ac41b21611b86370930285b709b40f186d305b5234e17c893a919f091c4fa48cb8b1622d2464c4b513f1231e379864a867f0cfc27846b18ca225f22dbcabd15aa0abc555416f8b6e1ac2008c01102f205bc051802e8c1b1bfc30685e4918b2a641578a948bf701d42fd48c3802e4952460c093011a039207bc0f709aa4a0a45fc18127e5124e22384928c5718a431548bba39a1f92454c2d5115120be2c988b4905b20bc740882d1d2522de12382af14a50ff61fe8e24916b14cc6f481aa9167132438d48b183da1da2457c28924be0a3a328ca77048e297a2cbc5330b2e069a214c651085122b614c85e482a30aec0a881a8826715cc09988529153168434548a791aa388a2afc05d0abd22760cf889c914b11ac2308a7e8d1f1a3c4be45bd8b7a207a451c3d9014a489a450c44d0a45227e31882aa8abf2c341b48b970abe0aaa315c62b06dd227604288618b3a16841a645b3818609f2253c5f107a5120e15384af0b6510a64308b5305da2e1a11fd155047e10a4241423fa2aa129c11f46638cc61b123c1c7832115226e574837f22bd21e61c18f5482db05b443c4899886e3d6244aca0b141122367aa8e41044244a209dcb3516ee2dbc09d8b4e827b04f478848718a6e) (ReplayFast.packedGroup 6 0x89438a853f0a7604043ac432583ee08945978095050e01c40cf80e505720c0e059861a854f0a9c24141f783ee2cbc52441f7816601c40cf8303030e230401480d91f7a040c43f81f6860701c495142f788660c9215cc0b30bf607e20c9c72712f20fb45444109996a02cc084862d26ae1c141818b11058e039c0d88021051e185430b85b908a60ae460c85f3032646a4028812923e6166c34293ac85730c0c9ab8109051e197c38280211622185c17b4109816618b49ab8705240e2c4416381b100420a0c06c86650cce0ae4905920d0af219bc97f80f70a9616e41b8859b02121a849d643198166061c26a83188607481c14081b100a2059c181935685bf19fc16f46e3816603ec1e246498f9e1cc43e687750c9204ba36cc0b3030e2032368c0b300c202ea05ac4b301691a0e3a987570fe11926916924c837b0bf40de461b85a60f0c1a444f588f2186a21fc42b085a021a18cc18709e90b8617083188653146c0c989e681271cd404942518b8a228a10bc28f042e4bac74a421784a2085c028801903ba00745538e9706ea3a746cb8238842f085c128ce9f07023a6a004d17b0e9e002210bc2171d2e0dcc74d42179cda396c750881b0aae2c3419482311cf24cec10b825110da1cd40a98e9886534cec2ab8e7f042e2a9c02c825105321d12128ce5b1d4208a411785e9036e09442d18e9902a6176474d42518032148c0fc868304a10c9e1048d50864b10c4043430fa68a263a0dec0190c5a24345d88abb037a185c308883683eb02cc0fa421b8dde4b7c21f8809019e0c3a0f2c649141e3c720b9c05f00c21d920a1d2ed0a1a4bca059c325016605cc00d40b381661b64368832925d20d72059c0b3043608bc0408142816702cc10d81e501020c9c1158c9b17de079210dc6e30da20c942f29356837f017c030802e816709fc0df86e30da20ca419280b318a6315414985e5054102ce10d827f050a06fc13287490ee602cc215846f1209050e0a181e48e6f113433546f7888a4c72106c20d12c518ce36683d481e318cc078454d84862c1456e854d16011b7e5838a790486273234bc6970cee256c12089568d2f28bc4fb895f1466153450f467784b2233a272c6f709c9198636288290cc610cc8a1420d841a087c476420d9e06083479246599bae0d5a295c8eb0179144630a852a87970f2c288410b8cee042a07bc14301ed18c629891ae86a70d4c318452988ea14a21a5c1430695194e38586b88b93038c48545c780aa20622e0c0c7107d16760c288e6826f04dc0b6456382d6215a13bc34f11b106860d082768927124c269433f8d520cfa2a4c2b3116d14b641c883a823b047434487688983130435b452b862605ba288c62d0c1113de25984f39b7e194c3e781e10e622f7411541f58bf607d2254c0a70b81121e51284871cd610747af4487883610d4730447f968a45ca22bc1870e6d10ee21d8f550a563cca21dc52d0a7242aa209c2091f6908e63f8828e82c717241e985570ac6058c0ef823882c717241eb816307a6104c2ab85e30fee006a209c5c907a6158c2ab81de847308e4526440f925a3c7a1ffcc4308ea273a1b6c28b16da4c0a043ced3010e0db475a4087810e3bb476983ff070a3b8a1ffceed07fe37f47778ed30ba6104c22b83b11dd23b1c020840f06ae1424288837b1d824c5c98a8edb093211fc4f186bb0875115e769805306f63b0221dc3eb175d104e1ff83ad1bf90ffe76983ff1d8e3bb4735852d0826084a1ffceef07fe0eac77443ff9dda39ac0eb8eed1da6174c735822100822c4c1bd85690e861d1c76085030b261ec48d180531cfa16bc1c2819f00fa3b8c01780b106ae142498a931708763b6c25483fe882739ac77681c7039a04a473b440f810e178a1f8c7e70fd645f43a6800719d10db61c08eed010f39ac04392e91d6a3b4c553836c810f4ba475a8ed3010e47241b6c3731d81021e77781dd077e4ba475a8e7704ca1d1c8d1874b0f5a01640e385391da617641bf837302a635442d785ad1dc63b047638e7d0b1e342c39a8805075e37f411780ab05c6021c14f83f086bb077c1ae8efe81a32ccc06840ef81de0a92181c7050a910bfe046802e835b2f04074845706da1b6c64741778e0a199a0b2ca3111c2257a0a1c0b302ca1b449a98143016703fc0594143828611743d18173064a47520b9c6e30eb5050e0bb80ff0086050c5a581730166205459d88a482ef03fc05981430da205940218b4b02e6205427b8968828703fc0bb8143035a15fc1929356835b02cc0a1832508de23a20bbc1bf035a077a0a1c1bf035a077c07f805f00424bc410d81c703f602040a1851f0e921dcc14186e302ee1b440b286df060613cc17f8c8f07b21acc20742ff816606fc36f82fe881f46ec40d430381fe4bc410d81c703f602040a1851f0e921dcc14183af016606fc37181770da21b7c9de83d705ff472494c885911ba18e44e78cdf165a33e2165cca103f1042e0858486828f104c50e4029830e00a406c810325620084460411180420f12049c3d30b3a0f52014c187004203642078029028e028c06c830308ee0444193818700420b2c04986c905fe0f4c42489190a260edc1d981f5028a4ab217fc0d905fd024e06c8147004200a416580930cca1a5c17f83d2812703640a3802100520b2c23b83270cae13249758799080e)) (q (ReplayFast.packedGroup 6 0x10962bf808a8833000411443cd8042189c5c943c3822e0c4c48343b58cbe1484317831b09ad0c5647085ca8557194412c888282970e7c253414387c6301458c41178286045c309831501b20a1c26280d9030e0c5493491e1029616ec1e280b3007a17ac02882aa82870c540a1400f801e110a1bec00f19b10d7600793ce868b003c39d430f801e205a133c00f0fb9088e35486a504a107a60c3814913a205ac2cd41ad861e0fac1f68ad2828703644544117862a1b0a064ca510e4226c205cc6630d8a198417b8edc80af017c03087de806b14ec1e18522801f00d424080b90286119c07f800f0842121498b84450dee310c064855302c500d62208035085a120201ac00f006a0df428b4035835a003c01a80fb022d00d601a80210182010c05c806d005e015c2334117806a050c01092e7008602e40f48117091a014c2128d5e83d3050c2fb835d23a506b60078383006a117405c850f08ce155c029881b035a048e01087f0817302e4215851706ea1102037c06d00de114a05cc0b90f1e1e6c2158517006a03fc00784c3086631b42978504817310ac28b81430a320ddc2808d970a1d00d60a18035001e02e414184e28173132c26181230286088c05880b9090a07a426842238996130c0918143006a003c14283cd0446120429884df19de1d0c26887b1068a099c2424345899a133c8604123806a003c0a182850a0a120420c8485006a003c0a180c125ce0d3c00c83b5074a12543714035890200d42198504806b120401a850f02460e0c2204123806a143c0918467028616ac24284810bee0d3c2228ded076d048e1bb8480806b050c2d584850996120426185310bee00d429d842d0882197c983868d0d461a9c356834500320f34291812304461a4439284e10b46125a2d5c4210903145c215d2eb02850df697881438902050c28b842b086e184422041438286132c1d8837c8a5f0ebc24b437d8a0a130c24086930a5e050c2658431086a145c00792ff0a1e0eb424b85d50b55050e24084c30bf614140a18435001d050e21384410862145c2fa848506fa050c233437d8862145c07f844106fa4bfc28745fb8902130c300844109be17ec28b84370c2303fc00745fb875617ec24b46018c0210ac28b46018756134626884968beb107c28b84d1092e106c1d5850489a313442fa84de8bf713442facbe918121e8228cc4d1099e4d3a0e1c48d0385009e0138a7304862c0203bc0770a3117ce1b783cf06b916e63228cb119d516ce653822a8b370084030805f0db10b6e35591be83e3022c2f241e386262c4416d81f103c515e6189860c8ae30c1414740c381860a2a2b2d1a31bbd0e6e1cd88708ab7241c0be817b130d154e1e78452816702cc2d94111816604422a5c0b30f3d1466059891689b302cc2fd44d78166228226ac0b30c011046059841086c302cc1b044d3816623c219fc0b3067d132605988b2802302cc008449f8166134a249c0b31139122e0598860818702cc061413f816604fa244c0b31065120e059859a87f302cc1fc40bb816602ea239c0b309ad114e0598810889f02cc2ad433581660cd2226c0b30a310f9605984d8878b02cc26a43c3816613221cac0b308e50dc60598cca86bb02cc3da434d8166113a1a2c0b308990ce605983e4864b02cc1e242e581660f0a158c0b306990946059834482f302cc0bc42458e1612dc3ce41c381661aba038c07112e60b5c4e4816d848a2662038c0b301f225cc22e85670042272c2c389e71f3a01c4303853b09e20c942dc85570aaa26ac45082b10c9e20043ea87c302da039405986ff0cfa11320b6c0f9020221a422e89c502da11744e08623081a116c4e1416d816621a400e80211f82271c5af83d90ece00f40b5857112bd01c6038816d13ce161c4e580ff10d24ba44b981c3161a26ac15887e505ca10320e1c869038501c60b689e701fe21a4974897300e2070e8e688bb1f22072c44a4071939605b407f92e912e61aec586807113560ac4372416d9f3a161c07f8869003a4ba40e081c3123a09448e488250d7618dc5ec87c906721bfc0b643398166124c245834484a3161c0e080ff25d225cc12887e503aa2252128cd0b04a219ea192c53b1b2e227a172c0ff1f3a279c97485f50166171401088a10fca342c2448b9c85af1c1435c85e30afe2cec16b91c902ce0e540d882e514c6090c56e42e585ca2bf458086bd15f50b96172824314de1af453942e58eee29c216bc5e3004215e438285e50b722cec4e386b9138226643088b110cda26ac17289c283ef25cc1f08a6e80e30ce41f58d42800301c400081f7044a4b4c07282d38bc6006a072c9e70e3501c603880e4833f017c3f8400181ca0004038c05f05a5000605980e500e2067c00088610cb6195406a80850aa60b5c37142d59676131a000c1f7044a4b4c0cf800085a701c40cf87f08003000400d40e583ee0894072828684f3131c1d7849e81cb067c038803d01ca0c940fb84530206197432f837101660b4c16a83c308e609e41ae4453864a07dc080837103da0b5413980b3007a01c40cf802f036e014430b80850cf21cdc32d856486e317e401e832500e2067c1b8802f04fa01440d84371a5d60c940fb8869003e0894038808104de32ac165890903bd0c960fb822500e2067c5978287012a0c9402f802f04e632aa192c32503ee) (ReplayFast.packedGroup 6 0x241c4c88ac100fe041408c811b025a2acc5688e210e5d01fe26c822d09220064008807f15920f8412f821120ea3c9c27f90768177036402092eb25d20eb41d88547003203fc07d80f503720f04334901d078a05ac41580bb210e40148398f2b00be1fbc0ec873c8373006407d80f5078a0b943f8405780ae23fa005c7610e9e0a4c0e98acf001606e2170c53b05c10f367268782878f00641fd803d0fd10f0e32f81bb0aae1554183922513bd0e9e2ce802d145d0e960668b150bda0e1480b40cd874a404c81b80cd0bd90e9602083a722e5033606692e920250336066904e81e32cec4e740cd82ce40dc2ec834f00420e9c7c18f1d204200140a98557103647247d9902f05c20e7c1e783a1193649e48f1849301e20332178c90105e222c21b3c55905c10d8e289850b05c10d6e20185c8869b0d6c1e3434988162c349814345845e2d021a1c03d06910cfe1128b40864317145af431d826e44f421a8ed8843f00dc10f8cac85df082441742758d1e239413a42e18b0a01942c042c99792161a15cc1c716810036895800d215e225c1c18aa7224203fc85780870842077c19e9118801b4dcc7228033082a44ac674912d0e8e468c59b90fb075639148938415006644ac9b98ce90e961cb439182b9010e049400642b9882a44b47229373006644ac6748df101fe1db2156c03d045d0a5e190831d063e2c9a146c477239909d64be89cb055a26da101c1290d2907d674382031d0207d410192e91d0109ae0328b4084070d3c740837f07020dcc7458e8f1d06155c68581bb0fc907d602081f5038e03f607e869483eb3a3c74385e303ea0eac746838506f63a2c74192eb0cb204dc74441f59d223a1c2ed80591d0a377c1bd87e71d0645f41018df707623a340fa838507c23a2c66a86591d11080e7428e910a4e3a1c1098e5883eb3a14746802100820e141bd8e8b1d0619640298e890932236a0ddc91f00ca13c2048c311268617a4048860883471a8c353825081df06ec077419fa4ee0d120a7c0650bc5051e1eb80a5029d009e01387b312f103ce69e8dde81c72bc482c40d183a63bf2066c2fd04ea0a3202ac055119101b673184371ecd01962bd835700ca0b242bd857501e615fc01085cd038e01b402c80cd0116038c85e8ead1e6e14cc01b93370e861d2c3a387610e5a468c2d685af0a06162c2c6868d0a46051c85f9307006a17e41b18b33216203443738fed083a09ac14b41478a664cdc3a391a30b5e1a348d790a1006e165c21190b9146e42c2071c57f011601b416480f301c6051c73184371ece037c0fa40e380b2071c16480f300da4c8c2bf808b019a0194971857b0aea17340ee80e3033e0a2c1778203119622aa0cfc2e300b2147c3a391a30e921dcc29c93230b9a181c14091ef033e0fe498386e709de0d8c45a83270b5e0d0c2c7858d03460bf417082b9067e12d49e6433f8eea099c9268b290c422d7215cca2f05722852170c59d13a5068e02c8907053e25aa0cfc60700b2159c111831307861874474880712d5038e036857f0af6183438a406d884a01b40798065004218141de83b70bca1bfc26383a5033d01b6032802100da023c06a804300be00ba036c04325060d9c036834c80cb036417081870316048416492e301e615fc01081c70206038c07380e900c21fa403288c103d205a470384bd08120d8c18885b70fc20fac0a381a31c790b862bd8356859303cc30292e30afe4ea20f7c08f03dd03c601f869f01e2014c35942b9848e25920fac57b0afe008426a86ff260d04de20d841d010d03ce974857b00ae018402f810101f203cc0fa822b09b20ae42f2870b172604dc11583bd076e1b5c1ce9265098d04de2bd805700c2017c08080f901e607d411584d9057217943858b9301be15fc8e486d7026e277a0fac10100be018402b857b00de4ba415c85e50e1607d215cc0210b8a12a20fac0f300ae15fc2ba8b9300c2017c010806f005e037c729809703ea11ec263840304f107d6030805f005e0ecc07c810101fe017c23d813f08b646c499985f281e7037c0ee880b00ae11742bf856725c603fc079828f05c601640f881f50e1626444c387e1130626349f984dd230d07d60fa82b9117e0f841f58ab70ca62af215cc3e107d62b243298ad483eb0f841f58aa90ca62aaa079c0ff00ae0a3c2bf92e9019a15fc23d80f901fe4b8c06f805708ba159c079845b0dca0d6455685e50dce01644b58b630fc103ce07f805700c203cc0fa83b709fa0a2a0fac06f264103ce07f805f00420ef41d980f3027f032c145413990be0f92066c70b03e1016e053845280af365c32f853b00ae03fc27889e710d203942e185550ef20cfc21e827d050d015e32f80570e16016c21284c880b7037c2ba80210cbe14ec309844e80af15d4010865f0a7611ec02b80e900c203fc02d8cd7084a132498386cb0d92277c38a91b103ea04e4066813e83eb150c263405780ae016e1e6844080af365c32f80ff25c6040402f806108f603a42ba81c725d600842e6853b19ae10942649307165e1b2402b871503ea07ec17e831105720a9c4808f39176a016c87787430b261d847d58f7905923f520fac101004210ac1ed81f508ae0b82220c5750042197c29d86ff089e13542fb8aad13bd0f3632f86cb0db60f34264442b80de074214bc7c700b509ae135829706b9)))) (q (q (q (ReplayFast.packedGroup 6 0x244c0588a19019102c61f180550f7602641e080b7024a07fc0e5895d0e8e468c07f80b110d2108421981430ad619141bb88971c6a435c86982210bee06d431890ca82870f8c04c80b7024a07fc07f80b10866108402a810110d239044469115224606e40a141cb87c602dc09280ff016204043dd809903fe21a402a81d9215639044468425086610848919115037317dc1ca81b5011243da092ccb50249050e04c81b8824b050c0e387bb01320cac02a80b7067601648a98703256603fc0588721021e241c1f1843b078205442b590ab1c82108409291151062448a0a1c70d03e102662f1833b00b21c840d640558132178c02a40998e42026202ac09900aa006a058c1cb1631026605885e3016e01bc01e809900b2062c0d640b19682071c05b80ff00de00f404c81210042017c01780b10285072e44881ca83db01640879357066e4acc17c833b071e241c2009367121e49ba0e5cb191d4a0dec7584055816e03e408080ff00c2017c0ef808f004200bc0e582290042018402f808f005e025c04080b703be0f8c390814f038e1eec07f810103f6117417182fd0626157411b8055034a0a4413783cb0bd61d2414591570d961dcc30386e9056a0cbc05d8675038a0a7c0cb8e7316e1071618a8a208177456c57a82471379015602f806101fe040407c8a9b038a1424289851503da0a2c27a805508a60dc4263856280ab008402a885b01764c1c1ce868b066907b614080b3108201540d083af0bf9072e11282870686072613782ca83770edc11580770dae07b416885c708a506e644b8277109d050e21d814282f315e413541458d021a1416d413b860a2082006c00d1eb100268958f9900123f42096c1b9076d049e2ea809b80b2043a009c0131ee5008e4e7912c8027008c02092170276008c04d83ad221e0ec48a7812d22a2004c0208063038e008407f806f010e00bc0588de7108a1d0c0908127095645f404c908f262608947f1409ba2a244b404d837b21e1026e09d80ff004604b48968e550026010403181c70136453c1d581c8813704ec011804f8cb20c72024c179067224ba011d0c90092008c8a84049827603fc04390c9084244f468590f106e644b2011c3812259004e009804900a6013c026805121e23e942a881bb010e026c106905b03964ba429a8de70e861d3c4798293118a31bc0a28fe300460a3a106c05321e245441bd912c813706ec04380511f4a014c878804d002604ec72a845300be040482d81cb042608349748125025a026c89e912d06ae053428685290911084e82d81cb010e14d48648de708421d0c89e874f11e60a4414988c50c060b3a106c013229e485c1d5912d025a0726109910e837703fc09d414d83260c8439e413ba25a04ec8a4837f25d2432209dc13b2291051601b81c90aa201641aa933704621d0c7f1874f0f6e134a09dd151070a44b2096c5331425043e0878ad306764d5a087c5a915ae043c55f92d322a6263c171870303062b644ea86751561043e1959356810712cc2de8083025d034e35184c68013164c42e80090fcd02360dd810f01b202340a284bd07920a1a046c18b029a29cc096813b03760fcc3038021021e00f402f869b16fe03640c3810d072216ec1718281170226a45a78675011a034c017847b06b62ddc296869d243e4e6a0ddc13b031605345398021021e00f402f81bb021a0a042e482fe837704ec08781bb022e00042d941bb821e051409d818b029a29cc975812d00be00f406c8021157a023446084c501a600bc0e88b81060e00040dd8273169e45b410682eb0702147209dc18b136a04ea0b4c0d9109505360a682b8825b04b40a6c097021d04b60c582d70259043e0c5810f062204ee02c8abc821f062c09d8b7f01b21ebc08783c702d221542cd867100ae4bac089818725722844539847b0ade2d5c4438aa70f9104ee06c87af021e0f1c0b488550316166c22e8671022e044c0a684a1030e484c59f86570cba04ec90381090f7a0d8411640ef85fa09b43a9875701de010c3b2876b0bd5083e17d92d2840f083c10382090442385220ac6fb10c90c9e38688ac82e314cc19340c5818a106a071c17101c5104637e860e82c3039c2b040e382c21042068c0e3082a076406841d383ea10ac0ec81d31cad10ae73381cb1ce910961f188971632076421b90aa883b1c845a0441b88a2210c61544158bc23dc21cac6bb16ea4c742468017072910263588a5f12fa092c9718a8e83c72b0c31a81e287f708ac5a0420588460ada070c0e1029a081448343f99f2e3f3c9a690f8826b15943a34111819a10b40fa40d3812e02343f48187026a034c08843e59f1623cc84843db87d62df2103ce51040e3f721ebc05911ad04ce0108869003a1b8a02dc13300ca007497487050d721c143c682d100b50f56211903482671c1401081330bc90f061e0803b006638ca1e0c6d31e650a66010863284230a645a041ed845630040f682c480f71b34017807b07ad029605283cf02c60dba105c863035906e63d4807b80f605e2096c0590415046e324881e823314cc27f40bb894e0f542fb85f910b501fe03f92eb051d01fe02091730a4a142497592e901b202ec07f83c10cd20354144826325a6010403f81290efa29dc4be85e3192d01fe96980f501f6033c00c81c700be1fc42a584d9077208b424884a10ab6) (ReplayFast.packedGroup 6 0x16e093805b111e0eda02dd0ad024e08947df85931e66286402b81c700b243ba02bc00f16161a540da400f8356003c85585e31432020c0eb8f32801f06ac007801b0592049a007c0df0ace42b40d581271a4a403c0b392e310163e2c0e0845d00ae03fc08080f9215e05e41c587910f2a1ffc007805b00561e2a007c1cf081209d4039863d0a92003c11a8a568383403c0b38f8b039e037c0d590a92532181445241ab8132049c799900f038e424402c816703563e2c0d2855100961d0c3a783e518de0a4c7df8fe90382072c17e8225162d072e0938ea900420a3c03e90a90bd2105c85380cb037d07060b38f8b201e071c7998059035606943a1874f07ca0a4c7f482912122012c2a88c6f1f7e170413f80bf024e00842f486e283731c8409341b59432020a0d5c5332159049e5a0812700b20194087935706764d9c0d5807d215232d423883d6835701645a0812700ca043c9ab833b26ce403c1958f33038e42bc29b81a50e924acc19b8773120e0e3c6df87d10f2606ac32382ba8357159c1c54127a15a42ac2f18126833f10fc72e842f1e7d06769598906833707cc226411b82fe046a086c0bb15da1e9c05d8b5081ef03640f440e384e619fc54581be81c319a43b6915681270bc40fa407d878603fc29d865f260e01f42fb831300ae038c0108229050e032c089407d8bee038c32f853b260e015c032802100fa024c52e80e1142212ec1d1827108e61b8408680f7050d038608b88c2812701f429d865f260e015c03280210126284400b931b076a0ef2049c05700ca197c25d83b9077a0e74978922508e6273c070407d8cbe14ec983805700ca24a401080930336168c03e83a9238a12ec180873f080606fa0cdc53b0cbe4c1c0cd8a11097612fc33e928b076646941dc419b80ae019449480930a76197c9838017263620d41d984c5118505de4fb824312bd04be01983e6820b01642ec810e81831a6415f80c1017102be8c881aa815b15f45a240a7804203540df83c501431364115409f80b22f12015ca5d05fa0c441898305010200f45a58021014e1284015827f075e03fc06a80fb01ea0f140cd87f1064a1fbc8f7886b07fa006c16081d50142027c13a402b8056029e053816714ba0bf414583490bf9029e18283130622006c01082fd05c6020413f80ff01aa03ec07a816101420f141928105023e091401384150d2e11ac57c40a181be05da015c095011e0bf41888313060a0b8c04083af094200840cd8b4b003600ac06f8b9d1016027c121825905161dec5768a0d0dbe098c0568107025e4a14946409f8036028404f8a7905ae029c3748408813f091c0c0867714b22954530812f013e02ba053c29713ee29e416b8a5714de298c535817b025e10242df86750e5e188413340a18142091c0fb40a187c22962015c0210336006c06f880b052e2d2c5ce84a1005625cc4ab896f12da25c44bf897502fa19d463281070dde02842df872f033e1dd40ce826680572d2c00d8b9d014e00840cd80df10161284145886904fa00ac194807113ce090437786fb08f22c7a015c01b004209f4194807113ce1174229824108f204144ad802b004d066e02887f1038201442f582a3051506660ca819b1e21065e21f8ae4806b00d432d82e083131e6c82841658826416a089c10109b206fa054c3ad07a5020e04189fb02ca044c17180a9150e020c4fd818b151225ec339871d032e1022089c08313f6062c54480a9150e128c4bd818301b2044c53a8189152219cc0cb84090ffa11b41c9871d0c161f4453691ab0ff62944098875314cd065e04189fb005229b40548a8712f6062c5448183030e03640c98ca5167e2a020c4c0830369044e08983371521044e04189fb03162a240548a8712f624ec204830b021e19cc38e82eb041e29b2054c08313f6044c05484bd171d02a604189fb06222d02041c97b111622240bd81b91502072c2048463031229b40548a8909621ff43e7873101062a4419b8a7518ca2d040408313068902a60c481b91502072c204812112f60cec53a89f303b226c40548a8716c2094c5488a510626161c18b807f0e1102a60ff81cb0676102453a86f5024206244f98a6d03722a044bd817b08fa083454884b507ea065c1298827101e1eac1238cfb015602a40cc834d14f9083638084b90f3907fe0e584090c162a44303833b14ea25ec1298a5103e30c4c26041d98396102419d8a750dea04840c489f314da06e4540861f08c625ec0bd833327d22f543c38a910c0e1e5c0ec824d150d076610e83131681072e0e588d30035072e536810703722a0459d8a8908be12c4090897b111622240e28a910c2a0cdc53a89f30df601640a1802b14a202ac067831300fe219a0e2c17b103e466c04141b983722cec0dc833b08ea10240e285ff136107164bd817b03720cec53a81c5152212d430582f306a21b042378bd4838b1b3c0dcc1b9152206ee19b801a83732a244bd81b9111205ec445881f0f9e1cc40418a6d0313062400d41b988d62a220dac11713f5059608b8a9082a30bf410c4143a402466c902412588ea4b2c36593bc81930fdc1f6882e8133178c04c407980f2114a058c1c502c9026604c8055016202dc0dd81de813302649ab40b18bc6006c04cc1250f7602640ff832b00aa0f8c21d83c1039625743a48773056a0a440a885e3196a)) (q (ReplayFast.packedGroup 6 0x8411d40038042000a071c0210d550326010929a818b0084304402f804200ba057c0210a45029610480af061101560b28f228033206c93f81de8023014c22e80192392155c40d80110a760b8402a81670c56196c58680a50bee148c2f8848b090616943439303050d029640d85570a9e0b82008c81b0aae117400c828f007e03d45a580fb00ca077458680a50fc60c6c06a88af02e60042052c03f1696206c0ee8b0d00a603ec8e480190d66000c411828880ab4724029803f01ea015407d80030bee012202ac55710361f8c170403b820a406200bc055045e41d403f906300aa38bc0528127211a085c796803b21160f341de83b71136026402980e3084241f406486f7088a13f40628fbb002e0452071c1c716161df2052d07500fe038a02ac03d00fe418c83a80191136026402a806f00a603fc01782170202053c1ff842120fa11140528338824f10dc10b40e381fe226a06fc9e50151032e065870b0ec6007412280df00aa177a06fc70b115a1d8c59d89e7244a039430280ff10d2059c06f880b0bb9032e02091730a7a178a063caa7013102ce01180a38b0e32d400d4095959a107c21b8ec88047178c05980950bc602a40a7802102f2008c03e80e51ca608a42b982b1091621f2011c023012a0a3a021c8991cbd008e04a80a9045e03fc093800f0086053c011911f06ea2d2c86d4023824e003c01183af008602a40fd85cd014618c43f5874d0a3e053c5a581408147053c87a83751696432a011c127001e010c011814f22360dd45a590d68047031c05184a1012a178c054814f1262008c03e8e5322ca1ad401380970c99008e05180c709420254054814f0d6e025c01140c78bc602ce0b3877a812b028c07180a9018e053c04a80b3224a2d2c21880ca8167038c05980a9044a031c0a785cd027a3f340b887eb0e9a246c1328f94827b038c2f1813d00fa03fc17b413d815202540a78b4b01c602cc01d82250b9a0bbc084cfcb06ea3f0a059c0e3069e02a40a78095169602cc72f80ff0281038e0078a5d0bc5031e2f180a903f6173405192e9044a003c0638f571e0a0ebc7a5816711f61d52063c0a9029e028c2f192e9001e089401e8b4b075e038c06380cb0c0e00aa063c5e325d2003c01d80c681c7178c974800f0b9a3f3c7e3815302ce3dd2065c5e3225a436c03e8375223d031e2e682ee8167178c051803d029e2d2c974800f0bc610dc065814080ab00f45a580548147028c2f140a984d6178a051c065168208bc1fd92e905b9022633a8294806300843414025804205cc07191d08047275c449401f8082485c0188023069e18e4044917324961424292850d26de19a423b80a3004a007c1b780a901e2016c0cc91232072449c7a990d700123fdc76691250e3e0d042a285ef006e1d0c2dc87db0b4e06a2054c36f00420f645a6839d080e1fc442d40a38cd211dc9b78023069e008414680a301e24c5446a40a38012237a044c0310046492c208936f2496008c5d3834f00420a2c06a80d900120a9c07886cd22d500c60188069a5da4bfc07f8b4480634bac0cf84770816008c5d3802100820d5c97484110a12142c9b7827b262a00c4034845309360a9c46f89cf01462354054827300462e9c20592e908220a9c46f89cf058a081c1054069a5d24dbc0118ba7069e00840b580c707b203c402d88df11260a9c3b881be8063067c1ab850d25d611dc2058023005200c40b580b309f60422018d2e9004611dc1ab8509262a4dbc0a480a901e21122011c19f25d24bac23b936f00460d5c1d58b7880474dbc23b83b1069e0da42f380f10012016c1ab83ab0a4a008c6fc8e411c86381471a8e451c721c7c2118545032a0d042c887431c761f6c20585ef1c31008e1ab850d0a4a0eac1a7936f0bce03c4004847706d2008c7aa8e5f1eae3d047ac8f4b0a8a108c1a080690b223d3c2058407033204f423e81890a0d008e23c834f26de179c078800908ee00c476880230846240c88b4031869e00241d8803100b60e6c1d584790c7202246f890f6833f4ba49758668824f0d3c00440e1810226e2065c07d1eb10226110808880e71b2c223849e80db067c0368f36808f21e47a8400d83861032005c56b0ada1022004c00f00b6002407f92f1001a4bfc005400da5e2011c03992ff0cd20a2402887170bc617a41eb4009801e016c006800880e718e4039400d801a4bc407f912125fe447c88e876d1ea209fc7fa85ef019638f46f88b1281973d4488f83b122361a4c02c8728801b003431c845d25e201ce065876c801b003403940cb8a7a0d9a039c45d00e60f5c19388e880e74bc497487210bc60382006d2f108ba4bfc334400980b6003c97f800908ba4bc4005c6690eda077c2044009801e002c97f92f1225a00340ef833f0011002e13f800f25fe03fc06686071f261db47fa8f5100161dbc596400ba23a3e4c00580cc80b7003c97481da80af4964128400f801e015c2ab856706b2049c80781b9154e019440d83870f2a1f4c02d915705c242bc4f286470c8202c485484e708ea2dc202dd00f0372015c0078aa700ca206c0b38b0d1f160a841498fe900a6472401080610a9e11dc065823b1099015e2f190ab001e0084093805900ae071c85685271e66016c114822f0bd2077c0d2803d036e31343a1826f052211643b08fe905120a1c1348cb3214d) (ReplayFast.packedGroup 6 0x4ec420285ac801b0d5c286886905d20404026800c82f74ba4207417781fe07d40bb83b107aa05ec2118f1a82f7108c81686bf1c3d05e6145826d059d05de97580ff02eb1b1c0fa4173a5d2415c81e8173070a03320b9d03d25d6004c07f81f502e6409c32c8423208d05ce974837b20ad04d62938135034d05be2bb86290cd5059e18980d882970364189810e81b3012c30a816e816b24ac0a5408985fa02d2011c2ed0111008607c8020802b036400a401b8046006a039c6db00e50516285814482cb012c4f7408b8116009a0b0c2f30435054e01e83028297017c0a94015802a0c620a3c04b0a55051628d814a82774d0c5a0410f80b204ec22e814701524b8c19d8337196a06b40ce8059021e0f5c2b5833b26ce0e3c0a2881f09661f443e787930e621fd41c5814d0b9e10dc2ca40a981524d5a0a3c1010277051c2f1814700b2043c9ab833b25a632d409d9144828f2d0402c8065021e051c19d92d3031a454c19b8cb50dce05841eb9367071e06b423880cd25661fd40f68907029a1744273831f0cea173c3e6863d04cd058603e845d1682051c19b818d06760164032810f26ce0e3c95987f5120e207c3e6877501fe0c340a6c059278226120a3cb4100ca4d5a071c75d07d2038a0a2c17f02f62632016c02d0b3a06241d3413387da0fa44e3410988162252072c64311ea4534323913e81c70fac4b340df89d6273a069c07f1e4902d649187ed015d010e0258362804f010c013824b0486027e04185e300e304245a0807111de027c11480b505120a3c2e08132816b010c01382430496020c0bc804b01c9027e9fc8bb1121a156401a407182122d0411485e900960d8c0fc402782124b4c00d802702122d0406582ad029a008a013c09f0086090405a872b004e05e44e64027816a1cac06f80430482012c05a89cb01a6009c23880b50086090402589cb0dd2034c0138177103e1f3404f810900e2033413a85ff02ea187c08889bb02ce2432038c0b500860904038809e81a702d4065872a816b027c084804b1262161a04fc09f021202d49698972816b034c34a409f86560b4a021c04b016a26940218109013e24c44cc82b3028a0d7c0714145809602d44d280430212027c4988999056605e4071c9a70196037c4d08b6712b502d604f92e30086034c34a80b509b60964084804b16820d8c00e854d045224340fc40d382ce178c04f40b58086096408480b5236a038c04f40b5813e4b8c013409f883a006a021cb410e42010c52d896d07d6027c4fa80df0035027e0a280d314ae11940218a5b10f621dc4b6804b0812027c05a8a550a9209b40b0414580360424306404392da04248da8043003504265a08145028e25b4182801b0212296c021c70b0086008a084c1451682051c182831301a6119443d887712da04240cb804b02e610220a3cb41060a065c0848165028e091c5a083130dbd04260a28b41060a0c44084419796820c140a28b4105fa03220b2c145028e092c0418247009610249718885110205940b9802682cb05140a3824b01064b8c123865303ee008a0a3c14516820c44182810912e6012c20486f50626034c17e80c905c6051c02584090eea04446e7861d0c42098c91a896e828b2d04182804b16821cac232831105fa0c4c0a2816504b20aac50686df15da065c01380e38ca6038c57d4197917a22e40b9c471038905960a28b4106260bf418882e30096256c4cc89a7132e269415993390f0a1fcc044414596820c4c17e831105c6012c12082430dbe05dc4dd89cb0dd205140ba861f0222051e4048088828b0904025824313962d0418986df0dd20bf44dd831102ee0b8c044880f10121f54088823d0c42009c70889aa822319d4191877504ce08cc926410993ea27dc123895681c70f8401140d394f22984123897e819329ac52a824712e1012e5a0804b1792006a059ca7104be25da052d33912b5012e38280230d72012c65a82d7048209644cd83dd012b2cec4d0404b80461c1435c8b3b0e79010e1f086b914b100e6059804300fa4ba400780391cbe10b47a8403981c6010c01192e9009601f404a865b0aee195401c91c902ca041424182b1028e0ecc12b814501a500e60e392e9001e06cc3a1917b0a72038c0218023009601f402c80950cb6077414d85770caa00e430381650916120c08483b707660fe412b80a505de00f425085d10bae03248a9821081932f2417e81ef054202c408680c906ba18949c640e380960a1a04ac53b05c24f1c2aa830704460a1a025c04303ba071c01192e9009614ec140805900fa003c01182e1278e155c2aa81410f8206cc0888749060e0cb43bf868d03460bd40b982bd069208fa025c5f901c6122c140893b04524d5a021d2e9001e065c0cf81c703ba010c0d980950e86342c3a781a90cf606dc025855118de06ac0da41b7a1ba10dc75b41b59cf610dc7e841ab86da02520d4cf99086e39c2021d2e90086003a0cbd2e9032e003a0cfd2e9001e008c43480670b0e0a3404a419987b627220cad2eb077506260c0896482e73b2c219911a8227095412e8a3a80430084089416b804206fa01ac0210069051601081448093008402440ef804203ba0a5c021029501ee010807a812300840484165804220720a9c0210da105260108278827b008411c41278042116208ac021093902160108084820b))) (q (q (ReplayFast.packedGroup 6 0x4acc054864b0c3a1884048814e81cb039406888e101190396068818307d6038e01380a9026a12cc346818909e61f4408687fb05fa08bc077814f032e11c406bc6210262231c2b580f281a31c8408740c387d202aa043c0e301ee030c5ac80e480f3096412f809e800b012c002407588be0b0a02dc46d18f608f2026c133032500160b2800500ea044c026807500661b741f5847106b2093c3e8879326f20d3c04c404d81ca05b403a400580960134002834f006601d423a809924fe1a52026c005009a1aec434817b0066325476f8437228e4c742109130809b00cc03a803f01f90016026818f167201d402d817b00663cec03a81d50009013603a80ff020211e423a8005006605ec02681d51e750136019818b10d200741ab92eb05d204a4286804d05ca074c068848902f2047c2118435096e44da03acd85013d004e31c801280d701d403c404f8c3e118c0ab4045850221ba01dc05f0245004e2b7800a8023023c0964009813201f40a04007800e0eb41d88045069e492c00480110516102c1e491f72606009c0378126802300242244007800e011492581e6800f297402283ad021e023c003812f0022058c0808eff003e022c0938b4c800f16c40878097044a01641d683b1244a064407f805b01ae004c1b5800702ee1a4c04389110b5a1f9c3f5917d0e9a4cdc7a68f0f262612b405840138b6203fc1d88013009e00ec21a8e68809f16c400983ad01fe0ec40c89225021e025c1128059024a0dec027819b00d610d47ee419b886a4422027cebf009e3b9a035c06b0b321c640fe874322fa05dc0588399072e12b41df90eb00ba3e82092d14b086a3baa06bc059122a47642ed85d925b60f7c8868fe101ae1c62003c3ad0762001c01d407b9b9e1654131838c80e7063c23a80e90b121aec09285a100a600fc03d400b8016027a008c01100e5037e00880de803f004400f40f1802203c20ccc01109490436008810c8137004404d41978022123a05dc0110175064e0088198831b00440d64189802213920a3c011028d02c600880b0817b004405e41138022044a0bec0110b0505ee008859e82ef004411b41758022064a033c01100cd05ce00884f882cb00440b2414f80220a8209fc01116e104de00892ba826b00448ab412f8022273a08cc0110e2103de00889bc81e7004458140e580222722071c01112cd032e0088b20818700444f840ab8022268a051c01115e9024e0088b1a811b004450b408380222b9a03fc01111a101de00888cc80cb004459140558022278a019c0110b0d003e00881ba800f004429985d900b20ecc00792e9220e46bc3f387eb22fa1d340d39337000e3b941df80ff00a9003e008800f25d6075c2ec809b00b20dec6ae90ed00660eb41178e3705c6352c08c80ab10ea15a43a3863f0c8a18ec2c7858d0ebe468c18782610b5e1e240be87ca8067003c1bd81d7042a433a007c5d90066003c97581d70ace0e1472580e5023100ce008800f203a0e144e783bf075a00cc881400f802217640eb80830ace026c3ec800f008a014c0ef8019089600be2f58c4c801f00442ec809b0fb20ee4020805301fe00bc1ff83cf001d00ee7a992e91ed24bac1bd8f450cb203fc24340358aae0d8c01a4011829e009a007d2eb0202030a006c08d14190016006803b00ee00140328026800b3c5408780a300c201fc00280ff00fa07d480d8423202220b468583af027e003a002c1dd1efa4064066800f000a0de47d78225002101fe03f80cd2032003c50385d908d627a203fc10f014608ac0ee80ff00fa23f40fa901b08460db4808407780760034065807700fa13b459d858280ef406c19d80cb021e2cec0f8848e8077003480b8f1503ae40642ea800f0bc6020c0ef803b201a00cc1bd83bf00ba402a01dd0171e2a075c80c85d50bc6020c0ef800f007602641d280ff067a017403b839f012600de1d78c00806716440eb805907e22172006c173001a00cc01b407380c61fbc4e740338066009a02ad01d139d00ce0b98055019a4ba40198385206100ce0b983ad0bb201cc1d581c7019a4ba41c288a71c46414c0198597029e416407b901d25e223dc0714073819a4ba40394055819a4ba402a8073870a3c7a02ac05500b7071c974820280ab016406692e9070a016c711805520b20ec4213905280ab14cc02a85d9235d016e299812e80ab14cc3f5874d266e4bc40fa4037801a00240fa80cd008210bc925903e801b003401b8055075600240fa84352071015601b92e900aa0eac829843501fe07d202ac03725d2015436a8129075a174c1bd840f07563dfc0e6805a80ab174c97592e9038e0dec1d683ab00aa016e2078e1d204608843d2405581fe19640ba4037a5d64ba482c903f06f60eac814905501fe196409b9048801b4bac974800d20b240fc01b837b205100de9758f2301fe07d4819903f00b6389c1d89055043e01fc037803725d241640208b4b00a619640e3810101f204d40fd805503a20b340cd405b8b224ba482c85d3044215a407981c70daa40a2006c0ff03ea4ba40bb800d00b640ec78c902b12421c7a006c3570a1a196407f92eb00824ba400680730bc604fe4e7813f053101ce3ce81250d92211a006c3b10cb205ec07f81f5001a071c38f874723464bac09f83570a1a142432c92e925d60dac0208021053201cc8e68a830402) (ReplayFast.packedGroup 6 0xbf4008801f167900c6257811a805308ac97a828b02720a8c02b401f808211fc080801e80234ba4038806100be077400885770afa2cec014865500fa196c30a80851256122c241802d00720edc078816905aa04148b5402d80fa000c30a8cb5032a04540b482a710a204fa014c07100224ba4147802901724ba41458477008900a61458061167615f402c802908ee006401c80f1031a05146cf8037034100a659d80591256214c0148187007203c40c6916b02ce131a014c28b25d22cfc389401180e20774008833b00471aec0c5922500064ba40be828f0516102c7c885fd021e04d40588177032e08c425082fd104e0432008c00d00e201640ee92e90ace00e40c6872113ca01340168023051e0b8c014845d01f20404008816b01d604d49f9814e8053016429a81a50e8e468c0c6828f06260bf41718721005a013409780031256022c09f80b1048e092405d817722d606640b0805502e246bc085402380fa14ec49580de801b00a40f08023001a071c0028b4103aa096412d813b045e0bf44dc80868053003411582b88047071c20e400d838e246c0388694800700c419d803b005200c49128b0701e6136c027805b160a4cc40018afd0b6a20043fc87970f721fcc00684b50e66008c21c8aff01460fcc5004003805200c426d800302420032001c02900b62c1401892252662013c5838a0d096a03a40188475031e00a4079856b13320fb401d9225160e1bac013805f00c20194400864b0c3a188496591bb15ba157c0aa8003009101963c087b9071210e41ac83f308a9016e59d8030809f00c4014846f16762c1201dc0290062489458380a9004e033c01d8b0508f22e9c16386bb010612dc56e8afd01462bfc23081ae807700a40189225160e182c05480f309b6003401d84b508ea2bf42da88010ff21f0c3cb87f3009e008c57f80a3096e0bf439f403b805203cc4cc83ed08de15ac0678031004e063c93a8add0d7624ac081805f016a188457e80dd23962bec1d088e2806300c401480d1015200ec02d82fd00e9016e018802901a201ec054403b806200ec048893b00ca00a40548097007600c4014899901e60fbc5068dbf0fa21efc013809100ca02a4346807500b6000404a828f02a20a241e484c700d203fc2a780c080b7009c01480a9037a2b7408e82d915fe153c02d407580b201da032c0310076024449d8029045e02a202dc07515f900ee0188029007602a403d8b06807724ec0718031805203445804029806200a402d803b065604fa018c06500fe182c018808908de097c9e2880303161e24052408988de0abc018808904be2652044c07f0c1600c4195818b04be043c058832d01121fe43f98023056e265c3a0899e811300c42b5818f00fe182c37c85b50c96267430e84750d76465495a8283210901fe912832b02ed0196014832b0269016e58e805b01c900a6032807f00b2045c014807680cb01fc044809305be023403289a70966256a046c0890126009c0468065133e025634482fd15160d94139816a812700c402c923e811b01fc0c2803107d2319c3e787f30e621f343e2808905be01944d3895b011a081439c408d934e33fc4ad408980fe01640a5807681071c1c0b780ad0112057c59c407f8062097c04a406584be00c604d803100ca4894049807b804e0c4c288803b013900c6013805f0d1a01fc07280930316023417980cb00f6020c37780ab03020cac04d80310146065c33a8107096a0564916882680f701fc03d80ca80ff026c013807f0e0e063c23c816f0b420f4405680af010307bc0b5407f80b21a3403f808d05e6026c055809300ee0fac17e8229045e02045b980cf00021f5a03fc029031601dc049407b8d1a18e411380e5011a062c049407781a205dc06180a3019a01ec055807700fe0a74046407b81a21674051867501ae0fbc12f8a0d05da12cc6df87cd0f9e1dd439887f300f6181c8de40d781a21674051895b07d213da066c9e50187039406882108147043405180cd01ca2bcc387815d018503360518af7244a00ec57940a3814604345e4814c8187016454b409d81b2016e19b8b0500b6032a01dc0e300760274054805b013500ee07180e50186016c05483130075016e12f805a818703cc04d846d022e0234189828f1692033c25081430146078c04182af01fe033204ec0e5022e038c379860708da027404680f3047a1f443fd81310106078c05180e101850276236860701c6016c70087d10ff6097c04e85b515f90276072846d00b6038c013860701de38043e887fb06261864074856b002e035c0a781dd013903be17180ef007717a4013803b051d03be17185e9004e0b8c02d80e301ca03bc14386071c021f443fd816b04de035c0a740ef804e0b8c01280ef0962033c07b915b15d903de1f786f3020e038409540ef822e02c2072c0e3012205da071c721066e024402c8aa480b7269404889a708e2016c381815d01c5016e4cc811712b602ac378802700b226044dc80810186265c07789950c420abc2b5805a81870b9c0838af88123024406180e380b22602061c091018627944ad40c38122039439080c301c503960bf818512b60c2c4cc409181ca4acc04881348153016454c40918122026c072868d268626d41888418812302a43e887fb0ad60242054c4711c01024623880e50dda4acc0548751004e)) (q (ReplayFast.packedGroup 5 0x1c00481df24fe0a0c49240038626000a004c003000e03fc4dc83130a8e0022001c00b002205f4001800f800e0a2405f85e902d5002e00380ff00164bc40ef8283124e02da005c003000e0054009800f0015004e00b83830025005607f801d006e003e07a80ff0022014c021813d002a0d2c39081eb0851000e001800f001600440b9400b800e03fc0e3800b016d000e00380f500220b8c13f831105fa0c141528003021a04d40bb80b1029e19d437486210222202414a400f800e014c00d40078022001c974800f026e00d4000400f8ae2001c147831305fa0d1c0088173004600e2003c00f000e4bac004c0450012009c1c08024801f001c97581df00a2000400c844b001e01bc01e802e801f077c000805d045e4d0c1db83bd073a01cc6604007800e15c400880430269001e00f8007045601ac11782fd0082077c1458051001e0b2a00fc01f0516077c037803d001e012200fc28f0626077c0288571002208ac035801f023213a41de401f8456077c14782fd0516072401440118096004406c805f045e17a401f401186222cec02f801f0036059c0ee80110afa01842bb92e9008e195432d80850102122c241802d05aa0004076881a803703ec07a801b0245011e974804680234ba407f847700fa004201fc4190279007e0ef801f0a82018401f8049989a026201fc35303de0f2a004c37f007d00060008008808f000403640458002011a021c00103c900fe000883c807700047a44037800236ca018c001190100ae0008f1e804f00047b1402580023cda010c0011ee100760008f2880270004069401180020424145400f85460312006c01302c9000600680110002002e03492e901f603fc06a80f525e2043c390801b02d6003c2048147001611bc8a34001821e004407d80f5007e0094010801d001e018c019804300ce01440d88027045e08a4000828902a622ba013c28500563002012c021002200fc5a580988043004407d80f5014d006e1a580a08023043c013802500220d5c2848eff003600941ab853f0516063c93a826f000e008411540258022006c06380990d76006200dc10f002200dc04b801b004a0c4c9758546804b007c39092eb051e0bf401c401b802200dc047801b06260a1c11480270626077c02f816b004a072200dc721001a00c40ba801a806300c401b8721011e025c0b5803905fa23e2018c03b006e1c8404b814b000208a417e813f02ee02c4086846b006100ee147831305fa00dc04b872100720a3c189828b002200dc04b803d0cd209ec23b840b0096017c0a48044806f00dc11782fd268626e44398039827e04d40bb80b1021a11c40184037845e) (q (ReplayFast.packedGroup 2 0x1e4159801704ea027c140831305fa056c07382a923de02f4064927f0166187433a846925d60df42e8803a800f0004390800c8007004400080330006036c07f804301fa1022001c28f0002004401983130e4200340a380208003001c0018011026e00d497480008007000c0074007800e03fc00492f1016e) (ReplayFast.packedGroup 0 0x10f0022000401980070062000c303802b0e4200140b28331065a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29565 : (runProg 6 (evenMask 217) (s29565,get4 s29565 0) p29565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 45] [30] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h68 h72 h76 h82 h87 h88 h90 h92 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29565 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,Z7631,(R u1 Z4 1)⟩,⟨(R u24 Z1079 24),Z5075,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2121,(R Z6102 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z4209,Z7724,Z247⟩,⟨(R u90 Z1321 90),Z5300,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2312,(R Z6221 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z7108 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),Z4512,Z7807,(R u76 (R u68 Z609 68) 76)⟩,⟨(R u90 Z1533 90),(R Z5460 u87 87),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),(R Z6478 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),(R Z7191 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4784 u72 72) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1830 36),Z5749,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2694 u100 100),Z6627,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3613,(R (R Z7336 u92 92) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3931,(R Z7655 u92 92),(R u65 Z26 65)⟩,⟨Z1095,Z5125,Z1095,Z1095⟩,⟨(R u42 Z2145 42),Z6139,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3025 63),(R Z6977 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4298,Z7743,(R u15 Z320 15)⟩,⟨Z1366,(R Z5324 u87 87),Z1366,Z1366⟩,⟨Z2348,(R Z6266 u104 104),Z2348,Z2348⟩,⟨Z3203,(R Z7126 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z671,Z4632,(R Z7826 u104 104),Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5506 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6539,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3376,(R (R (R Z7236 u82 82) u92 92) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4809 u72 72) u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),Z5853,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),(R Z6649 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,(R Z7393 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4018 u72 72),(R Z7673 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1187 24),Z5186,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2212,Z6160,Z2212,Z2212⟩,⟨Z3084,(R Z7019 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z441 65),(R Z4340 u87 87),(R Z7764 u118 118),(R u65 Z441 65)⟩,⟨Z1454,Z5371,Z1454,Z1454⟩,⟨(R u102 Z2388 102),Z6314,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),Z7144,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z714,Z4704,(R Z7844 u118 118),Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5638,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6563 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3467,(R (R Z7258 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z965 u87 87),(R Z4851 u72 72),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1978,Z5895,Z1978,Z1978⟩,⟨(R u127 Z2834 127),Z6671,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3721,(R Z7451 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4140,Z7692,(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1208 24),(R Z5221 u87 87),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u42 (R u36 Z2244 36) 42),(R Z6198 u82 82),(R u42 (R u36 Z2244 36) 42),(R u42 (R u36 Z2244 36) 42)⟩,⟨Z3114,(R Z7047 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z531 15),Z4428,Z7786,(R u15 Z531 15)⟩,⟨Z1499,(R Z5437 u87 87),Z1499,Z1499⟩,⟨Z2476,(R Z6423 u104 104),Z2476,Z2476⟩,⟨(R u127 Z3260 127),(R Z7165 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4760 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,Z5707,Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6591,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R Z7283 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z1023,(R Z4894 u72 72),Z1023,Z1023⟩,⟨(R u36 Z2037 36),Z6066,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6695 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3774,(R Z7486 u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R Z7642 u92 92),(R u1 Z8 1)⟩,⟨Z1083,(R Z5089 u87 87),Z1083,Z1083⟩,⟨(R Z2131 u106 106),Z6110,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u42 Z2968 42),(R Z6913 u82 82),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R Z272 u38 38),Z4241,Z7729,(R Z272 u38 38)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5307,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2326,(R (R Z6227 u82 82) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R Z7112 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4536,(R Z7813 u118 118),(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),(R Z5484 u87 87),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2525 113),(R Z6490 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z7198 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4791 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5823,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R Z2699 u100 100),(R Z6632 u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3619,Z7350,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3982 u72 72),(R Z7659 u92 92),(R u65 Z30 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5140,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u42 Z2149 42),(R Z6144 u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3049 127),Z6983,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4306,(R Z7749 u104 104),(R u24 Z356 24)⟩,⟨(R Z1390 u92 92),Z5344,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u42 Z2354 42),Z6276,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3216,(R Z7130 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z691,Z4642,(R (R Z7830 u104 104) u118 118),Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5594,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6543 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z7243 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z888 u26 26),(R Z4826 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,Z5857,Z1923,Z1923⟩,⟨Z2768,Z6655,Z2768,Z2768⟩,⟨Z3684,Z7417,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z4032 u72 72),(R Z7677 u92 92),Z88⟩,⟨(R u24 Z1191 24),Z5191,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2219,Z6167,Z2219,Z2219⟩,⟨Z3091,Z7026,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),(R Z4354 u87 87),(R Z7768 u118 118),(R u65 Z450 65)⟩,⟨Z1470,Z5395,Z1470,Z1470⟩,⟨Z2401,Z6330,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z7152 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,Z4714,(R Z7848 u118 118),Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5655,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2606 49),Z6568,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3493,(R (R Z7263 u82 82) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u24 Z971 24),(R Z4856 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2001,Z5931,Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6676,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3739,Z7467,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4168,(R Z7698 u104 104),(R u1 Z201 1)⟩,⟨(R Z1259 u26 26),Z5246,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2250 36),(R (R Z6206 u82 82) u104 104),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3121 u92 92),(R (R Z7051 u82 82) u118 118),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4456,Z7790,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1504,(R Z5441 u87 87),Z1504,Z1504⟩,⟨Z2492,Z6434,Z2492,Z2492⟩,⟨(R u63 Z3265 63),Z7169,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4766 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),Z5730,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2657 36),Z6600,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3561,(R Z7287 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z1048,(R Z4898 u72 72),Z1048,Z1048⟩,⟨(R u36 Z2047 36),Z6078,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6702 u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,⟨Z3813,(R Z7590 u104 104),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R Z7646 u92 92),(R u1 Z18 1)⟩,⟨(R u24 Z1087 24),(R Z5096 u87 87),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u42 Z2137 42),Z6126,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u90 Z2995 90),Z6935,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z290,(R Z4254 u87 87),(R Z7734 u104 104),Z290⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨Z2330,(R Z6232 u82 82),Z2330,Z2330⟩,⟨Z3188,(R (R Z7116 u92 92) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z647 79),Z4544,(R Z7818 u104 104),(R u79 Z647 79)⟩,⟨(R u90 Z1543 90),(R Z5496 u87 87),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2529 113),Z6510,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,(R (R Z7220 u82 82) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z794 79),(R Z4797 u72 72),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1891,Z5828,Z1891,Z1891⟩,⟨(R u49 Z2706 49),(R Z6636 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3652,Z7361,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3990 u72 72) u87 87),(R Z7664 u92 92),(R u1 Z40 1)⟩,⟨(R u24 Z1130 24),Z5145,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2153 42),Z6150,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3057 127),(R Z6990 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4318 u87 87),Z7754,Z406⟩,⟨Z1403,Z5360,Z1403,Z1403⟩,⟨(R u42 Z2361 42),(R Z6286 u118 118),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3225 u118 118),Z7134,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z696,Z4678,Z7834,Z696⟩,⟨(R u24 Z1624 24),Z5600,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2547 49),Z6548,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7248 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z935,(R Z4833 u72 72),Z935,Z935⟩,⟨(R u102 Z1968 102),Z5864,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2778 u38 38),Z6660,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3697,(R Z7426 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4040 u72 72),(R Z7681 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1195 24),Z5205,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2230,(R Z6175 u82 82),Z2230,Z2230⟩,⟨Z3096,(R Z7032 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4359 u87 87),Z7775,(R (R Z480 u12 12) u26 26)⟩,⟨Z1481,Z5410,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6338,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R Z7852 u118 118),(R u15 Z726 15)⟩,⟨(R u42 (R u36 Z1726 36) 42),Z5660,(R u42 (R u36 Z1726 36) 42),(R u42 (R u36 Z1726 36) 42)⟩,⟨(R u49 Z2610 49),(R Z6574 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R (R Z7273 u82 82) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z977 24),(R Z4880 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2022,(R Z6034 u82 82),Z2022,Z2022⟩,⟨(R u24 Z2863 24),(R Z6682 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3760,(R Z7473 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4184,(R Z7713 u104 104),(R u65 Z226 65)⟩,⟨(R u90 Z1265 90),Z5262,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2259 36),(R Z6211 u82 82),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3126 63),(R Z7061 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4470,(R Z7796 u118 118),(R u79 Z556 79)⟩,⟨Z1515,(R Z5448 u87 87),Z1515,Z1515⟩,⟨(R Z2502 u104 104),Z6446,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3269 63),(R (R Z7176 u82 82) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4772 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5740,Z1817,Z1817⟩,⟨Z2669,Z6608,Z2669,Z2669⟩,⟨Z3582,(R Z7291 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R Z1070 u87 87),(R Z4902 u72 72),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2054 u38 38),Z6083,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2932 49),Z6708,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3830,Z7604,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R (R Z7650 u92 92) u118 118),(R u65 Z22 65)⟩,⟨(R u24 Z1091 24),(R Z5100 u87 87),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u42 Z2141 42),Z6134,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u90 Z3009 90),(R Z6964 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z294 u72 72),Z4270,Z7738,(R Z294 u72 72)⟩,⟨Z1349,(R Z5316 u87 87),Z1349,Z1349⟩,⟨Z2343,Z6256,Z2343,Z2343⟩,⟨Z3198,Z7120,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),Z4548,(R Z7822 u104 104),(R u79 Z658 79)⟩,⟨Z1550,(R Z5501 u87 87),Z1550,Z1550⟩,⟨(R u113 Z2533 113),Z6523,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4802 u72 72) u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z5833,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6643 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,(R Z7382 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u72 72),(R (R Z7669 u92 92) u104 104),(R u1 Z44 1)⟩,⟨(R u24 Z1183 24),Z5178,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u42 Z2159 42),Z6155,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3071,(R Z7009 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R Z4325 u87 87),Z7759,(R u1 Z426 1)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5367,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2377,(R Z6302 u92 92),Z2377,Z2377⟩,⟨(R Z3229 u118 118),Z7139,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z707,Z4692,(R Z7838 u118 118),Z707⟩,⟨(R Z1656 u88 88),Z5606,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),Z6558,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7253 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z941,(R Z4837 u72 72),Z941,Z941⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5869,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u63 Z2815 63),(R Z6666 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3713,(R Z7437 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4048 u72 72),(R Z7686 u92 92),(R u65 Z128 65)⟩,⟨(R u24 Z1199 24),(R Z5214 u87 87),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2240,(R Z6191 u82 82),Z2240,Z2240⟩,⟨Z3105,(R (R Z7041 u82 82) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4363 u87 87),(R Z7779 u104 104),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1494,Z5416,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7161 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4752 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,Z5694,Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z6583,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,(R (R Z7277 u82 82) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z985,(R Z4890 u72 72),Z985,Z985⟩,⟨(R Z2028 u104 104),(R Z6054 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u24 Z2875 24),Z6688,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3764,Z7480,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4194 u87 87),(R Z7717 u104 104),(R u65 Z237 65)⟩,⟨Z1273,Z5267,Z1273,Z1273⟩,⟨(R u76 Z2287 76),(R Z6216 u82 82),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3151 127),Z7071,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4496,(R (R Z7801 u104 104) u118 118),(R u76 (R u68 Z600 68) 76)⟩,⟨(R u90 Z1527 90),(R Z5453 u87 87),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2509 49),(R (R Z6466 u92 92) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R Z7185 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4780 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1823 36),Z5744,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2684,Z6618,Z2684,Z2684⟩,⟨Z3594,Z7303,Z3594,Z3594⟩⟩,⟨⟨(R Z1075 u87 87),Z5069,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2089 42),(R Z6095 u118 118),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2947 113),(R Z6894 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3859,(R Z7617 u104 104),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R Z7638 u92 92),(R u1 Z5 1)⟩,⟨(R u24 Z1080 24),Z5077,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2122,(R Z6103 u82 82),Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R Z6906 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,Z4210,(R Z7725 u118 118),Z261⟩,⟨(R u90 Z1324 90),Z5301,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2313,(R Z6222 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3163 127),(R Z7109 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4522,Z7808,(R (R u76 Z614 76) u92 92)⟩,⟨Z1534,(R Z5461 u87 87),Z1534,Z1534⟩,⟨(R u49 Z2518 49),(R Z6482 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),(R Z7192 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4786 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1832 36),Z5750,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2696 u100 100),Z6628,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3614,(R Z7338 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3966,(R Z7656 u92 92),(R u65 Z27 65)⟩,⟨Z1096,Z5127,Z1096,Z1096⟩,⟨(R u42 Z2146 42),Z6140,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3036 63),(R Z6979 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4300,Z7744,(R u79 Z341 79)⟩,⟨Z1382,(R Z5325 u87 87),Z1382,Z1382⟩,⟨(R u42 Z2349 42),(R Z6267 u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3209,Z7127,Z3209,Z3209⟩⟩,⟨⟨Z688,Z4634,(R Z7827 u104 104),Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5507 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6540,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,(R (R Z7237 u82 82) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4810 u72 72) u87 87),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1905 102),Z5854,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2745 113),(R Z6651 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,Z7396,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u72 72),(R Z7674 u92 92),(R u65 Z66 65)⟩,⟨(R u24 Z1188 24),Z5187,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2214,(R Z6162 u118 118),Z2214,Z2214⟩,⟨Z3085,(R (R Z7020 u104 104) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),(R Z4348 u87 87),Z7765,(R u65 Z446 65)⟩,⟨Z1456,Z5372,Z1456,Z1456⟩,⟨(R u102 Z2389 102),(R Z6322 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3239 63),Z7146,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z715,Z4708,Z7845,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5639,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6564 u118 118),Z2594,Z2594⟩,⟨Z3488,(R Z7260 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z966 u87 87),(R Z4853 u72 72),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1980,Z5903,Z1980,Z1980⟩,⟨(R u127 Z2837 127),Z6672,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,(R Z7454 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),Z4146,Z7694,(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨Z1235,Z5236,Z1235,Z1235⟩,⟨(R u42 Z2245 42),(R Z6199 u82 82),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3118,(R Z7048 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4440,Z7787,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1500,(R Z5438 u87 87),Z1500,Z1500⟩,⟨Z2477,Z6426,Z2477,Z2477⟩,⟨(R u127 Z3261 127),Z7166,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4762 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,Z5726,Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z6594 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3555,(R Z7284 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z1025,(R Z4895 u72 72),Z1025,Z1025⟩,⟨Z2038,Z6067,Z2038,Z2038⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6698,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,⟨Z3794,(R Z7488 u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R Z7643 u92 92),(R u1 Z9 1)⟩,⟨Z1084,(R Z5090 u87 87),Z1084,Z1084⟩,⟨(R Z2133 u106 106),Z6112,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2977 42),(R Z6914 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z273 u38 38),Z4243,(R Z7730 u118 118),(R Z273 u38 38)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5308,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2327,(R (R Z6228 u82 82) u118 118),Z2327,Z2327⟩,⟨Z3175,(R Z7113 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),Z4538,Z7814,(R u15 Z634 15)⟩,⟨Z1540,(R Z5486 u87 87),Z1540,Z1540⟩,⟨(R u113 Z2526 113),Z6494,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z7199 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4793 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5824,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨Z2700,(R Z6633 u104 104),Z2700,Z2700⟩,⟨Z3620,(R Z7355 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3984 u72 72),(R (R Z7660 u92 92) u104 104),(R u65 Z31 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5142,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u42 Z2150 42),Z6146,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3050 127),Z6984,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4308,(R Z7751 u104 104),(R u24 Z369 24)⟩,⟨(R Z1392 u92 92),Z5348,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u42 Z2355 42),Z6278,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3219,Z7131,Z3219,Z3219⟩⟩,⟨⟨Z693,Z4644,(R Z7831 u104 104),Z693⟩,⟨Z1606,Z5595,Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z6544 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z7244 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z889 u26 26),(R Z4827 u72 72),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1955 102),Z5858,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),Z6656,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3686,Z7419,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u72 72),(R Z7678 u92 92),(R u1 Z104 1)⟩,⟨(R u24 Z1192 24),Z5192,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2223,Z6168,Z2223,Z2223⟩,⟨Z3092,Z7027,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z452 65),(R Z4356 u87 87),(R Z7769 u104 104),(R u65 Z452 65)⟩,⟨Z1471,Z5404,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6334,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7153 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,Z4716,(R Z7849 u118 118),Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5657,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),Z6570,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3495,(R (R Z7265 u82 82) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z972,(R Z4857 u72 72),Z972,Z972⟩,⟨Z2002,Z5935,Z2002,Z2002⟩,⟨(R Z2855 u87 87),Z6678,(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3756,(R Z7469 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4172,Z7700,(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z5247,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 (R u36 Z2253 36) 42),(R (R Z6207 u82 82) u104 104),(R u42 (R u36 Z2253 36) 42),(R u42 (R u36 Z2253 36) 42)⟩,⟨(R Z3122 u92 92),(R Z7052 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z550 79),Z4460,(R Z7792 u118 118),(R u79 Z550 79)⟩,⟨Z1509,(R Z5442 u87 87),Z1509,Z1509⟩,⟨Z2493,Z6438,Z2493,Z2493⟩,⟨(R u63 Z3266 63),(R Z7170 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4768 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5731,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2664 36),(R Z6602 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3572,(R (R Z7288 u82 82) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z1057,(R Z4899 u72 72),Z1057,Z1057⟩,⟨(R u36 Z2048 36),Z6079,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2912,(R Z6703 u118 118),Z2912,Z2912⟩,⟨Z3817,Z7591,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R Z7647 u92 92),(R u65 Z19 65)⟩,⟨(R u24 Z1088 24),(R Z5097 u87 87),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u42 Z2138 42),Z6130,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u90 Z2998 90),(R Z6939 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4256 u87 87),Z7735,(R u102 Z291 102)⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨Z2338,Z6234,Z2338,Z2338⟩,⟨Z3194,(R Z7117 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4545,(R Z7819 u104 104),(R u79 Z648 79)⟩,⟨(R u90 Z1544 90),(R Z5497 u87 87),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2530 113),Z6511,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,(R (R Z7227 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z811,(R Z4798 u72 72),Z811,Z811⟩,⟨(R Z1892 u38 38),Z5830,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6639 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3654,(R Z7378 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3992 u72 72) u87 87),(R Z7666 u92 92),(R u1 Z41 1)⟩,⟨(R u24 Z1133 24),Z5146,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u42 Z2154 42),Z6151,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3061 127),(R Z6994 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4320 u87 87),Z7755,(R u1 Z414 1)⟩,⟨Z1412,Z5361,Z1412,Z1412⟩,⟨Z2364,Z6290,Z2364,Z2364⟩,⟨Z3226,(R Z7135 u118 118),Z3226,Z3226⟩⟩,⟨⟨Z697,Z4680,(R Z7835 u118 118),Z697⟩,⟨Z1629,Z5602,Z1629,Z1629⟩,⟨(R u49 Z2548 49),Z6551,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R (R Z7250 u82 82) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z938,(R Z4834 u72 72),Z938,Z938⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5865,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2779 u38 38),Z6662,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3701,(R Z7429 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4042 u72 72),(R Z7682 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1196 24),(R Z5209 u87 87),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2236,(R Z6182 u82 82),Z2236,Z2236⟩,⟨Z3097,(R Z7034 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z486 76),(R Z4360 u87 87),(R Z7776 u104 104),(R u76 Z486 76)⟩,⟨Z1490,Z5412,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6339,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7157 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u42 (R u36 Z1727 36) 42),Z5661,(R u42 (R u36 Z1727 36) 42),(R u42 (R u36 Z1727 36) 42)⟩,⟨(R u113 Z2621 113),(R Z6575 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3503,(R (R Z7274 u82 82) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z979,(R Z4881 u72 72),Z979,Z979⟩,⟨(R Z2024 u104 104),Z6038,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2871,(R Z6683 u118 118),Z2871,Z2871⟩,⟨Z3761,Z7474,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4188,(R Z7714 u104 104),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),Z5264,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2274,(R Z6212 u82 82),Z2274,Z2274⟩,⟨(R u63 Z3127 63),Z7062,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4472,(R Z7797 u104 104),(R u79 Z557 79)⟩,⟨Z1516,(R Z5450 u87 87),Z1516,Z1516⟩,⟨Z2503,(R Z6454 u92 92),Z2503,Z2503⟩,⟨(R u63 Z3270 63),(R Z7177 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4773 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1819 36),Z5741,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2678,Z6610,Z2678,Z2678⟩,⟨Z3585,(R (R Z7292 u82 82) u118 118),Z3585,Z3585⟩⟩,⟨⟨(R Z1071 u87 87),(R Z4903 u72 72),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6711 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3847,(R Z7612 u104 104),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7651 u92 92),(R u65 Z23 65)⟩,⟨(R u24 Z1092 24),(R Z5101 u87 87),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u42 Z2142 42),Z6135,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3012 u106 106),(R Z6972 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4272,Z7740,(R u15 Z305 15)⟩,⟨Z1351,(R Z5319 u87 87),Z1351,Z1351⟩,⟨Z2344,Z6258,Z2344,Z2344⟩,⟨Z3199,(R Z7121 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4550,(R Z7823 u104 104),(R u79 Z659 79)⟩,⟨Z1553,(R Z5503 u87 87),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6535,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R (R Z7232 u82 82) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4805 u72 72) u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5834,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R (R Z6646 u104 104) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7383,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4004 u72 72),(R (R Z7670 u92 92) u104 104),(R u1 Z45 1)⟩,⟨(R u24 Z1184 24),Z5179,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2189,Z6156,Z2189,Z2189⟩,⟨Z3073,(R Z7016 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),(R Z4326 u87 87),Z7760,(R u65 Z434 65)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5368,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u102 Z2382 102),Z6310,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),Z7140,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,Z4694,Z7839,Z708⟩,⟨(R (R Z1657 u88 88) u92 92),Z5607,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2569 113),Z6559,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3462,(R Z7254 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z951,(R Z4838 u72 72),Z951,Z951⟩,⟨(R (R u102 Z1975 102) u118 118),Z5870,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2823 63),(R Z6667 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3716,Z7441,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R (R Z7687 u92 92) u118 118),(R u65 Z129 65)⟩,⟨(R u24 Z1200 24),(R Z5218 u87 87),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2241,(R Z6194 u82 82),Z2241,Z2241⟩,⟨Z3108,(R Z7042 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4364 u87 87),(R (R Z7780 u104 104) u118 118),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1495,(R Z5431 u87 87),Z1495,Z1495⟩,⟨Z2454,Z6410,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z7162,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4753 u72 72) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1770 36),Z5698,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2632 113),Z6584,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7278 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u24 Z988 24),(R Z4891 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2029,Z6062,Z2029,Z2029⟩,⟨(R u24 Z2878 24),Z6690,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3765,(R Z7481 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4195 u87 87),Z7718,(R u65 Z238 65)⟩,⟨Z1280,Z5288,Z1280,Z1280⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6218 u82 82),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3152 127),(R Z7075 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4500,(R Z7802 u104 104),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1529,(R Z5456 u87 87),Z1529,Z1529⟩,⟨(R u49 Z2510 49),(R Z6470 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4781 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1824 36),Z5746,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2686,Z6619,Z2686,Z2686⟩,⟨Z3595,(R Z7332 u92 92),Z3595,Z3595⟩⟩,⟨⟨Z1076,Z5070,Z1076,Z1076⟩,⟨(R u42 Z2090 42),Z6098,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2952 113),Z6896,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3860,Z7618,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7639 u92 92),(R u1 Z6 1)⟩,⟨Z1081,Z5085,Z1081,Z1081⟩,⟨Z2125,(R Z6104 u82 82),Z2125,Z2125⟩,⟨Z2961,(R (R Z6910 u82 82) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z270 u38 38),Z4211,Z7726,(R Z270 u38 38)⟩,⟨(R u90 Z1333 90),Z5303,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2318,(R Z6223 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z7110 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4524,Z7811,Z618⟩,⟨(R u90 Z1537 90),(R Z5462 u87 87),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2520 49),(R Z6483 u92 92),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3295 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4787 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1835 36),Z5751,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2697 u100 100),(R Z6630 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3615,(R Z7340 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3978 u72 72),(R Z7657 u92 92),(R u65 Z28 65)⟩,⟨Z1110,Z5134,Z1110,Z1110⟩,⟨(R u42 Z2147 42),(R Z6142 u104 104),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3037 63),(R (R Z6980 u92 92) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4302,Z7747,(R u79 Z344 79)⟩,⟨(R Z1388 u92 92),(R Z5326 u87 87),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2351,Z6270,Z2351,Z2351⟩,⟨Z3210,Z7128,Z3210,Z3210⟩⟩,⟨⟨Z689,Z4636,(R (R Z7828 u104 104) u118 118),Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5508 u87 87),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R Z6541 u104 104),Z2541,Z2541⟩,⟨Z3380,(R Z7238 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4811 u72 72) u87 87),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1906 102),Z5855,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2750 u118 118),(R Z6652 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3682,(R Z7397 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4028 u72 72),(R Z7675 u92 92),(R u65 Z68 65)⟩,⟨(R u24 Z1189 24),Z5188,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2217,(R Z6164 u118 118),Z2217,Z2217⟩,⟨Z3086,(R Z7021 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R Z4350 u87 87),(R Z7766 u118 118),(R u65 Z447 65)⟩,⟨Z1468,Z5393,Z1468,Z1468⟩,⟨(R u102 Z2394 102),(R Z6323 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3242 63),Z7147,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z717,Z4710,(R Z7846 u118 118),Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5643,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6566,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R Z7261 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z969 u87 87),(R Z4854 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1989,(R Z5907 u92 92),Z1989,Z1989⟩,⟨(R u127 Z2840 127),Z6674,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3733,Z7456,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,Z4148,(R Z7695 u118 118),Z194⟩,⟨(R Z1256 u26 26),Z5243,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u36 Z2247 36),(R Z6200 u82 82),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3119 u92 92),(R Z7049 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4448,Z7788,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1502,(R Z5439 u87 87),Z1502,Z1502⟩,⟨Z2478,Z6428,Z2478,Z2478⟩,⟨(R u127 Z3263 127),Z7167,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4764 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z5727,Z1808,Z1808⟩,⟨Z2645,(R Z6595 u118 118),Z2645,Z2645⟩,⟨Z3557,(R (R Z7285 u82 82) u118 118),Z3557,Z3557⟩⟩,⟨⟨Z1037,(R Z4896 u72 72),Z1037,Z1037⟩,⟨Z2039,Z6070,Z2039,Z2039⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6699,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,⟨Z3799,(R Z7573 u92 92),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z7644 u92 92),(R u1 Z12 1)⟩,⟨Z1085,(R Z5091 u87 87),Z1085,Z1085⟩,⟨(R Z2134 u106 106),Z6118,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2979 42),(R (R Z6915 u82 82) u118 118),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u102 Z282 102),Z4248,Z7731,(R u102 Z282 102)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5309,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2328,(R Z6230 u82 82),Z2328,Z2328⟩,⟨Z3177,(R Z7114 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4540,(R Z7815 u118 118),(R u79 Z645 79)⟩,⟨Z1541,(R Z5487 u87 87),Z1541,Z1541⟩,⟨(R u113 Z2527 113),Z6495,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4795 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u49 Z2701 49),(R Z6634 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3642,Z7356,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3986 u72 72),(R Z7661 u92 92),(R u65 Z32 65)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5143,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u42 Z2151 42),Z6147,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3051 127),(R Z6985 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 Z373 24),Z4310,(R (R Z7752 u104 104) u118 118),(R u24 Z373 24)⟩,⟨Z1399,Z5350,Z1399,Z1399⟩,⟨Z2358,Z6282,Z2358,Z2358⟩,⟨Z3222,Z7132,Z3222,Z3222⟩⟩,⟨⟨Z694,Z4648,(R (R Z7832 u104 104) u118 118),Z694⟩,⟨(R u24 Z1617 24),Z5596,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2545 49),Z6546,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7245 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z917,(R Z4830 u72 72),Z917,Z917⟩,⟨(R u102 Z1957 102),Z5859,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2776 u38 38),Z6658,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3694,Z7422,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4036 u72 72),(R Z7679 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1193 24),(R Z5193 u87 87),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2224,(R Z6170 u82 82),Z2224,Z2224⟩,⟨Z3094,(R Z7029 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z455,(R Z4357 u87 87),Z7770,Z455⟩,⟨Z1478,Z5408,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6335,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7154 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z722,Z4718,Z7850,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z6571,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3496,(R Z7271 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z974,(R Z4858 u72 72),Z974,Z974⟩,⟨Z2015,Z5939,Z2015,Z2015⟩,⟨Z2859,Z6679,Z2859,Z2859⟩,⟨Z3758,(R Z7470 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4176,Z7702,(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),Z5255,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u42 Z2254 42),(R (R Z6208 u82 82) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3123 u92 92),Z7057,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4464,Z7793,(R u79 Z551 79)⟩,⟨Z1510,(R Z5443 u87 87),Z1510,Z1510⟩,⟨Z2496,Z6439,Z2496,Z2496⟩,⟨(R u63 Z3267 63),Z7171,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4769 u72 72) u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),Z5738,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6603 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3575,(R Z7289 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z1058,(R Z4900 u72 72),Z1058,Z1058⟩,⟨(R u36 Z2049 36),Z6080,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),Z6706,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,Z7592,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7648 u92 92),(R u65 Z20 65)⟩,⟨(R u24 Z1089 24),(R Z5098 u87 87),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u42 Z2139 42),Z6131,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u90 Z3004 90),Z6942,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u102 Z292 102),Z4266,Z7736,(R u102 Z292 102)⟩,⟨Z1344,(R Z5314 u87 87),Z1344,Z1344⟩,⟨Z2339,Z6250,Z2339,Z2339⟩,⟨Z3195,Z7118,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4546,(R Z7820 u104 104),(R u79 Z656 79)⟩,⟨(R u90 Z1545 90),(R Z5498 u87 87),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2531 113),Z6514,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,(R (R Z7228 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4800 u72 72) u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),Z5831,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),(R Z6640 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3656,(R Z7379 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3998 u72 72),(R (R Z7667 u92 92) u104 104),(R u1 Z42 1)⟩,⟨(R u24 Z1136 24),Z5166,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u42 Z2155 42),Z6152,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3062 127),(R Z7002 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4322 u87 87),(R Z7757 u118 118),(R u1 Z415 1)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5362,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u42 Z2367 42),Z6292,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R Z3227 u118 118),Z7136,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z702,Z4684,Z7836,Z702⟩,⟨(R (R Z1653 u88 88) u92 92),Z5604,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),Z6552,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7251 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z939,(R Z4835 u72 72),Z939,Z939⟩,⟨(R (R u102 Z1972 102) u104 104),Z5866,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2806,Z6663,Z2806,Z2806⟩,⟨Z3703,(R Z7433 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4044 u72 72),(R Z7684 u92 92),(R u65 Z126 65)⟩,⟨(R u24 Z1197 24),(R Z5210 u87 87),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2237,(R (R Z6186 u82 82) u92 92),Z2237,Z2237⟩,⟨Z3099,(R Z7036 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4361 u87 87),(R Z7777 u104 104),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1491,Z5413,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6342 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7158,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1757 102),Z5683,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2622 113),(R Z6576 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R (R Z7275 u82 82) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u24 Z981 24),(R Z4882 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2025 u104 104),Z6042,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u24 Z2872 24),Z6686,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3762,Z7475,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4190,(R Z7715 u104 104),(R u65 Z232 65)⟩,⟨(R u90 Z1268 90),Z5265,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u76 Z2275 76),(R Z6214 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3128 63),Z7065,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4484,(R Z7798 u104 104),(R u76 (R u68 Z593 68) 76)⟩,⟨(R Z1522 u26 26),(R Z5451 u87 87),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R Z2504 u104 104),(R Z6455 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3271 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4776 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1820 36),Z5742,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2680,Z6611,Z2680,Z2680⟩,⟨Z3589,(R Z7300 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z1072 u87 87),(R Z5058 u87 87),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u42 Z2084 42),Z6087,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2943 113),(R Z6712 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3854,(R Z7613 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R (R Z7653 u92 92) u104 104),(R u65 Z24 65)⟩,⟨Z1093,Z5115,Z1093,Z1093⟩,⟨(R u42 Z2143 42),Z6136,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3018,(R Z6973 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4282,(R Z7741 u104 104),(R u15 Z308 15)⟩,⟨Z1357,(R Z5321 u87 87),Z1357,Z1357⟩,⟨Z2345,Z6262,Z2345,Z2345⟩,⟨Z3200,Z7123,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4552,(R Z7824 u104 104),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5504 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6536,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,(R (R Z7233 u82 82) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4807 u72 72) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),Z5835,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),(R (R Z6647 u104 104) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,Z7387,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4006 u72 72),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1185 24),Z5183,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2191,Z6158,Z2191,Z2191⟩,⟨Z3075,(R Z7017 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z437 65),(R Z4327 u87 87),(R Z7761 u118 118),(R u65 Z437 65)⟩,⟨Z1447,Z5369,Z1447,Z1447⟩,⟨(R u102 Z2383 102),Z6311,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),Z7142,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,Z4696,(R Z7842 u118 118),Z711⟩,⟨Z1659,Z5626,Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z6560,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3463,(R (R Z7255 u82 82) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z952,(R Z4846 u72 72),Z952,Z952⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5871,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u63 Z2824 63),(R Z6668 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3718,(R Z7442 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4130 u87 87),Z7688,(R u65 Z130 65)⟩,⟨(R u24 Z1201 24),(R Z5219 u87 87),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2242,(R Z6195 u82 82),Z2242,Z2242⟩,⟨Z3109,(R Z7043 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z512,(R Z4366 u87 87),(R Z7781 u104 104),Z512⟩,⟨Z1496,(R Z5432 u87 87),Z1496,Z1496⟩,⟨Z2469,Z6412,Z2469,Z2469⟩,⟨(R u127 Z3258 127),Z7163,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4755 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1771 36),Z5703,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2633 113),Z6585,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R Z7279 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4892 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u36 Z2035 36),Z6063,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2880,Z6691,Z2880,Z2880⟩,⟨Z3769,(R Z7484 u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4196 u87 87),Z7720,(R u65 Z239 65)⟩,⟨Z1287,Z5289,Z1287,Z1287⟩,⟨Z2295,(R Z6219 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7081,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4504,Z7803,(R u76 Z604 76)⟩,⟨(R u90 Z1531 90),(R Z5458 u87 87),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2511 49),(R Z6474 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R Z7187 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4782 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1826 36),Z5747,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2688,(R Z6623 u118 118),Z2688,Z2688⟩,⟨Z3596,(R Z7333 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u24 Z1077 24),Z5072,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u42 Z2093 42),Z6099,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u113 Z2953 113),Z6900,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3861,Z7626,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R Z7640 u92 92),(R u1 Z7 1)⟩,⟨Z1082,Z5087,Z1082,Z1082⟩,⟨(R Z2130 u106 106),Z6106,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,(R Z6912 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z271 u38 38),Z4236,Z7727,(R Z271 u38 38)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5304,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2319,(R (R Z6226 u82 82) u118 118),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R (R Z7111 u92 92) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4532,Z7812,(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),(R Z5463 u87 87),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2524 49),(R (R Z6486 u92 92) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R Z7197 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4788 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 (R Z1841 u4 4) 36),Z5752,(R u36 (R Z1841 u4 4) 36),(R u36 (R Z1841 u4 4) 36)⟩,⟨(R Z2698 u100 100),(R Z6631 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3618,(R Z7342 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3980 u72 72),(R (R Z7658 u92 92) u118 118),(R u65 Z29 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5136,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u42 Z2148 42),(R Z6143 u104 104),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3045 127),(R Z6981 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4304,(R Z7748 u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1389 u92 92),Z5341,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2352,Z6274,Z2352,Z2352⟩,⟨Z3215,Z7129,Z3215,Z3215⟩⟩,⟨⟨Z690,Z4640,(R Z7829 u104 104),Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5587,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6542 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7241 u82 82) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z887,(R (R Z4812 u72 72) u87 87),Z887,Z887⟩,⟨Z1912,Z5856,Z1912,Z1912⟩,⟨Z2755,Z6654,Z2755,Z2755⟩,⟨Z3683,Z7413,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4030 u72 72),(R (R Z7676 u92 92) u118 118),(R u65 Z70 65)⟩,⟨(R u24 Z1190 24),Z5189,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2218,Z6166,Z2218,Z2218⟩,⟨Z3087,Z7022,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),(R Z4352 u87 87),Z7767,(R u65 Z449 65)⟩,⟨Z1469,Z5394,Z1469,Z1469⟩,⟨(R Z2397 u106 106),Z6326,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),Z7151,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,Z4712,Z7847,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5648,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6567,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R Z7262 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z970,(R Z4855 u72 72),Z970,Z970⟩,⟨Z1999,Z5915,Z1999,Z1999⟩,⟨(R u127 Z2846 127),Z6675,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,(R Z7461 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4160,Z7696,(R u1 Z200 1)⟩,⟨(R Z1257 u26 26),Z5244,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2248,(R Z6204 u82 82),Z2248,Z2248⟩,⟨(R Z3120 u92 92),(R Z7050 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4452,(R Z7789 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1503,(R Z5440 u87 87),Z1503,Z1503⟩,⟨Z2479,Z6430,Z2479,Z2479⟩,⟨Z3264,(R Z7168 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),(R Z4765 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1809,Z5728,Z1809,Z1809⟩,⟨Z2647,Z6599,Z2647,Z2647⟩,⟨Z3559,(R Z7286 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z1046,(R Z4897 u72 72),Z1046,Z1046⟩,⟨Z2040,(R Z6075 u104 104),Z2040,Z2040⟩,⟨(R (R Z2910 u88 88) u104 104),Z6700,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3810,Z7583,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R (R Z7645 u92 92) u104 104),(R u1 Z15 1)⟩,⟨Z1086,(R Z5094 u87 87),Z1086,Z1086⟩,⟨Z2135,(R Z6122 u92 92),Z2135,Z2135⟩,⟨(R Z2987 u26 26),(R Z6934 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 Z283 102),Z4252,(R Z7732 u118 118),(R u102 Z283 102)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5310,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2329,(R Z6231 u82 82),Z2329,Z2329⟩,⟨Z3182,(R Z7115 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),Z4542,(R Z7817 u118 118),(R u79 Z646 79)⟩,⟨Z1542,(R Z5495 u87 87),Z1542,Z1542⟩,⟨(R u113 Z2528 113),(R Z6507 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),(R Z7201 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4796 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1885,Z5827,Z1885,Z1885⟩,⟨(R u49 Z2705 49),(R Z6635 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3645,Z7357,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3988 u72 72),(R Z7662 u92 92),(R u65 Z34 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5144,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u42 Z2152 42),Z6148,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3056 127),Z6989,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z375 u4 4),Z4312,(R Z7753 u104 104),(R Z375 u4 4)⟩,⟨Z1401,Z5352,Z1401,Z1401⟩,⟨(R u42 Z2360 42),Z6283,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3224 u118 118),Z7133,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z695,Z4676,Z7833,Z695⟩,⟨(R u24 Z1623 24),Z5597,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2546 49),Z6547,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,(R (R Z7246 u82 82) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z922,(R Z4832 u72 72),Z922,Z922⟩,⟨(R u102 Z1959 102),Z5863,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2777 u38 38),Z6659,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3696,(R Z7424 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4038 u72 72),(R (R Z7680 u92 92) u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1194 24),Z5197,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2229,(R Z6174 u82 82),Z2229,Z2229⟩,⟨Z3095,Z7030,Z3095,Z3095⟩⟩,⟨⟨Z459,(R Z4358 u87 87),Z7772,Z459⟩,⟨Z1479,Z5409,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6336,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7155 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z723,Z4720,(R Z7851 u118 118),Z723⟩,⟨Z1712,Z5659,Z1712,Z1712⟩,⟨(R u49 Z2609 49),Z6572,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3498,(R (R Z7272 u82 82) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u24 Z975 24),(R Z4879 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2016,Z6030,Z2016,Z2016⟩,⟨Z2860,Z6680,Z2860,Z2860⟩,⟨Z3759,(R (R Z7472 u104 104) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4180,Z7707,(R u65 Z225 65)⟩,⟨(R u90 Z1264 90),Z5260,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u42 (R u36 Z2256 36) 42),(R Z6210 u82 82),(R u42 (R u36 Z2256 36) 42),(R u42 (R u36 Z2256 36) 42)⟩,⟨Z3124,Z7058,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),Z4468,Z7795,(R u79 Z555 79)⟩,⟨Z1514,(R Z5446 u87 87),Z1514,Z1514⟩,⟨(R Z2501 u104 104),(R Z6442 u118 118),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3268 63),(R Z7172 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4771 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),Z5739,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2667 36),Z6607,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3581,(R (R Z7290 u82 82) u118 118),Z3581,Z3581⟩⟩,⟨⟨Z1059,(R Z4901 u72 72),Z1059,Z1059⟩,⟨Z2050,Z6082,Z2050,Z2050⟩,⟨(R u49 Z2921 49),Z6707,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3829,Z7596,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R Z7649 u92 92),(R u65 Z21 65)⟩,⟨(R u24 Z1090 24),(R Z5099 u87 87),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u42 Z2140 42),Z6132,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u90 Z3006 90),(R Z6944 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z293 102),Z4268,Z7737,(R u102 Z293 102)⟩,⟨Z1345,(R Z5315 u87 87),Z1345,Z1345⟩,⟨Z2342,Z6254,Z2342,Z2342⟩,⟨Z3197,Z7119,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4547,(R (R Z7821 u104 104) u118 118),(R u79 Z657 79)⟩,⟨Z1546,(R Z5499 u87 87),Z1546,Z1546⟩,⟨(R u113 Z2532 113),Z6519,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R (R Z7229 u82 82) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4801 u72 72) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5832,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2717 49),(R Z6642 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3658,(R (R Z7381 u104 104) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4000 u72 72),(R (R Z7668 u92 92) u104 104),(R u1 Z43 1)⟩,⟨Z1155,Z5168,Z1155,Z1155⟩,⟨(R u42 Z2156 42),Z6154,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3063 127),Z7005,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4324 u87 87),Z7758,(R u1 Z424 1)⟩,⟨(R Z1416 u26 26),Z5365,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u102 Z2376 102),Z6298,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3228 u118 118),(R Z7138 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z705,Z4688,Z7837,Z705⟩,⟨(R Z1655 u92 92),Z5605,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2550 49),Z6555,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7252 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z940,(R Z4836 u72 72),Z940,Z940⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5867,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u63 Z2814 63),Z6664,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,Z7434,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4046 u72 72),(R (R Z7685 u92 92) u118 118),(R u65 Z127 65)⟩,⟨(R u24 Z1198 24),(R Z5211 u87 87),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2238,(R Z6190 u82 82),Z2238,Z2238⟩,⟨Z3100,(R Z7037 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z496 76),(R Z4362 u87 87),(R Z7778 u104 104),(R u76 Z496 76)⟩,⟨Z1493,Z5415,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6344 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4751 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5693,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),Z6580,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u24 Z983 24),(R Z4889 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2027 u104 104),Z6050,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u24 Z2874 24),Z6687,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3763,Z7479,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4193 u87 87),(R (R Z7716 u104 104) u118 118),(R u65 Z233 65)⟩,⟨(R u90 Z1271 90),Z5266,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u76 Z2278 76),(R Z6215 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3140 63),Z7067,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4492,(R Z7800 u104 104),(R u76 Z595 76)⟩,⟨(R Z1526 u26 26),(R Z5452 u87 87),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R Z2505 u104 104),(R Z6456 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3272 63),(R Z7183 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4778 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1821 36),Z5743,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2682,Z6612,Z2682,Z2682⟩,⟨Z3591,Z7302,Z3591,Z3591⟩⟩,⟨⟨Z1074,Z5062,Z1074,Z1074⟩,⟨(R u42 Z2087 42),Z6091,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2946 113),(R Z6889 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3858,(R Z7614 u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7654 u92 92),(R u65 Z25 65)⟩,⟨Z1094,Z5116,Z1094,Z1094⟩,⟨(R u42 Z2144 42),Z6138,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3024 63),(R Z6976 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4296,Z7742,(R u15 Z309 15)⟩,⟨Z1364,(R Z5323 u87 87),Z1364,Z1364⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨Z3201,Z7125,Z3201,Z3201⟩⟩,⟨⟨Z669,Z4628,(R (R Z7825 u104 104) u118 118),Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5505 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6538,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R (R Z7235 u82 82) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4808 u72 72) u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),Z5837,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,Z7388,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4008 u72 72),(R (R Z7672 u92 92) u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1186 24),Z5184,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2211,Z6159,Z2211,Z2211⟩,⟨Z3082,(R Z7018 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),(R Z4328 u87 87),Z7762,(R u65 Z440 65)⟩,⟨Z1452,Z5370,Z1452,Z1452⟩,⟨Z2384,Z6312,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z7143 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z713,Z4700,Z7843,Z713⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5628,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6562 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,(R Z7256 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z964 u87 87),(R Z4847 u72 72),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6670,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,(R Z7446 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z4132 u87 87),(R Z7690 u104 104),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1202 24),(R Z5220 u87 87),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u42 Z2243 42),(R Z6196 u82 82),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3111,(R (R Z7046 u82 82) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z525 15),(R Z4368 u87 87),Z7782,(R u15 Z525 15)⟩,⟨Z1497,(R Z5435 u87 87),Z1497,Z1497⟩,⟨Z2475,(R Z6422 u104 104),Z2475,Z2475⟩,⟨(R u127 Z3259 127),Z7164,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4757 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1773 36),Z5704,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,(R Z7282 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4893 u72 72),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u36 Z2036 36),Z6064,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6694 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3773,Z7485,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z244,Z4204,Z7722,Z244⟩,⟨(R u90 Z1320 90),Z5299,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2300,(R Z6220 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z7107 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4508,Z7804,(R u76 (R u68 Z606 68) 76)⟩,⟨(R u90 Z1532 90),(R Z5459 u87 87),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),(R Z6476 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4783 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1829 36),Z5748,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2691,(R Z6624 u118 118),Z2691,Z2691⟩,⟨Z3602,(R Z7334 u92 92),Z3602,Z3602⟩⟩,⟨⟨(R u24 Z1078 24),(R Z5073 u87 87),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2109,Z6100,Z2109,Z2109⟩,⟨(R u113 Z2955 113),(R Z6902 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3862,Z7629,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29565 ok29565)
