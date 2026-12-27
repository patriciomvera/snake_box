import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s13848 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1099008064269221996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 855784546461073558) (lf 16040943819) (lf 927843788759089210)) (node (node (lf 81000834017446539126980612) (lf 1098971775351734308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 110514274869385) (lf 140754200477912) (lf 918820091528314908)) (node (node (lf 188425) (lf 1098993765584699474) (lf 188425) (lf 188425)) (lf 48933972369477) (lf 3473695) (lf 927853679062138956)) (node (lf 12282290311) (lf 53332555767837) (lf 100066498052112) (lf 1826852))) (node (node (node (lf 1089541) (lf 9127559176) (lf 1089541) (lf 1089541)) (lf 516143) (lf 7449731119) (lf 119859855229018)) (node (node (lf 9731956875) (lf 16375513124) (lf 9731956875) (lf 9731956875)) (lf 120410282221707) (lf 2007277) (lf 963880277192015916)) (node (lf 51129237069837) (lf 48934106587207) (lf 3359035) (lf 860268901815189512)) (node (lf 59926403964965) (lf 106390194929471084095537184) (lf 837759151358033948) (lf 891817741525762098))) (node (node (node (lf 4764803079) (lf 9002812825677532119052) (lf 4764803079) (lf 4764803079)) (lf 97926681115941660810297348) (lf 140753663541484) (lf 117660831105108)) (node (node (lf 720655664502898824) (lf 972870984175124522) (lf 720655664502898824) (lf 720655664502898824)) (lf 59929625468941) (lf 2023647) (lf 105565600006202)) (node (lf 1269911) (lf 6510288983) (lf 3490127) (lf 1098983321566609416)) (node (lf 1581231) (lf 1990891) (lf 109964249595948) (lf 122608700588100))) (node (node (node (lf 13490069641) (lf 7748515297854340235284) (lf 13490069641) (lf 13490069641)) (lf 7896134315035445444742) (lf 2023543) (lf 918813493921415184)) (node (node (lf 696341) (lf 972885278631592004) (lf 696341) (lf 696341)) (lf 1071978770998051014) (lf 3326211) (lf 963882483328925772)) (node (lf 15100813457) (lf 67626206978123) (lf 3178861) (lf 1062972117002059788)) (node (lf 1089971177395601554) (lf 7047274567) (lf 136352529498158) (lf 14966997074)))) (node (node (node (node (lf 1335429) (lf 7969660047360073564168) (lf 1335429) (lf 1335429)) (lf 9076653868811560468630) (lf 9224444023324234301610) (lf 136351925428282)) (node (node (lf 112710479093899) (lf 1062947375842476068) (lf 112710479093899) (lf 112710479093899)) (lf 972888033719779464) (lf 8255135803) (lf 981870486714220572)) (node (lf 3959660571) (lf 64327672045651) (lf 3309861) (lf 8265123241897275113548)) (node (lf 1360008) (lf 1826911) (lf 105564056190992) (lf 134153237332004))) (node (node (node (lf 2483134469) (lf 6272559594774731063308) (lf 2483134469) (lf 2483134469)) (lf 1564847) (lf 16040943823) (lf 131954483134576)) (node (node (lf 13892706439) (lf 134148203970596) (lf 13892706439) (lf 13892706439)) (lf 8634058123378647646346) (lf 1056879) (lf 963882476215304236)) (node (lf 10537361557) (lf 119311441748167) (lf 3178821) (lf 860280996443275272)) (node (lf 1433647) (lf 140752589668512) (lf 927831143905607708) (lf 945860937054306354))) (node (node (node (lf 13355786375) (lf 111060070252556) (lf 13355786375) (lf 13355786375)) (lf 918844288368394372) (lf 16577896691) (lf 16644595796)) (node (node (lf 10403094675) (lf 134152364916786) (lf 10403094675) (lf 10403094675)) (lf 130305886822541) (lf 8657969249) (lf 12886392916)) (node (lf 1564823) (lf 6510288969) (lf 3391835) (lf 1004393985764278284)) (node (lf 1581201) (lf 1990819) (lf 117658683621420) (lf 1099000917779185732))) (node (node (node (lf 2885902347) (lf 7969885233938512265236) (lf 2885902347) (lf 2885902347)) (lf 1646665) (lf 16712130743) (lf 981863889644453904)) (node (node (lf 10470203538) (lf 13288308806) (lf 10470203538) (lf 10470203538)) (lf 8781650092016033906830) (lf 3326217) (lf 119859653066836)) (node (lf 319523) (lf 1126021967331868874) (lf 3457393) (lf 909832138022010900)) (node (lf 417813) (lf 16040911047) (lf 13087801526) (lf 1564776)))) (node (node (node (node (lf 1335431) (lf 8707628889501600137224) (lf 1335431) (lf 1335431)) (lf 12550824091) (lf 16175177963) (lf 112163072270412)) (node (node (lf 702640716170477700) (lf 1062957271447273508) (lf 702640716170477700) (lf 702640716170477700)) (lf 118760746287240) (lf 2056379) (lf 12886392876)) (node (lf 10537361555) (lf 64327672078421) (lf 3326247) (lf 136353803845716)) (node (lf 102816082649227) (lf 778319) (lf 89619862028304) (lf 1099000915765919782))) (node (node (node (lf 9463472261) (lf 891789696731217932) (lf 9463472261) (lf 9463472261)) (lf 614467) (lf 16040714415) (lf 963880284506996808)) (node (node (lf 1224996691971784716) (lf 7305793452179133595690) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 59928551710789) (lf 2105583) (lf 119852807913516)) (node (lf 10537312397) (lf 8191327264458147414166) (lf 3162439) (lf 1004411577682149384)) (node (lf 11745452199) (lf 1925349) (lf 1008895937198424092) (lf 105015306682418))) (node (node (node (lf 13355901063) (lf 972854491500707852) (lf 13355901063) (lf 13355901063)) (lf 1630279) (lf 16577880275) (lf 1008926174237950042)) (node (node (lf 14161207443) (lf 118760409858116) (lf 14161207443) (lf 14161207443)) (lf 129756131049612) (lf 2105537) (lf 131954281726064)) (node (lf 2214830097) (lf 136904298930377) (lf 3408225) (lf 1004400582834143244)) (node (lf 131954281660560) (lf 7047258181) (lf 16644333612) (lf 1098987173548294214))) (node (node (node (lf 11476787339) (lf 972858889547218964) (lf 11476787339) (lf 11476787339)) (lf 57730333745223) (lf 16577781943) (lf 918820090991181852)) (node (node (lf 1237015) (lf 129755928952906) (lf 1237015) (lf 1237015)) (lf 50033618214931) (lf 3408145) (lf 136354475802720)) (node (lf 1400995) (lf 9224371956382669815962) (lf 3187075) (lf 122606686879780)) (node (lf 7852154901) (lf 15503777959) (lf 123157517459552) (lf 16376127604)))) (node (node (node (node (lf 1597579) (lf 108860778528776) (lf 1597579) (lf 1597579)) (lf 1532061) (lf 15906676941) (lf 12886237268)) (node (node (lf 918820095555379332) (lf 1062958370958917668) (lf 918820095555379332) (lf 918820095555379332)) (lf 50033081278475) (lf 2056437) (lf 109964048269356)) (node (lf 14698111123) (lf 64327672045637) (lf 3359023) (lf 1080987063388209236)) (node (lf 1053937981793255562) (lf 1827023) (lf 136350381768720) (lf 14966669354))) (node (node (node (lf 13221601413) (lf 7231889365801174908940) (lf 13221601413) (lf 13221601413)) (lf 1663171) (lf 1657395039200723052) (lf 136353133649996)) (node (node (lf 9731956873) (lf 8707755008982864412714) (lf 9731956873) (lf 9731956873)) (lf 59928551710733) (lf 2056431) (lf 100067235758126)) (node (lf 1319067) (lf 1777753) (lf 3195211) (lf 945860934235734024)) (node (lf 16040452239) (lf 1925351) (lf 13087719468) (lf 13154902084))) (node (node (node (lf 4899086345) (lf 1098959680723779604) (lf 4899086345) (lf 4899086345)) (lf 98531217821732469624815622) (lf 16309182643) (lf 136354475827296)) (node (node (lf 7748434236364146507923) (lf 7969939303522319876164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12322920488879339945998) (lf 17248821441) (lf 981886979388637242)) (node (lf 6509830161) (lf 1117015867454570696) (lf 3162467) (lf 12818939916)) (node (lf 133603213631667) (lf 16443613413) (lf 878304193596047406) (lf 122609103241290))) (node (node (node (lf 24740957921293) (lf 891806189405683748) (lf 24740957921293) (lf 24740957921293)) (lf 48933166948361) (lf 141303956283609) (lf 100066027798556)) (node (node (lf 12282159239) (lf 852060) (lf 12282159239) (lf 12282159239)) (lf 1089988771729391762) (lf 3375389) (lf 136352864305224)) (node (lf 1324114368157466630) (lf 51133398294605) (lf 734172510832263184) (lf 122608834625572)) (node (lf 7852040213) (lf 7315742763) (lf 105565599850554) (lf 1099000918718709842))))) (node (node (node (node (node (lf 1106053) (lf 630578717038575624) (lf 1106053) (lf 1106053)) (lf 1107989974220161190) (lf 16040943787) (lf 963872585778118714)) (node (node (lf 81000834017453136196747268) (lf 882803388063301668) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 119310502125705) (lf 140754200461528) (lf 8043699236229295472668)) (node (node (lf 172041) (lf 1098997064119582808) (lf 172041) (lf 172041)) (lf 64327403610195) (lf 3490079) (lf 963882476215369804)) (node (lf 15503646887) (lf 53332555702301) (lf 107214598701072) (lf 122609640030244))) (node (node (node (lf 872488965) (lf 9127657480) (lf 872488965) (lf 872488965)) (lf 1581247) (lf 16175194347) (lf 123158188548192)) (node (node (lf 13892722831) (lf 118753430536228) (lf 13892722831) (lf 13892722831)) (lf 8634058124478226456770) (lf 140754267570412) (lf 981894675969933356)) (node (lf 85837127537679366701088780) (lf 65426915254343) (lf 3391803) (lf 105012487553032)) (node (lf 59926403964941) (lf 12987084341976450695200) (lf 105564056289308) (lf 1004411580500721714))) (node (node (node (lf 4765048839) (lf 107761535320076) (lf 4765048839) (lf 4765048839)) (lf 97926681115943859833552900) (lf 7852679251) (lf 119857706909780)) (node (node (lf 3422724115) (lf 8707836073776157229098) (lf 3422724115) (lf 3422724115)) (lf 130305886871749) (lf 2023615) (lf 918836590779400250)) (node (lf 1269903) (lf 5973401673) (lf 3539279) (lf 860268902083624972)) (node (lf 1433745) (lf 1925315) (lf 112161125400620) (lf 107764958167108))) (node (node (node (lf 900799099506311300) (lf 7969876226739257507860) (lf 900799099506311300) (lf 900799099506311300)) (lf 8486430125394151096454) (lf 16712130803) (lf 1008911879311720464)) (node (node (lf 5704491029) (lf 9002983993249698086980) (lf 5704491029) (lf 5704491029)) (lf 999912930287337614) (lf 3350935) (lf 981896881838440524)) (node (lf 15101075617) (lf 51133398212635) (lf 3195245) (lf 860280997248581652)) (node (lf 1089973376418857106) (lf 7047274535) (lf 102266796531770) (lf 14497079384)))) (node (node (node (node (lf 1597573) (lf 765686706262540296) (lf 1597573) (lf 1597573)) (lf 11585104751532957909018) (lf 1941613) (lf 136352529596474)) (node (node (lf 86321394720901) (lf 891820483057057828) (lf 86321394720901) (lf 86321394720901)) (lf 110514207752328) (lf 2056435) (lf 1008892084881096732)) (node (lf 6107144219) (lf 51132995624981) (lf 3326245) (lf 1117015866581188684)) (node (lf 32438747504683) (lf 794719) (lf 107215269789712) (lf 1004400584578973734))) (node (node (node (lf 4630618117) (lf 8707529812508821061644) (lf 4630618117) (lf 4630618117)) (lf 1581217) (lf 16040943791) (lf 16644571299)) (node (node (lf 13892968591) (lf 1099008059235991588) (lf 13892968591) (lf 13892968591)) (lf 8634058124478159274122) (lf 115457138689183988937637950) (lf 981896874993221676)) (node (lf 10537361549) (lf 135804250415315) (lf 3195205) (lf 860285394489851912)) (node (lf 11142112669538808283150) (lf 1153045214564909216) (lf 89620667334684) (lf 1004418177570586674))) (node (node (node (lf 11208351879) (lf 118756651761676) (lf 11208351879) (lf 11208351879)) (lf 8412634141899923931268) (lf 16846332147) (lf 1008923977362178134)) (node (node (lf 12013707411) (lf 108864805060676) (lf 12013707411) (lf 12013707411)) (lf 129756131049668) (lf 2105593) (lf 117660630564950)) (node (lf 1826967) (lf 123709622509769) (lf 3178845) (lf 860280996711710732)) (node (lf 1974465) (lf 8929278100447367282850) (lf 119857706909740) (lf 13289119814))) (node (node (node (lf 5033517067) (lf 118757188632596) (lf 5033517067) (lf 5033517067)) (lf 48933166964805) (lf 16577880279) (lf 1008885487811330064)) (node (node (lf 10000416900) (lf 13288407110) (lf 10000416900) (lf 10000416900)) (lf 1728595) (lf 3293453) (lf 123158187999316)) (node (lf 352291) (lf 999919527894007962) (lf 3482023) (lf 12819005460)) (node (lf 958515) (lf 16040911015) (lf 109964250497096) (lf 1826920)))) (node (node (node (node (lf 1597575) (lf 7305793433487435923464) (lf 1597575) (lf 1597575)) (lf 16845856939) (lf 15906726093) (lf 112163273834572)) (node (node (lf 7526974222789667537028) (lf 1098986069003108388) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1663051) (lf 16846315707) (lf 12214501420)) (node (lf 10537361547) (lf 51133264076821) (lf 3162411) (lf 1008926169741606996)) (node (lf 129204361715851) (lf 1843423) (lf 981874338628845584) (lf 860285396771553322))) (node (node (node (lf 10000343173) (lf 9395535884) (lf 10000343173) (lf 10000343173)) (lf 680003) (lf 8855513644349823500462) (lf 981894683016511560)) (node (node (lf 1224996691971784712) (lf 882798992432857130) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 42336231399437) (lf 2105567) (lf 123151745450028)) (node (lf 720662262378037388) (lf 9076798002144061571222) (lf 3211591) (lf 909832137216704520)) (node (lf 11745452175) (lf 1990885) (lf 1080953531236483100) (lf 1062954527366152242))) (node (node (node (lf 13356032135) (lf 8707836057283482812428) (lf 13356032135) (lf 13356032135)) (lf 47834058006599) (lf 16577880243) (lf 136354072911962)) (node (node (lf 12013756563) (lf 13154091076) (lf 12013756563) (lf 12013756563)) (lf 1062962225558880396) (lf 17249018097) (lf 16644571318)) (node (lf 6509830173) (lf 123159866687688) (lf 3473761) (lf 1004410478438940684)) (node (lf 1466419) (lf 7047258149) (lf 16644595756) (lf 1099000917913403462))) (node (node (node (lf 11476885643) (lf 972858890352525332) (lf 11476885643) (lf 11476885643)) (lf 48933166964745) (lf 16577650871) (lf 85767544471580)) (node (node (lf 712727) (lf 14496268376) (lf 712727) (lf 712727)) (lf 63227757748243) (lf 3457297) (lf 1117004871196311624)) (node (lf 1466531) (lf 53332555817045) (lf 3416479) (lf 105015306240036)) (node (lf 303125) (lf 13282160193960349040712) (lf 123158390030432) (lf 16376389748)))) (node (node (node (node (lf 1335443) (lf 7969885227341442498568) (lf 1335443) (lf 1335443)) (lf 1581213) (lf 1080994218402152652) (lf 13087801428)) (node (node (lf 3154255887) (lf 14496235556) (lf 3154255887) (lf 3154255887)) (lf 99740291233316286277107722) (lf 2056429) (lf 112163071557676)) (node (lf 14698111115) (lf 51132995510293) (lf 3408175) (lf 136354475016276)) (node (lf 1053944578863022218) (lf 1843297) (lf 136352529252368) (lf 1062972119015325738))) (node (node (node (lf 13221666949) (lf 7305676342096147333132) (lf 13221666949) (lf 13221666949)) (lf 1728707) (lf 1657395039200723048) (lf 1008919577168183374)) (node (node (lf 9731940489) (lf 118758665027626) (lf 9731940489) (lf 9731940489)) (lf 59929625468997) (lf 2056415) (lf 136352328171566)) (node (lf 1319063) (lf 53332287348821) (lf 3359055) (lf 972882532000006152)) (node (lf 131403384971431) (lf 1990887) (lf 12886237228) (lf 14966882372))) (node (node (node (lf 9740205138888510980100) (lf 6567806583544469602324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 118211393167559) (lf 16712114419) (lf 136355549306992)) (node (node (lf 1220629) (lf 945863680062013508) (lf 1220629) (lf 1220629)) (lf 12322920488879339913230) (lf 3162371) (lf 1008908577555513402)) (node (lf 10805813393) (lf 136354476007624) (lf 3342691) (lf 14966423564)) (node (lf 133603213598867) (lf 15906676933) (lf 107215270035502) (lf 1062960575552520266))) (node (node (node (lf 42333143965709) (lf 11408850980) (lf 42333143965709) (lf 42333143965709)) (lf 57729259970569) (lf 140754200477940) (lf 837755298235498524)) (node (node (lf 14429642887) (lf 15838576732) (lf 14429642887) (lf 14429642887)) (lf 1089990970752647314) (lf 3391773) (lf 8265105225299742343240)) (node (lf 12282355879) (lf 51133398294557) (lf 89619861700624) (lf 111063492804644)) (node (lf 100617327796375) (lf 7181262891) (lf 107215270133818) (lf 129755190755420))))) (node (node (node (node (node (lf 1138821) (lf 6272523563778688778248) (lf 1138821) (lf 1138821)) (lf 1107989974220161174) (lf 16846250187) (lf 1008908582051905594)) (node (node (lf 86321394720907) (lf 11945787428) (lf 86321394720907) (lf 86321394720907)) (lf 119310502109321) (lf 2056315) (lf 8265060165114212745244)) (node (lf 5972860937) (lf 48933972369429) (lf 3178789) (lf 981896874993287244)) (node (lf 8486322024707295297670) (lf 51132995575837) (lf 837759150552727568) (lf 14966030372))) (node (node (node (lf 2483101701) (lf 972852293282758664) (lf 2483101701) (lf 2483101701)) (lf 1564859) (lf 16175194343) (lf 123158390112352)) (node (node (lf 11745222795) (lf 118754235842596) (lf 11745222795) (lf 11745222795)) (lf 8043708269824413548682) (lf 1056891) (lf 1008916274136809516)) (node (lf 10478164982626875818004) (lf 48934106488855) (lf 3350935) (lf 122604673597448)) (node (lf 59926403915789) (lf 12987084341976450662432) (lf 107215269888028) (lf 909832140035276850))) (node (node (node (lf 10134560903) (lf 8707745985290935238668) (lf 10134560903) (lf 10134560903)) (lf 112713432342661) (lf 7986896947) (lf 123156241842260)) (node (node (lf 5570207763) (lf 9002893911361545863218) (lf 5570207763) (lf 5570207763)) (lf 112713566560397) (lf 1958079) (lf 102266795884602)) (node (lf 1564827) (lf 6510288981) (lf 3408215) (lf 105012755988492)) (node (lf 1974447) (lf 1925283) (lf 113260637044780) (lf 1062972120760156228))) (node (node (node (lf 2885787659) (lf 882786896999645204) (lf 2885787659) (lf 2885787659)) (lf 8486466154191170060422) (lf 16712130791) (lf 136352327925776)) (node (node (lf 85771907383428) (lf 1098986069003305028) (lf 85771907383428) (lf 85771907383428)) (lf 1071978770998050958) (lf 3178761) (lf 1008918479602712652)) (node (lf 1335331) (lf 104576584825608357357961242) (lf 3342701) (lf 860285395295158292)) (node (lf 8929061901273685835922) (lf 7986798631) (lf 107214867447866) (lf 14967046232)))) (node (node (node (node (lf 1138823) (lf 1062924286098178056) (lf 1138823) (lf 1138823)) (lf 11585104751532957843482) (lf 62129722466349) (lf 109964049014856)) (node (node (lf 112710479126669) (lf 972885277557686308) (lf 112710479126669) (lf 112710479126669)) (lf 972888033719779464) (lf 2056427) (lf 1080949679992766492)) (node (lf 3959644179) (lf 64327135158341) (lf 3162407) (lf 981897974504915022)) (node (lf 58827831894059) (lf 778331) (lf 900827137522073616) (lf 12819152934))) (node (node (node (lf 4630683653) (lf 801717702841630732) (lf 4630683653) (lf 4630683653)) (lf 565315) (lf 16040911055) (lf 16644595904)) (node (node (lf 7600842263877932630150) (lf 97867943788586) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1679437) (lf 2105595) (lf 136353132675116)) (node (lf 10805813397) (lf 135804116164759) (lf 3293509) (lf 882810539452432392)) (node (lf 11142328850567594852366) (lf 106994141370981130044981282) (lf 963877533110681628) (lf 105015306584114))) (node (node (node (lf 13355835527) (lf 9395994636) (lf 13355835527) (lf 13355835527)) (lf 1026930679425286276) (lf 16443662547) (lf 136353804476502)) (node (node (lf 14161191059) (lf 7969885260326791331908) (lf 14161191059) (lf 14161191059)) (lf 112713499443340) (lf 2105585) (lf 119859653820506)) (node (lf 1564815) (lf 136904298930391) (lf 3318163) (lf 1004396184787566604)) (node (lf 1974417) (lf 1876069) (lf 123156241842220) (lf 14966898758))) (node (node (node (lf 11476770955) (lf 134150351650836) (lf 11476770955) (lf 11476770955)) (lf 57729259987013) (lf 16577880247) (lf 783712100156801052)) (node (node (lf 85771907383428) (lf 972886378143219782) (lf 85771907383428) (lf 85771907383428)) (lf 50033618231379) (lf 3326221) (lf 16644571220)) (node (lf 417827) (lf 1126021967331868826) (lf 3506545) (lf 14966489108)) (node (lf 3422855189) (lf 16577781959) (lf 13087719508) (lf 15839256684)))) (node (node (node (node (lf 1204363) (lf 107761266884616) (lf 1204363) (lf 1204363)) (lf 9224227823600260169882) (lf 16175177957) (lf 113262583898190)) (node (node (lf 918813498284261508) (lf 972886377069330468) (lf 918813498284261508) (lf 918813498284261508)) (lf 50033081294923) (lf 16846119099) (lf 16644489260)) (node (lf 14698127515) (lf 64327403610181) (lf 3309867) (lf 1080983764853276756)) (node (lf 837765199679471754) (lf 1827035) (lf 1008895936393117712) (lf 891817740988891178))) (node (node (node (lf 13221568645) (lf 972854491231846412) (lf 13221568645) (lf 13221568645)) (lf 1614019) (lf 1974385) (lf 136352865214536)) (node (node (lf 1224996691971768328) (lf 8707746001783609655338) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 59929625469003) (lf 2105535) (lf 1008923970718318636)) (node (lf 221199) (lf 9076798002144061472918) (lf 3293511) (lf 12818907144)) (node (lf 16040452267) (lf 1876163) (lf 136352529350684) (lf 1098983324385181746))) (node (node (node (lf 7305658333200028598407) (lf 882786895388770324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 47834057990151) (lf 16846315731) (lf 136354073174106)) (node (node (lf 14161240211) (lf 13154189380) (lf 14161240211) (lf 14161240211)) (lf 129756131000460) (lf 17249018081) (lf 1080969476168351802)) (node (lf 270353) (lf 136354476007638) (lf 3490145) (lf 1004411577950584844)) (node (lf 7718002739) (lf 7315693605) (lf 100067236405294) (lf 14966931530))) (node (node (node (lf 13624500363) (lf 801734195516096548) (lf 13624500363) (lf 13624500363)) (lf 57729259986953) (lf 9150697582724241866934) (lf 1008892084880769052)) (node (node (lf 12282159251) (lf 14496366680) (lf 12282159251) (lf 12282159251)) (lf 1089990970954113218) (lf 3490065) (lf 963880277192114248)) (node (lf 10773348923200854310916) (lf 53332555817037) (lf 3359103) (lf 107764957872164)) (node (lf 958501) (lf 1621353597059760200) (lf 131953610481776) (lf 122609640112210)))) (node (node (node (node (lf 1597587) (lf 115457848393736) (lf 1597587) (lf 1597587)) (lf 12886425756) (lf 7584211023) (lf 117660831973462)) (node (node (lf 5301739535) (lf 753700) (lf 5301739535) (lf 5301739535)) (lf 120410416455883) (lf 2105589) (lf 16644571180)) (node (lf 14698373275) (lf 64327672045589) (lf 3506479) (lf 1117015867252277334)) (node (lf 8633913991695749628042) (lf 12987084341976450695256) (lf 89620667007004) (lf 1098983323848310826))) (node (node (node (lf 1105927) (lf 93467883945996) (lf 1105927) (lf 1105927)) (lf 46734412161093) (lf 16175194349) (lf 1080977171206242382)) (node (node (lf 10805715085) (lf 11409260586) (lf 10805715085) (lf 10805715085)) (lf 51132458639373) (lf 2056383) (lf 981880382318870574)) (node (lf 1319055) (lf 5973401685) (lf 3408207) (lf 105012488011784)) (node (lf 131403384971407) (lf 1892547) (lf 13087801388) (lf 1004418178778546244))) (node (node (node (lf 9731907719) (lf 7231925398996240449556) (lf 9731907719) (lf 9731907719)) (lf 113812943986823) (lf 16712114405) (lf 136355549569136)) (node (node (lf 237589) (lf 9002956971651933814852) (lf 237589) (lf 237589)) (lf 131405532717255) (lf 3187075) (lf 136352865189960)) (node (lf 15100813469) (lf 1794139) (lf 3178857) (lf 105012756447244)) (node (lf 837769598262853778) (lf 16443547845) (lf 900827139535339566) (lf 1062972121162809418))) (node (node (node (lf 42334217707533) (lf 945849385739436068) (lf 42334217707533) (lf 42334217707533)) (lf 57730333745161) (lf 1153058410315284696) (lf 105563585937436)) (node (node (lf 14429905047) (lf 972892974407680082) (lf 14429905047) (lf 14429905047)) (lf 8929206034056095482002) (lf 3473693) (lf 1117010368754532424)) (node (lf 11745419399) (lf 51133398229021) (lf 107212047745040) (lf 122609103093796)) (node (lf 135801968418983) (lf 15906726091) (lf 900822190994817082) (lf 129757338239068))))) (node (node (node (node (node (lf 1204357) (lf 8707493781512778776584) (lf 1204357) (lf 1204357)) (lf 1107989974220062870) (lf 15772246187) (lf 1080966176089964602)) (node (node (lf 112709673787531) (lf 97862709297188) (lf 112709673787531) (lf 112709673787531)) (lf 118760746303684) (lf 8255332443) (lf 927827290783072284)) (node (lf 270345) (lf 51132995625029) (lf 3195173) (lf 1008918473160163404)) (node (lf 1368201) (lf 12839352759550854397980) (lf 878304191582781456) (lf 12818645028))) (node (node (node (lf 4630585349) (lf 666609713080860684) (lf 4630585349) (lf 4630585349)) (lf 1564855) (lf 16175194319) (lf 131954281570416)) (node (node (lf 13892706443) (lf 1062968266563715108) (lf 13892706443) (lf 13892706443)) (lf 8634004080183119200394) (lf 1056887) (lf 112155823800364)) (node (lf 10478164982626875817996) (lf 103367511432038939215151126) (lf 3547567) (lf 1004393985495842824)) (node (lf 1351139264859291684) (lf 140752589668568) (lf 900827138327379996) (lf 12819251250))) (node (node (node (lf 11208302727) (lf 8707754992490189996044) (lf 11208302727) (lf 11208302727)) (lf 1026932878649893058) (lf 7718199347) (lf 123158389325908)) (node (node (lf 10134659219) (lf 118759201898546) (lf 10134659219) (lf 10134659219)) (lf 130305886871693) (lf 9445859000902036996286) (lf 112163072426060)) (node (lf 1237135) (lf 5973385289) (lf 3359067) (lf 122604942032908)) (node (lf 12953444497) (lf 1990851) (lf 10939433004) (lf 1098986074036666436))) (node (node (node (lf 5033271307) (lf 9002893894868871446548) (lf 5033271307) (lf 5033271307)) (lf 8486466157489704943750) (lf 16712130775) (lf 900799095949033488)) (node (node (lf 85771907383428) (lf 118760544075846) (lf 85771907383428) (lf 85771907383428)) (lf 1071978770998018190) (lf 3293449) (lf 136353133625420)) (node (lf 303139) (lf 104576584825608357357895706) (lf 3375473) (lf 882810540257738772)) (node (lf 417829) (lf 6912794663) (lf 12886392995) (lf 1826908)))) (node (node (node (node (lf 1204359) (lf 7231889363602151653384) (lf 1204359) (lf 1204359)) (lf 12550824107) (lf 13429720636300764741676) (lf 109964250579016)) (node (node (lf 112710479093893) (lf 107759119400996) (lf 112710479093893) (lf 112710479093893)) (lf 118760746303624) (lf 2056411) (lf 8265123215508996046876)) (node (lf 6107389979) (lf 51133264076869) (lf 3309863) (lf 981902372551442516)) (node (lf 90068884532266470469812234) (lf 778327) (lf 927831143100301328) (lf 14966636582))) (node (node (node (lf 4630814725) (lf 882782497342259212) (lf 4630814725) (lf 4630814725)) (lf 581699) (lf 16040911023) (lf 109964249694280)) (node (node (lf 1187857) (lf 9002812842170206535722) (lf 1187857) (lf 1187857)) (lf 51132458688581) (lf 2105591) (lf 117653516222508)) (node (lf 10805813389) (lf 9076798002144061571270) (lf 3342661) (lf 891817738707189768)) (node (lf 11142328850567594819598) (lf 1892581) (lf 981874339434151964) (lf 122607492628530))) (node (node (node (lf 11208417415) (lf 129751768203276) (lf 11208417415) (lf 11208417415)) (lf 1026932878448541828) (lf 16443662515) (lf 136353804738646)) (node (node (lf 12013723795) (lf 111063828348996) (lf 12013723795) (lf 12013723795)) (lf 1062962225558880396) (lf 2105569) (lf 123158188703840)) (node (lf 8191210140627507527822) (lf 136903762043081) (lf 3375457) (lf 860285394758287372)) (node (lf 16174817425) (lf 7315726437) (lf 131952334995500) (lf 122608834805830))) (node (node (node (lf 13624254603) (lf 945837291782946836) (lf 13624254603) (lf 13624254603)) (lf 40136939708425) (lf 16577781975) (lf 105563585609756)) (node (node (lf 10470203524) (lf 13556744266) (lf 10470203524) (lf 10470203524)) (lf 63228026216531) (lf 3375377) (lf 1008926176184107098)) (node (lf 1368227) (lf 1126021967331803290) (lf 3539313) (lf 1062954525352886292)) (node (lf 7852154917) (lf 16577781927) (lf 117659959320662) (lf 15839518828)))) (node (node (node (node (lf 1335435) (lf 7969876220142187741192) (lf 1335435) (lf 1335435)) (lf 1581243) (lf 16175177933) (lf 113262785462350)) (node (node (lf 918820095555379338) (lf 108858631045156) (lf 918820095555379338) (lf 918820095555379338)) (lf 58829979639883) (lf 16846332141) (lf 918836583665713196)) (node (lf 12550627475) (lf 48933972254741) (lf 3391789) (lf 136354072313940)) (node (lf 1053944579064422562) (lf 1827031) (lf 1080953530431176720) (lf 12819185706))) (node (node (node (lf 10000375941) (lf 1098955282677268492) (lf 10000375941) (lf 10000375941)) (lf 1630403) (lf 62129856946281) (lf 112155823800355)) (node (node (lf 9731956877) (lf 891806191687614506) (lf 9731956877) (lf 9731956877)) (lf 51132458688525) (lf 2056439) (lf 927841590474031150)) (node (lf 86441664369572614215221262) (lf 9076798001593970114710) (lf 3162443) (lf 14966390792)) (node (lf 16040452263) (lf 1876131) (lf 12215148588) (lf 1004413780731969604))) (node (node (node (lf 1122313) (lf 9932406804) (lf 1122313) (lf 1122313)) (lf 98531217785703672605851654) (lf 16846315699) (lf 136354475565152)) (node (node (lf 14161436819) (lf 129755526299716) (lf 14161436819) (lf 14161436819)) (lf 43435743043599) (lf 17248952545) (lf 136352328269882)) (node (lf 794657) (lf 136354006221000) (lf 3514795) (lf 909832137485139980)) (node (lf 102816619585683) (lf 6778560549) (lf 107214598946862) (lf 1004418179181199434))) (node (node (node (lf 1155085) (lf 882798990016725028) (lf 1155085) (lf 1155085)) (lf 57730333745221) (lf 136905775554777) (lf 1080949679992438812)) (node (node (lf 14429642899) (lf 129756868477016) (lf 14429642899) (lf 14429642899)) (lf 981902380672499858) (lf 3522833) (lf 1008916274136907848)) (node (lf 1368103) (lf 53332555816989) (lf 3383707) (lf 122608700391460)) (node (lf 958485) (lf 7315742795) (lf 131954483052656) (lf 1098993770618060882)))) (node (node (node (node (lf 7158066364012550996100) (lf 118756383326216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 516155) (lf 7584210991) (lf 119859653664858)) (node (node (lf 5301985295) (lf 15838576676) (lf 5301985295) (lf 5301985295)) (lf 129206509478091) (lf 2105581) (lf 109956800512044)) (node (lf 1286173) (lf 1761367) (lf 3522863) (lf 1004379691844468744)) (node (lf 24741897609229) (lf 12986944728738600517664) (lf 107214598799388) (lf 882810542271004722))) (node (node (node (lf 2617319431) (lf 7969759128750899150860) (lf 2617319431) (lf 2617319431)) (lf 97926681079912863791333380) (lf 17248952557) (lf 136353267867726)) (node (node (lf 10805715081) (lf 129753781469226) (lf 10805715081) (lf 10805715081)) (lf 59928551661581) (lf 2023663) (lf 1008901980485746734)) (node (lf 1564833) (lf 53332287348809) (lf 3457359) (lf 1062954524547579912)) (node (lf 8781505959233624260750) (lf 1892515) (lf 109962102112300) (lf 1004421477313478724))) (node (node (node (lf 9731907717) (lf 97866467393556) (lf 9731907717) (lf 9731907717)) (lf 8486466157489772093634) (lf 136355885498596) (lf 702640709660016656)) (node (node (lf 5704491029) (lf 972885277826285636) (lf 5704491029) (lf 5704491029)) (lf 113813078204559) (lf 3219847) (lf 112163071623244)) (node (lf 12953329809) (lf 51133398278219) (lf 3211625) (lf 1062954524816015372)) (node (lf 1089973376620322978) (lf 1892455) (lf 136351120121902) (lf 14094426194))) (node (node (node (lf 42334217805837) (lf 972870983906312228) (lf 42334217805837) (lf 42334217805837)) (lf 119310502125765) (lf 136905708437720) (lf 900805693018800156)) (node (node (lf 963870385950048390) (lf 9002984000946279481426) (lf 963870385950048390) (lf 963870385950048390)) (lf 51133264076883) (lf 3359007) (lf 1117015866312753224)) (node (lf 15503581351) (lf 53332555767885) (lf 878297594512916496) (lf 1564708)) (node (lf 135801968418967) (lf 15906726059) (lf 900827140340645946) (lf 134153237332072))))))
set_option maxRecDepth 524288 in
private def p13848 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x148427b851f0ace25ea4c2c41f0136153c2a9893509e615244bdc94112f602c2276c4ed0ac9260e277841d052a148416c446b88d6131a4c0c29512ff108416c497d88a6131a0c7c421031d25ee0d1843892f3137c28345698ad202c24bbc09b016125d61ff819692e70f7448a4971831608324b7c4cf12bd25b602c80b2853b045414e45718ae210e24b5c4bf0881259603c896492d3133c4ac40b580b20d2405a8967921e0e924b2c09b031602c44a0892d926a13ba1b3c489052a0d9a2bbc90d040d124e04f82da86e312541b8413582a601e449f892d0aa604d427980b083b710742bb41178926045c0ed821489f314ec27c4963834a20f24b0c10f0912083241fc83f034a230a4afc15d0751257608a836e92b70fc413241438286030214ec29d06dd25660b083a8925b054c496494f82b2027420e84390ada155427a8525074a02cc16d833900ae09441444939823a12541b749318316063a496c93f125724cc0934577813a0b622bac109024d15ce247836e84a7107412982da8ae315ac1d2456f874615ae2aa856c8ad3148427744fd89e613f22adc93f121e02ca2acc0b1087213dc2b74557884e0b9a28bc42708810f9606b845903c5069e28b81a682d305a41f2412382a6048a2a6c92d125515061c6894e888b088422244d987261362293c22d1271095e1c68930835b08bc12b418f844206b20b5c16b031d0e8e1c583a284b308bc12c417982d205e20d7c221035d06ae11081aa847f08b411f4243845a090a1b3c38d06cd0b661c882d88a3f149c28f44f78a4e13da09bc557026d14962ab854089eb155c27a40018a4a0002285c5250a1513b629284ec89d3149427444eb8a9a13aa2a4c56b0ad114fe2b5853e8a8f15cc2a445238ae6148a28bc5730a2d12ae2bb84aa89c315dc270453b8aee151a290c5770a75140e2bb8520875b15c41d644db8ae2136a255c57509550eb62ac83ac8a03156c1d641378a0604da27fc501026d138627f81368003138400044db89b60002483c2d50551082e10f820a841b087c1064365871a0d92193c38f064d0b6e1c882da853708c414d43a187160e821cec38b07390e7e1c5839e862f0c5c483495582e225524a9c39512a5093611a824c81df0e54077494982e2252249fc159127d24de11c893685fb116417e492f847224ba492c22f124906fe11481be85d30e64174419582e206520ccc1710331065e0b88196849708d41254369872a0da2123c235048d0aae11c82aa854b08e415242a384720a8a171c39905c50b861cc82e085cf0e641734203844e080a103c227040d0826113820885eb08ec17a4215844a08520c2c16f0309066e0b8819a83bb05cc0ee41e182e6078217bc23b05ed099611b8264866f0e5c19b4335872e0cd2199c397066508061138200840b089c10241e582e607920efc17303bd078e0b981e2833b05c40ce4267846e099a131c23704c5097e11b825e84c308dc13042a784720a9a154c23905510bee11d82fa865f0e5c1974331872e0cc21b8c39506e10db61ca836c86d70e541b5436f872a0dba1d3c393074d0ea61c983a892a308dc4a849478476251a476c17111d9246e1cb891a925305cc494491d844e24724abc03b0abd25560d980710331254e08d80ee92a3014c1f88266848308b412042f984760be24a7c10f09120bb41b243a587160e92126c0350499253621284230795252e25784b709450be622c80d705f1252611c84070795251e1ca839705e90fbe1f783eb098d14de11d80cd05f1146611d82f889cf153427344e38a6e1462222c09b035d0f961f28445075a05e4271855a91db101c03a819a885710bc21583ca91c305ac032818e919b23b44708275119923b613d826f11d925161a083430dfd250e112844b089e0852296c54d0a590496071812489b313641d44941883e088404d81ac927f0e2c26483a2927b08dc1cc839704cd0eae26c839302c60eaa49dc0a301810bf606b82fc9273009c11f48ad82d605b44564905920a234249bc06f054924d62bb851882470e2c1d181231267154427dc57309f5122e246848b079502662008432812f025c0028098925f01bc15348f191e2235c49788ce91e323c415982b1109d23c647882bf109124c60858366925f0ae4158884285cb0e6405582e4925b24b446b82bd109d24b615d82c1108524ae42688fb057e234a2aac5570aa924a622c80d703c1249e22483cb08ca117a490c3ad1242103a492c3e700860962241c0cb006e04c4072447f890612bc23f4923899a128a490c5610ae2156248fc509009d247623980fd040905d6015816b033e0f5c0ba491b88e603f419940ef891e0db2074c0ef000e03a248cc06d0121245e1c983aa9213031c07240c987ee0ad420740c78192031c0a742e588620b92124c235049114460b9890889c7138c28845358a9a14d2488c4ab087615d429bc5770acd14c62b88536849f08d412744dd89ba14c22afc2351221144e2b885128a6714cc29c425787c2095a26fc4df0abd14ce26f8532922b08d412649138a6e15c42b0491187ba093a076c0cb01d914362b8850c921f154c279c56b09e503ee07b80fb003d243607c80f5003d242e247811506d9017602e805f003d2426065844f03c1206e136827b04ee206a027c16702e9012e025804f029d241e180830f10dd241615f82bb10a1) (ReplayFast.packedGroup 6 0x113c3f840818452088c05d81d0808f069402740018f1a00040d687a68003000412c877f0fd20f4c3c68187009e141c26f804707c21cd402dc27507e9011e0ba878c80031dfc3c6804700021d640cf879680031dfc02d878d008e000416487ed03421e5a02dc7b900b609643bf87e907a6013c3bf87e907a60004156878d13ca142429680c3047d016e3c6818704b21ee43c6877f0fd20f4c00082ad13ca079411f87350a5e142c3c680470efe1fa41e989e500b61e5404081a1029909663c681870efe009439a4247898a12d44e74083810613b4064422f8a2a13ac4eb422d889a14620f2c26d04f61cba023c225044e08a40cb89e303290006000804703ca0f4c1e8877483cb1f0c1eb8786808f1e340008081008d07761d783b9083507561fe892e82db12d4261847a810306b4040877303d612843c4408183ea079c04040c58006003c0754081835a12843da4047808e07d43bf404781021fa44f28225045203140b681ad0ee61ecc01780470772075402781a109c907560b381870e55011e0178225044e08a40c2800d008e1cac0b3804f03421e920d6c225044e08a40ef81dd0776003c0c2416d844a089c3e389d90f3d031611282270f4227643e840c384da09ec11740818186079c3c3406580ca0202061c0c3035a03140c3872c818b03140c3873e818b05b406281870e650316062802f13ca061c397872904da068402785090a5a08fc15d873c82db00bc116824702da0a4c15883f703ca075428082498a16013a123c9e5044e08a41ef83e1030a011c39741e5897a08942628227045207941dc8409030a00340ca422f830e1cba0eac225044e075436141e5844a08a40d08197030e1ca20d6c0c3030e1c8a061c0c302eb27943e540c381861dfa0b3c02704ea14242968527057e0ac40b340c38f72016c13a80c30a4d016e01283e104ea010411482230a5e14ac27484df00b60fcc057843503a1030e01282250446030c3f682bf0562059c02781ed03421d8c4ed874a82cf0f8413a80410a0a142428384dd09ce137c0d6805b07e6055404e84370ad10536112822302ea07b43af89db0edd030e06180c50fb60acc4ea875e818b0894114840700ea0672061c2bf0562030c03680750ead030e11282290329008626f83f480031e344f28225044e08a400083af079a0ec41d983dd07b6061401e800d001e011c0ce81e50042030c13480c50fa21ffc3da878910021e7411783e102da00941fc81a1009e141426e83ad04b2111c18f85190fed03161348225044e0794114819d018a1e843b987b10f261ecc11783e102ce00941fc81a1009e141426e83ad04b2110c3bd40c583de1dfa061c78d000208a411383af030a000c12440218e821c8c0f7872a80031e3406180010042130c4f2814906720cd41138229049e000c003803b006a0614390872f0776146439c8321060a1c0a010c0010f1a008412382850e6900860c3873a80031e344f284c5029a089c11482e70002093c0018005030a0ee415340018f1a2794370831f044a089c114824f000600140038021007600e40c283b907760f7c0ce81e50a321d143b4806704621f2c020876b115a1fa43ef877f0f2e1e9c062800107a60fec22385008dc3030c3c689e5029212f4262814d028a089c2618229049e000c0028007030a0b9c1dc83bb054e1b8419b836f05f51b8611186e08187030c3c643918722027c09b47a5832a1e4a272c1970f25030e4f284c5029a089c114824f048e000c0028007004200ec01a8039030a0ee41dd83df01860b9c15340c3844a089c0f287450ed208c4033876b0e6a1f2c134877f0082089411381e502ce139426e84db04b20314061877b863e14643d444e589ca141402d807d009e07b41e987b08ed31da43bd81ed0f491d163a1874f03da1d124f2c22704520fc4029818493c70ee4006818493c30124132406b80d60fec14d49df8592093a22cc0d708b20792125c03504952756112822913a92776112822912e9276e098821c93b3113c0ef49d780ca020a4eac06d0329274e13a83e1008209624e8c3dd0499273e22089cd8452088c0e849cb819a03aa4e4c3dd138f0a1412649c5883e10e24bec45712f925fe04f897e9343056404e89a10749270e08e849506d9270626a815c937f133c1d444d982c613624dec375052a23ba0aec15d122d05860b089168223056408849bb82b20e92495c15302160ddc49583a0928b251438e40d5869203524dcc0fd066d03561a086fc81a30354068814e936f0d241a286f8936b05ec0df49b3886202ac1734961831625824d8c12d018d26be01d80ea935b01b41ff81989357113c22f412582160dec09249a989120a824c5c4ab1315243e48780b0934f13fc05849a5934a04640ee403f807e05e24d2c92903be115c1b649a381ea08024d0c2d90a7f14fc2a9499f8ada10e24cec0cb03b9266e07e833486d708ec11c836a8543062c4a0899b0419046e150811b06dd264620e84ef09ea14842b689908ab301e42ac499b8a46146a0e9c1d3040926661fa84df0a55265e1ff81c3033126561d883c108bd15a62b482d8891b12340cd45518a8e1542088c09d01610176088811300b9138e271843893270444089801e93230b6c138843a931f113429b44ff89e613fa4c6c5470a79262e2b3843893130b4c4c3c3dd08bd25ee20f809b0a86)) (q (ReplayFast.packedGroup 6 0xf0421945d3882e128a216c16f02e6080a11fc42d047d09be431886904de2022197c23b046e0cba2e8c5d10ba60f2a392c3490d651c8e226845e81ef0cd407b832e8e4301c40cc471f91ea234413688e68e3b0d9c4c683cc8e2f083c0cb470392660e7a380c0fd0411154606e855086370c6c450885703e22212258c4b1097e11ea37bc15b05b503de07b82fa8aeb218c434826d10e50c2e00a811306150dbe0a9857482330dbc1b481190a311bd626483a48ddf0de437746e189920e7229ac8cd0a69031e06380fe8d8b096c21946b981fa081a32bc00f00c50fce13788b68423034c108406580520fcc032464d8de20d143764637823a085229ac8251036205a108c21103c51426001850881cb00dc072450f8a1e14d449240e5826203942b2c0150121155e0bd82068aa30384339452f837610ca280c0cf03c1012602482628887140422140b582aa02d2296c401120d00f61b9803c82cf05640b3402b86ee00aa1c8c22107210f3604f898086cf043c1b3432181f20c82012c025079914a61c287288a17028c2ab4507872a242a27fc4731335120e08a836c8853014413043df828204ec09943d188020aaa1d6c04d029d0c860c08206861703ac09942f186420bc4185827511a90bc6178881486430c84178881286430c2c465431b863607b40fc88c886370c6c436430b84f609bc47542f1904609b440c42ef92fa078a16dc3990146053a162c64d0682195a146c2ed06f621ba120c345067a1c7211fc4290795059e04d890f127d040e04e841d05b5036e036819a809f056c046893a808f1074283402b821600aa01ec33b0a8215441cf402b82a6049a013c0270fca14043f0802b005a0bbc013827106421e3c12883970eda0c2c37a8187051d00b606d802c805700f4280802b05de08fc3f380470fc20d7c3ea40478fc20e5c1ca832105fe1c3a01ec2ef04a2009c01e876d019a1e3c02381870519011e26084b30902011c3f283970dfa0c843f0403d807a061c3c7403d8616009c177804704a20e4c1cb828d005600be37a83410ded00ae3f28027804e1eec01781030eda00ac178875a805f272439b402d80561d6a013c02f004e0eb402782ef04da0f4401e830b005a0902027c02b0eda1d1c01982c4804f0bbc1e88027020600ac3b684a10e8e1d840b3804f03ce06843a8874d041e1b0a1d6c71f0e4a07cc015402f8a0200bc1d681f30f050eb63b680cd075a1e0a017c2ef07be1e0413683d1007a00bc120c99904810f7e18583070eda00dc3c281e707be1eba185c48306161f9a275c2c30545120e28087e7063b0c743f9430b86161f821efc13101d90bbe1cc83970f1e25443e6403d87be0f8c1f0803d09fe14b4285403d87c20f8c0a5839709820e64294803d02061db417781e70906254410385110f15120e1f083e300561db427582ef03ce120c3d1452983ea0bba285c3e10f9913fe1cb83990e62254439344eb872e0e6427542ef872e0e6417743ad819a079c24187aa85e304c407442c581d6079c0658750849300e448a423f872a0e641628936808f09c413687be80571e0411f87ef05e200ac11f852b04921fac02382c10fcd011e1fc83d3081e00a41e9804685e30bc401540478aca142c02342f18a561e62124c1a5033e1e6a11fc02b0a5608fc0cf8798847f00ac27482c3055a00a43f583d3049214bc11f4249805209243f5425587fe066a11fc7bb047e09ec13682770f9a1cdc12a87e484930f4c12442ef87c60f843b889510ef10a0e27f80b280571db406687e100561f9c14182eb86121fca141c02b0fce1f541af84b309820e5423d871684ab0e5c1cc82828487259c059403d872e0e643c889510fa500ae03b876d0dc21ae417587c1059a0acc01587eb07a214043fa806704620e5c1ca83990e421c0c38287010c6e090c17782f1052e14a426d83ad007a095436247218e420acc28087f5072e0e5435582ed0d511c863c281a509421ff2175c6b90a0212ec390872305d61f82394c393072a0dec1c0870885d70c1c1754723856e14041ca87bd06be12843e286ab034a1dda390c077059915ae2b584388d731ae425087dc8d7314043eb87d90f6e0c1c15e807708161ae416986a68dc301dc4ab84a105a11b161ef893d0f9d1b0e22780cb03c51ae60d2877c8ad315a4388469380720f6c4ef456986821c6a296c049127914ae1ca83990a4f01d420382aa8a2b113c0f14509801a0242151c39507320a9415180050762093a272c20f0439063e04f818e85070a0c2724507899224fc282c56b087503361cb8395019914062268946819b033417b42fd84760bf2275c75512a21d22274c3950732139e1fe82a289cb0124130415d899e0572262c05312b5111e26984808887034428c41438272050a21bc19f10210fce275891e85d70bac1f943fb891e0da21f9c36906be0adc38243d787fe106a1e6c3d3009d0ece1fe82a68553101c154431f86b6119c1a9431b83de217a164c3f903462382158c3e3007d016e1f0805a84b311cc4dc41e584be099c024829081871dfc06181e50f3e07b43b341e58efe030c0f2874f03da1d0a0f2c1e503ce1d9418d87ac83cb27543cb8225044e08a436286b903161a4a061c0c30efd06b60038015012905d600081770311030e1128227133a030c3b5414d800205dc02b81888187089411381f903be) (ReplayFast.packedGroup 6 0x4ec19784af046a245c1438547067208f431a434187360d041a28640868714f419e83430c5d14f619c853c8a8f0ce411e83490cb10d0619e83410c8d14f611a8237050d138603d89a687cf11a410143a182620242176c1c9013d095e20f841d0c7e0ba42f0404387ce010a0aec41f0ae1027e2c5862502ba0074009801900160a5412b854105da16940a9809f0bd21872176c3fb003208d404684f8813f0e8404f854f05d90e86009800b003a00640ae829504ae15041fd86210b16189411a837709f202342d242ed8b1618941a080f30a7a0fec31083a105da186a04fc15d052a14f405a85db0c2e027c2c586250716088407984e08a7b0fec310810b021e169410c85fa852b08dc11c872e84af095c1fd862084af162c30b8625016a176c1ba8295079a1c7429e85210bf6151c2a782570432169212bc257094a129a2c5c96902bb02d40e880130016007400c815d0a820b8620b860e82bb18a40ae86250b16056405a85db047208ec2de807d12ee1d8c277818b0a4217ec1e6877c82bb0ab4170815d0c2d18b60ac80b08c530b8430b461389a611ea307c23504720b2a2f4c237047609642f442e1846e08e417040b5838602d227ec23504720234169402b89fa00aa19fc6590992197205ac1c101690a2645481eb110d08f6233832e816b071405a415d8c26162c00c800b047225bc26a85a50126188403d873c816b1cec30980b50c1e0cfc11e861a816b02d439d861305d2185c314858b013a18b41a8815d0512169402b815107f602cc4c18620867f184c31483b5078608d42de841b081a235a05ac73b0c26162c17486170c5208d431284c9016a253c20685bc816b18b42c5860f067e1874264841d002608d40058467065e018c19c8059016a268415988148e77162c39d8057046a08dc14580590c1d1cee314801300161cec26486250c5a1dfc3b780628e77162c31482e90c2e107404e82350472055405984f50ada1cec21c477f846a08ec40a881d10420c1c30d43fb847208ec1fd42e988620ba23bec3710c410ba611b823901560ba2186c8fd11be0c34481436b822a0daa170c42705c11d8e088892d031d1cee20582ca8a2b14541f280d301dd0c6e22f831a8707081c1f6847313c10b261ba838306fe1a220f7c1ef05911c0626584808a7f116c22e83ca89bb0fb423382668667119c19941d5858e075226dc3e512390cfe04e833f04a614fc3ba44a782a60ddc1d142f388e61c02164c4a7112508be11782c88467010411984dd09b60bcc4e9440780ea101c0cc417982f22472381c0910add11ae1cb846a80e3065403887028a0b107c26485050ee91ca626489850ee915160a889648a83184c308801e818f031c0a744f9859a1dac16a44a783de23140f6886687a705c439443278ec622d4448819f1089016e1fc840e804b0f4c012897900b504961bd812509f21502176c4a7094a0bb419383650a8e15122e9c229085e131a0b5c417088100c6018816a8ae7093c478451380c21cfa1b8c11d06e11356267873b0ae5123626685d28147028c17344558012006c073445189aa0e9a21ec43d098d0fde26783a687e7134c220416b80de007a086c4d7074d01a6289806902d6043426d429b87ee0a6a1f8c45b08ba08fa154c22708d2131a0fcc0750551014e02983f083e3119c23d40958012005c04a404b809606120f7c1f103f207bc42e427b84f60fca13ac8b1116609d440743f187e2098a109c213091907c642a81f11105112e22a8451098d11262258449098d1dee24882148ab305442ac477988ca118c1e54777863e11ea06dc3ff01b509860e880ab086209823bac4c913751dce26584a28ee3209c0f8882c8edf13541a883a68ed70ff4155476987da131a3b3c2d1059a1d961ed89148e5305bc0df426185ca23b40df404d809a09822e0c3bf0e5116fe2df85c1003d124e0c7897f0a4a1472013c0270fd50fae20183ea8843108424946b9891e25722b4c4730d71090612085688e4b1c9434f456f8e9215bc427819f113d1abe35983410d5d1d8e3b181a5034621da3b1c839034220ba3abc757119609c446a475784ee09ac47540659136212c45d806511e919f6375867d06ee1ba23a8c2af10910df61be83830e251c4638887508adf1d2445f456b899215ac370452f899215bc21c43eb87d614ba3a4c7490342258a3a4c74910651d5634f83430d5d1d2e3aa874a8e231c4443f81a310691d560d181a510151d464618853033e229a3a7c95307651d3607e83548df70cf437d474b900a06844014749834621ea21bc807086e2032388c1a1107d06ee0dd871a8e0b02ec0c446f98e221be237ec3770e0915c6264840d0ae11be637c833d0df901961e980648e8f05bc0c44745899215c23a1c2410dd901960cf80648e83067c451473f8276051c0604289846e08d414446c587d21b1229ac7110a691cf614a884882f30f9412c4043808605e239dc13907511ce609d82068e6f0efc1e284328e670fa41334731889e0782397c0a305c51c461a183470e211cb640f88d104f623d2395c3e904bd035606a89448803100415340398072024238dc40303311c0e039814e86df1c0c1b74117803a006c08b894c8dff26dc38d83470dfd18de0b881730c3e18dc2fc40e18806065a022c04501fd037606e80e10cf107960f282868e53004413147278776))) (q (q (ReplayFast.packedGroup 6 0x148412985c9069a1742079c4d100220efc134826304460544031809b035210d439b83c900f215144bb86050c0213bc1c9852104a6180c3048467069a131c24780f6816b018c2dd85450bf101fe0a88063013602d405884ef126a250403f80f30b7501fe08f8063020e062c30285fd08aa01fa083c4d90b9902d603c83410b9901fe1e48173076e1dbc18d402b803210d403181a900fd00661b8834306de02d41b580190b4600ac2fc84910c6d00ae01585ba8033018c2e686050b6201e400c815112ee1944278810b09f6041c093402b82b2018c03c802b12ed0dc61a18585042e16221a1c34306de02d403185790b1e16542bd811d82a604240c5818f0a3a146c2aa852312e2129408e83a286870dbc05a8063068618ec2e685b10316054403c818f125a25da1a1c36f0686072c30a85bb00c6062c3b180790b450dbe1b3836b83960d0a1b3c0630c2a08642fc85bb0316124c0c782930a361ae429189610c3d0d0e1a185b30436189a1a1c3430b2d02d605a859712de16cc1a1c1510c7a018c0d485cf00f225dc2778935031e062c03f8606816b25bc00b81710012024405a856f068313642dd40b5802e002404884d702e6006c00883c502e2126c20b82a70752136426a8139042a02d42a0858900c605c403e883d01e7062c2fc40b580c608842bd859d0b86172c04d80f301690cf63578345067a1ad2028c051075902a6054801e867f05642ad4315843607420bcc17900a615a2188c03b1395010e2878042861f0fa43b4400b801614fa018c00b00610c0e005899285ff002c3bc42f3801615da176c00b07e10176005805c847f002c11f42e9801610aa170c00b12990b660058926859f002c24542c58016243207dc00b01f5007e005801e852b002c1e542838ee220da04ec33902c2027203dc31100f509ee226844284eb0e141be410f821e26a212bc2fb10f903ce0b9816f0b6e0bcc07985c8848718ac07385e6847706a40e8423980c2062211bc41f0992138c4a0419d839a189a0c6c5e301ce182204fc20b013e08320b4c1570c45039e0b9816f07cd027e0c68168813b05cc0b782f307ce0b12031c09f00c6070c0e0858880c7018c04f80e7038a07043138615013a10742dd8159015e005c0b880090472102c3a4870300ee02c40ce84ef0a4208da11cc09d083a13240ac84390ab214bc2b685a30a4a08de16c82930d72187c1b98618846b006c00480ea80c7018c04f81c10c4506ae2ce83810b8d06760b8816b91f622740d088bc826b13340b54123910a07a442b411d87021642083c11d0ca2041c2d8411d823a16bc1b985aa823b0ddc1c08642820f0dec3224063813e070c267809f020e257c0318009002e024407383c9003605bc4df83f702720d2c28c80ef09f20a140c4406381ce17044df816300c60474178860c823b00241db8914820f027c08381c50386039c1e283b70836025400b82a7001215ca083c09f0386027c04a81c5076e0f140b8841b0ade170a073c0ab08620f4a05ac38d02160544270409f8baa05cc0b783e70bbd006608e801880c700240088062812711dc23c84c680f70c5418188da803b0c4418782ff11b900660b98171092a0852005c2ed013e00640c3809300f60f1c00e800b03c60f9a005c00b046a08dc143800b0b72072c03d83510436167c2f985830bda17dc1c081348033002c11b82350515004e04e8242801702d4049823704760d0407382590032002c2ff858d0bba18c412b815501360e3c0798282801708dc11a80130016018c17841018e9610da00cc0190afe01642ee40198026002c031810100b2006404983c3033a161c083818b0af9041e11a823704f609d2080c23902ee040408382370476039c12c8093068217fc2c6863101360e3c12b81370a3a007400980190016048c0d54257821e0424319836b0b4d08e6009800b039f018c0c44123831616fa073c093013e004c00c83c3033a002c03185e50686160c2eb821b0b3e02442dc818b00f2201206fc469040d024e10b809e80ff085c0e8407b80fe01ec305407f843201fa03dc0e700f61964049863901be1974324837f0dc2153c29d807f04ae08e435c865506ce0b3a06fc257039e027a03fc257012618e403d8659046e08e414a865500fe142c4de863e80ff16d414a8655021601fc03d86590c92024c31c837f067e037c0914295847208ec1b8860b00fe01ec32c85b502a61924049863906fe039c1b7407f8b6a024c31c83c7076a0f0c1de807f0ba1095e2cd839d00f6196404986390c920dfc0738159073e154c279807d12ee178417481110c7d024e03d86590c9208d411c82e10cba0cfc1fd865506e60e6c2a98549016a178412b859b02ce024c4e24257816a17841cd85530a92153c49a83fb0caa0b8432e825700f60cfc32c80e7052a18fc21c818f08160e740d1892b09fa16d21cec3c7076a0f0c1de85d0873701ec32c864907f619541b982e1067e039c1ce42cf852a18fa049c40b00ee0b3a03dc235047201ec1668019001625bc4b4809080f7192400c800b0c72133c1fd896f12b219542da80930b360de403d884c868717ac02c85828683087c11085d8847b056439440e7867208f40734305860a236a073c33906820d0c32580e71382193a073c3430b5a007411a800b0476190407380df062e2194197c2ff10c108f611b823b0662) (ReplayFast.packedGroup 6 0x15a088c2ff08f5043e25b84ad08f5042e078885681ff03fc023410980ce0612083c44708fe0f6417f41038196007a05ec0bd016e011a07bc2cf094503ce0a2813f026503c60f981f71141037606e80f1108e067c45c40f18342069441d40ed880a0aaa073c1f303ce217a072c86b113607b446340dd906222640d1887881a31d5c38f40bf817e011a066c2a7054a10141b6407f808e0c0c03f405188ce0d3c240401980320142064c019061d004600c80108127006404940c78032031a038c01900e102d600c85d2813f006417740958032112a048c0190891012e00c804a81070064154407f80322422035c019136101a600c80d080cf00641f740578032131a023c019029d010e1a286fa805b0eec22f40278382065200cc0190fcd008601980ec8033006401381770982052c103802d01d203743b64019897612cc1cb83950732128c00c876b09d6005417b804300421fe418387c880430c240104043896612ec2518019073207542958395008e010c3584047805a12cc25d84a3003214ac1cc81d5008e0e4c1bb80430d65011e33980438f321d6c0cf87808033006417587e1019a010a00cc40b005a00641c98395082e1f5402386890d1a0d841b1867d042e19ec1cc8687083a0e4c34584c90296130421c85670a0619e40e9820a808f00b400c841708160e4c1cb8389072a0e64023837702a61c3c38687150992107433e82170db2087c084805705ae267c2aa8137064a0e9202bc39507321c3402b856d0a4a040c2108669038e1af202bc39507321c3420e84c90871011e1c983950e260d841b186eb0726011c1c982170db6006435984170e320a840e086be808f0724335402d8f0207cc016876c80870c743b6402d826200b2020c005002a03aa011c4a105a9008618c87bc80330e4c011802100321a1410d86e480330064010c0210436008c1ca86e306e61b7a010c023072a0084015c02b07021bf2015c68306e61a02011c0230faa0abc3dd802b00461f5415b86930eb5008e27480228057008c3f782b50fa9008e1ca8399126e0a8c01187c505821d4a011c2bb057a1d82010c393072a0064345868506f21a3a00cc393072a14a413a8706802708941c984cf09220c3a008c43f0879002600481cb0485002600c801300c60f240b983b7002e0f140b783bf02e2002400883e70406080432d84b7028208540c685d1021e00843298095053a0242008c5e70022085c0c640118b6e17d4008806302e605c40c58021004603940f581f710b5008600c801100c6062c01089410046102c28d81f5034d00860b98171004207d40f5882d10ea068c44440218022008c010819f034622aa010c01102e6210400881e903ce21640108836804705cc0b888af03ce2202010c01700120e8200cc59901ce1602008c3c9076e117c00c83b70792004422f401b90e20c5c432401180420044250800901ce018c0d4801702e2074410d87030356006a010c01101ce17c200dc06302de062402b85f50b0217c404d833e80231144008816f00120d440e740198026134c25085168027018c00c802b00fe004c0ac809b0992107c2a1852112f6147c27b854f0ace25040d780b301620e8c4e2843b05820fe41e7840f0ac214341584013803201fc05a802b02b2018c264838b083e076c0818067079a006c009852f0e8a0d841b180f08027018c0418297053208c404d8165002624fc19f8167008e153c0118041079e0f8429d840f12421584243806904660d92009c063010605641bb836106c6004c088804309e6154c37a401384620564031809b09920e2c20f82210042141437a8013079e153c0118041126a140c255822f013e06ba010c25109920e2c031841f044205cc0b78339004210ec035891080430f3c1f08271019200842b140838532056404d84c9083e25043b1851d126a155427a85670746129c05989c50876008c1e7808280370d74015807f02b20064264838b00c60f2400d8171047a26141d1836106c60d7c02180f1034a068c12b40f186720944031841f044205cc0b78439131601ae2b6846106460e440788209066a17ba021c15900c6026c264838b083e088408889a709de26441928935008606ba033c07f003202d408181db0056018c04d84c9083e019c28e856d128206bc4e2843b07c60f3c07b806b01e614e411e84df04e20fd207bc2b50572059a079c05b122601aa05ac0630c2a086c10b85c50b521514300406782b2018c04d84f50162019c30a821b0b8a01e42d4406782b2026c27a80b1016613242aa83a30eea0e2c11081db0206019c15b8273016a0c9419d813702420e1c2a58531053601ac11b40b58136107c05a8567126a25040d7806b0a66249205ac41f138a10ec14d853313a501fe01580630b1e162410d82170af215ec08e85848057018c05a8019005606a421a87370792006c03f82230436085c26885b10b5216742d08393021e062c2d78493091e0a4c26383ab06d20cac28c407f80c601fc00c40b5805615e410d836680ff10d411d402b80c606a400c84350e6e005c00880ad005601fc2c785950b0a15ec084839300c6107c0c58493031e133c149851b126a148c2b3820d094a121424485890872164c111816308160da426383ab09460cac13d407f803200ac05a815100c6026c03f80f30b8a17341d5896d07920edc1e283bf09de)) (q (ReplayFast.packedGroup 6 0x130c0ed8148810312d403b813f122e0a140ba4077844a08a411382230da605b40408077010e01040ca87b90942087c011825e810f089411180f3043902063ac8081018501ce1ec810705c2024a036c329045901a61a7828e802f005c052401f8276007a02fc157023101160e6804480ab0c7c0a8404387ba075200fc14700d1002e00587728027128420c83ff02e204441fb801308320ffc0b8801f02a60d5a00fc04509b2133c009805f03a227740da80568027126c1ff80130362065a009c4cf0832277400982c3080e0a2c06480ff003e06d404a401f8832133c00982c305160b1c03a89bf027213641fb835107fe05c4077826d02ce1b4a009c4d9008a07441fb804500260b3413f8245137e04f409d84d902e20644021801f02fa0152021c3f7023626fc09d8139099e0d2c4b789dd01d2083c06c81b50085004e4b789ad00da00e428482e500260a2a02fc49101b623b40918254808b01cc022805f00c2265c04380750ecd01160e18073083226b439f804507fe072438b81d304e501ce1ff8073042e0972039c045094201cc0ee847f00c207a40c386dd01a227842b486d280e7011425083ff07ae09c41ed81f912aa01cc060815f08fe1b72039c1c3135901160e1814f00c205640a783ff033201cc250801513ba132c05f81f1008a02e20a7c14f07fe06644ba800d13ba124424f8109031105664b4835a829f25a425089ad12ea085c05f81890306101c0ac83db0832053c373415987fe05c414a81d904f1048e0028766816305644b380b0809b1314055804d024503e625c848307a103ae07c8200810303ac04081748293052426187e304821bfc140833481d707340758265044e088c36940eb800205dc075818900c2128412340eb800205dc01b8189017608ec07541b183620622132c4c30c262732131c0610521094e1fe825284bb071c0cb40a5852a0ba4052404981a201240fc425987ba0922129c3db0586106a05fc46904a102e605c80be8427015c049899505b102c6058862d023103de1dc83b1132a03da0bec17d03a107d617481d0839f043c251405380a6096202dc9d709da016a059c9291386269202cc187039d00fe33781cb0166197c02c86750ce60d1433b84c90eea153c2a9893509e615240e0866d083e271401f850481670724337405989b219ba01fc3cf02ae026c22280b307c601641fa855d0a1a00fa0dec21304a50686414882b0342209a009c01304c60d2c13341558192099208ec49f093604740db80a8805b0ebc01640dd81ba1c441358326824713140df80ab0e5504660aa8662816b04640fa40a788e202d2001c003001e029a073c0e7024506160338184832709fc171402591d2208444e802511f1006e19c801a814b02940c9419d880606f2081c173020503fe0b880fe831f06740044163855a063a03dc07b02c5046e49c848f02360952053c25d014d05fe0bf81be84f7051c4da425384a6015a13cc91d06a9073e0e780aa82f705ec0e841bd837a1c8213bc1b903a109d60bd856882a712bc0a94273824e1b4a138c3db052109a610881328477001c32b40a7814e0b9a0f6c3490e1500ae015827103d907e639681f904ee09f440a41f991aa09e441140a983f2015a053c0a7015107d63a784e682330bd428c81f5023107e6033843280f709cc1bf83730dc5007603d801d03f20c6413441f9803a08ec47141ed805607e40f6407b861a01ec4728301120109ce37786e484e307b41bc83850d1d09b616682dd09f1054e25b84bf0986054a134c30911b1097e2b7869a84af001c2b2415186a604dc19b40cf801e02b40674145839a002421184250289010e04a82f4805f010c01741258cc21aa433886ab0d4e1a5c0a8812480d30cb4034405380a6095a0d1c1a300ad064e0c981be84af15a412f842907da081a055c431015606fa0e9c17103a5094e0da871a8497107c3a2422f819e078a00dc31700360c4c197401b862e0c1400d414f845e053c12541f984ea1a2a0e7c1f905c9053e15e8750808f04bc095804681a712fc0e7409f83c61c9c04f40cf819e034a090c14f02410946265847a81db03b41e880828497210c15b88ce8223132c0884243883e15aa0b3c22702cd08f614f826684770c1c47f409d813a002211bc41508220734004829480cf05dc0334233920a23da118c205085a0b12093c12702de0802117c8ef109a0acc4694221885a0bca069c0d3008d087e10f82bb057a1d7a10fc7fb057e1d720a9c15300ad0856042808b003d08363928345068e1a92033c00100cd082e09580bc8413110428b83d083ef12b425c844083eb00541d941438286067a0f6c02b0e121c1c1bd868480570b2401541eb91821d0442841e987b6092a0f3c4af12d5076e23d89c90901042e08580f181e207d44364127824e08120eac09108bd074e1ff84a105fe127c23e41cf896e102409341af8832104c09341ab812a14620d3c4db1235069600c82648347024422f83af08e9067e0ad81328097019c025418f819a23c20c6c411099a105424d8167824e015a0b2c28b05220d3c39941638dd21b7c1ba86ea82a711ac2378294829f053c4458271111d053e13b826b112d052e3bb835a828b002c258406980d2146209bc0c904c5049e238846d05290486452888d04da225207fc3ff052901ae035812d025203fa08ec49b093e) (q (ReplayFast.packedGroup 6 0x540078041006a014424e84a106aa03dc23986c500ad01460e3821c80831274250849901060bb4020816505a2157a012c03900c2005c22781d7004a01b428c80690069009601c8219041e018439f849d12b2073400b844f0422128424c817301de01ac041805105da037c0db806712a20264168802b0ade0092035c44f0072085c03084a1006a09fc16a854d0dcd015604c8938808f11741ad4039802e00e4013c4a10046087422781e3002a002c008854d05aa009c023856f0d59011e0e0849d0932113c0b9845d0106072c11f822b013d00e610b84a1001600442a682d5002e127424c844f02e61b9c22e81370105005e250801713b2085c24e8959089e078400789290a0212640b986d308ba024c23b823f010e08e402a4031817a004200bc01113b2083c24c80310126005a018c44f002207844ec820f007200c408b4039889e00444ec8217041e05cc0e882e90063117400bc56f0d29002e008844f02e60f7400581e303be1454003801508be157c02082d080170f74227817300160b841ee83f308bd002e22780170196001c10783dd0022127424c802302e600c422f811b0abe002c2b78551024621aa018c44f042e0f740b981f4802f113c0f083dd093a05cc00b82e100e9005e227821707ba05cc0fa844f03c20f7424e849902e6020c07b81668023127424c8023089e011c10b825703c200440bd81d1014e00c41ee8017007100c601182570a12025c0b9806b00620b2a035c023008e095c10b844f03c200440bd81888023113c011804704ae142404b82170422127424c81730022079c02b82e1084e0f74165806f00620824077806b051601b4148406b818e0bc436e4047889e008c12b81e28083127424c808305da03b2011c44f02e6004c10d849d043214540f181df002a003c07a804100d6011c011805703fa079c130807080d70864020844f03c6005428a849d002605cc035807181ee0aaa035c21b04321b0c2278269027a14540f180150082012c47681df00ae07f40df81d1093a145a025c44f02e614b41e883dd047d008e0dc802304ed0106227821903be078c07a800f002a127410d8041008e012c02b8207036e09dc28b80ac8097086422781e3002a077c07a8041008e012c0d6817301a60f74165404b83660652020c44f0026262410c821b0026113c0f180070abe00a647886e68047109c0564019813602c2009c4a1002612fc01187008027015c23384cb0932020c02580230432086c22e896f023e079c03b812d0252263c0628041003223b4009856f019a0cf4156884b11ee226c01488ba8033119c11a80c105fe051c20481b300e1004e094812d08ce004c16f801900d5004e051801280ef12642658083043201da025c4cb0932117422d804b0102086404189d90262039a025c12b025e126426580850106004402587050629021610d845b08ba02140048134810b04bc09880230432086c22d896f0116021404680b7019e02ec068845d049e07e4148860d01f600bc07240238932086422d845d099611dc049814501020c54011815b0116021405b80bb025603440c48231009502060d4806305d1008e10c8499012604e40a2821b062a056c09f8149046a0bb40408023062203e4168408192ae100447880810d35052610d81490e8e27242a682d50c21052624c8093028a0c5402ec19f00ba050a09fc005061504e60da80e0826f0ba409ac2e103a1015e24e849900ad048e10680510679036e08182308153104c24f8129025a126c05481af0095024626581ce810303a4098856e80eb073400480db0881004600884d3039a002422d845d05c21102008c1cd00120006008845b0822125c0004011821e00442318465046d01ce0fb8922802726cc0e8400b802601cc4b4896f099e01d420b83a90272002c122876f0a2e1c8c04880ef0a4e04da005c0750026133c4b98005082e096416883a9027201cc4b48009026a07dc1048425084603bc005872280eb01d40408245137e04e4048c01312de1364091894304390206009849900e625a400484d9099e02041fb811b031206dc0e8408180e6093203ac01300ea27241fb407587ee06240098081033a06ec1f5800500ea064c4b94081899e004c24c8067094201cc4b4896f012225240408137848a24641684123802601cc4b9876f08bd004e03984cf074e271c26784d912de087424884a3058625a420b81d105ca0ea409e8139082601cc00480130ef6048c14a8453020e0622091c42f02fd01ce20c84cf07ba128c248896f09b20872000c00100e5047600086f68237000410940b9800202e208cc001037904260008154820f000408e40f38002068a06dc001031902a600080a880ab000402a401f8002007a021c0010085036600081aa81a3000411740478002011a067c0010415032600081a480d7000403540c7800204da025c001009502f600080bc80ff000403f401980020062061c0010191004600080108127000404940c18002031a038c00100e102460008090814b000416d40578002015a04fc001013e005406740958d3e1a8414686a2810f00040ef87310922003c02b82e90211020612482d080ef042c4ec80e680b707b4379402980520f5402d4037807600dc16a4035930e0a2a000c08100ee00040bb84bd096a062401a89d10eca128a040c14d0e6a01dc1428081096a) (ReplayFast.packedGroup 6 0x10006042a000c00101d1000e00580e6800300140098003039a0024128800103cd000e10d8005002602fc4b786cf000e000c02f84cb03e2086436086cb0d9200f436640078436000c002801304a2118c25884cb03e202fc00385070d72086404884590a6e036412981ad0d8e03c40f78289057a0a0a001c00500260944231810f099607c400380030a0e1ae408a8091003e047405a4003800a132c00980bf0386003c030874708fe0ce4258810f000e086c4b7801100060032008c07b0da20044363840d0d210046008856b0d9d004620f841d0d6d003e4b780050026132c0a58005002611fa003c0070832104c00280130222001c20b840b000a004c10d896f02de05cc031816907ce1b3c368847f0672092a003c00500260242002c21b001e001c002808f0112023400482c50022005425784bf1296002c100844102f5005610d808f011202340088221046205ec01180728023002420b81af02f60882002c00f000e0044156896f000a11cc238846d002a06bc209841901fe05cc0048127015e144c1ac8064802b001c002894b097e12bc02182d4800b003c0038017000a04ec09f400582260054002821b064210b410c82050aae002c0f18457091a07440ad80a100fe067a00bc21b001e0c84216800700221a7400c80170386006c0c3804f003a08140a18103015200da00ec21b001e005c00d81870306056c216896f0282144c07e83df058a1b741ad80c9007614d200dc20704420f7c0198188802f003c003801104361a7400c821912de07440bd82750aae005c110820307be0bf401d800b0dda0d5400e4019899a046420b896f0e221d3420b8205001601ca008c21912de003c19c81a70481001e10d896f000e086437886e70cca1a7400881c50d76193403e805f12ee13bc49a809b003212a449886d68023086c4b780070432003c0e8817b04ea005c3a18010802f141c35c83e511da080c10084bf04f500464b7821b000e003c0e8827506aa01ec479400784361b9c00389950942086c0e186ed12de1bc41bf869d001e08640058197123a005c00d824106aa05bc00881ea800f086c0e186bb0dda25bc37886e706fe1a740078219039a086c4b78007129611cc205804504820d54460818b04861b52003c2190386056c4b7842d0642004409f8195004204a406d80070076009407e824106aa07aa012c1cd040a081c05283e503c6058c1e08106804310b402e401b801e086c00b891d03861aec34e896f0de2056c1018201134612bc0a0802106aa006a010c21b12de08540b4809d02ba063a00dc96f026626bc3a18232802f06040754011819e03d410a400f84361b4a006c083030a0622005c00d002e002c00d8263001e085c013400f8942005c006800b001e00b400d82630046139400881d102f609d405581e48023128400b800d0016003c00d8263004613940108011021a061c2b482410e221a72010c017001a002c14840118016003400b84a104c6004200dc173093a128400780f70016003400b844f0422126428089d90432085c018844f13b2083c108844f03c2005405989290a02006c079833104b6241c0b183a7059600ac0b5869a8037012c1698028801f1174005800d002e113c0b98263004a276410b8137089e127400b800d0016098c01281e109422764148800f042e02cc0088057050e137428b82d500b20742005c00d002e113c10884a102e60f74005845f00c2006c28081e1125202cc1998007002a003c2af80bd05a2012c02b82ff08ca08f4147401b889e008422f400d801a006c012c017004311a4380401b801a117400984990942005c2278211093a144428089d903c224a40598333041e001c0078109122a006c010801104761c4401f855104de0252010c021007e15442ba8094804302f4388401b801a117424c84a1089e0784003891513b212740078017125214041998109041e1444108801b0eaa00840b0802f017a0372010c4990942003400b8929089e140419989d908ba078400389150a22006c3aa849d001e04241078013002208ec06e81010cce19fc03c81050341003600689d9042e1b4a006c017089e0844250800d004a015c0ff81fd13560f7417c80ef006a062401180110706008437c82f9076200e4020803f0d3e038c04a40418e22083c27289550456034201cc12103e615d201ac0b903110096250802500160044011800d002e113c10889ab075e0ec417c80ef006a078c00a804b05a623c410e819b024a0eac02d8710806b083c10b803503a2013437c80e90e2215442ba8698806b109c37c80490e221a62012c025093a0724006801702c2035425081c301761a74388820f01c10096012800d002e0724227845f07ba14d436e4025801a127425f844f0422126406180c9098a1ce2006c017093a128424c844f02e611cc48d84ff00ae035c1f280c301ee0bec49c82dd001a07340e18432801b11cc02b801709fe246c1f2844f01ae0bec49c82dd09321274063800d0802128422f83dd00220b5200bc49d00722564012835b089e00e424e8959004a011c0b9801709320d4c239805705d208fc07e81cd01be014c0bc806701ae015417d40258072005c227821100c2009405e81fb0311009601c8061093a25640e68017089e08440b980250d86078c28a819f000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13848 : (runProg 6 (evenMask 217) (s13848,get4 s13848 0) p13848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h12 h26 h28 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h110 h116 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u28 (R u26 (R u12 Z1397 12) 26) 28)
  have u32 := (R u28 (R u26 (R u12 Z1406 12) 26) 28)
  have u60 := (R u28 (R u26 (R u12 Z1410 12) 26) 28)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s13848 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6710,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1388 u92 92),(R u113 Z2738 113),Z4482⟩,⟨⟨Z270,(R Z7201 u82 82),Z270,Z270⟩,Z1848,(R (R Z3122 u92 92) u116 116),(R Z5158 u106 106)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z7839 u110 110),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,Z2138,Z3464,(R Z5789 u106 106)⟩,⟨(R u84 Z951 84),Z2361,(R Z3998 u27 27),(R (R (R Z6208 u40 40) u82 82) u104 104)⟩⟩,⟨⟨⟨Z35,(R (R (R Z6865 u40 40) u104 104) u110 110),Z35,Z35⟩,(R u63 (R u15 Z1573 15) 63),(R u63 Z2826 63),(R Z4536 u32 32)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1906,(R u126 (R u94 Z3221 94) 126),(R Z5376 u86 86)⟩,⟨Z680,Z2191,Z3589,Z5958⟩,⟨Z1083,Z2477,Z4142,Z6414⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6970,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1736,(R (R Z2906 u104 104) u116 116),(R Z4652 u106 106)⟩,⟨⟨(R Z401 u104 104),(R Z7479 u110 110),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1944,(R u127 Z3258 127),(R (R Z5587 u27 27) u32 32)⟩,⟨(R u79 Z747 79),(R u12 Z2249 12),Z3686,Z6026⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u113 Z2534 113),(R Z4276 u86 86),(R Z6556 u110 110)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z7131,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1813,Z3018,(R Z4790 u86 86)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z7760 u116 116),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,(R Z2024 u104 104),Z3327,(R Z5719 u32 32)⟩,⟨(R u79 Z793 79),Z2303,Z3810,Z6096⟩,⟨(R Z1285 u90 90),(R u49 Z2597 49),(R Z4364 u60 60),(R (R Z6632 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6743,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1393,Z2750,(R Z4506 u60 60)⟩,⟨⟨Z282,(R Z7225 u82 82),Z282,Z282⟩,(R Z1866 u104 104),(R u63 Z3140 63),(R Z5173 u106 106)⟩,⟨(R u15 Z621 15),Z2142,Z3495,Z5807⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z2401,(R Z4006 u32 32),(R Z6230 u82 82)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6886,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z2846 127),(R Z4544 u32 32)⟩,⟨⟨(R u79 Z344 79),(R (R Z7289 u82 82) u110 110),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1922,(R u63 Z3234 63),(R Z5384 u86 86)⟩,⟨(R u94 Z703 94),Z2217,Z3632,Z5970⟩,⟨Z1129,(R (R Z2504 u104 104) u110 110),Z4158,Z6426⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7009 u40 40) u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1760 u106 106),(R u113 Z2940 113),(R (R Z4668 u60 60) u106 106)⟩,⟨⟨(R u65 Z437 65),(R (R Z7617 u40 40) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1969,(R u63 Z3272 63),(R (R (R Z5601 u27 27) u32 32) u106 106)⟩,⟨(R u79 Z752 79),(R u12 Z2260 12),Z3735,Z6040⟩,⟨(R u88 (R u84 Z1225 84) 88),(R u113 Z2538 113),(R Z4290 u86 86),Z6568⟩⟩,⟨⟨⟨(R u1 Z211 1),Z7140,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1818,(R u127 Z3051 127),(R Z4884 u106 106)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z7778 u40 40) u104 104) u110 110),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,Z2029,Z3359,(R (R Z5733 u32 32) u106 106)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z2342 u110 110),Z3829,Z6138⟩,⟨(R u28 (R u26 Z1291 26) 28),(R u113 Z2632 113),(R (R Z4428 u27 27) u32 32),(R (R (R Z6642 u40 40) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6791,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 Z1479 94),(R u126 Z2781 126),(R Z4518 u32 32)⟩,⟨⟨(R Z294 u86 86),(R Z7255 u82 82),(R Z294 u86 86),(R Z294 u86 86)⟩,(R (R Z1870 u104 104) u116 116),(R u127 (R u126 Z3154 126) 127),(R (R (R Z5341 u27 27) u32 32) u86 86)⟩,⟨(R u79 Z645 79),Z2148,Z3506,(R (R Z5841 u60 60) u106 106)⟩,⟨Z1063,(R u63 (R u15 Z2421 15) 63),(R Z4022 u106 106),Z6292⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6908 u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z2852 127),Z4568⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z7444,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z1930,(R u127 Z3250 127),(R (R Z5398 u86 86) u106 106)⟩,⟨(R u94 Z714 94),Z2237,Z3642,Z5996⟩,⟨(R u88 Z1156 88),(R u113 Z2526 113),Z4174,(R Z6438 u116 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7027 u110 110),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1765,(R u113 Z2952 113),Z4694⟩,⟨⟨(R u65 Z447 65),(R (R Z7749 u40 40) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1974 u104 104) u110 110),(R u127 (R u126 Z3294 126) 127),(R (R Z5605 u27 27) u32 32)⟩,⟨(R u15 Z760 15),Z2285,Z3759,Z6052⟩,⟨(R u88 (R Z1232 u86 86) 88),(R u49 Z2544 49),(R (R Z4306 u60 60) u86 86),Z6598⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7163 u110 110),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1826,(R u127 Z3062 127),(R Z5079 u86 86)⟩,⟨⟨Z512,(R (R Z7801 u40 40) u104 104),Z512,Z512⟩,Z2096,Z3393,(R (R Z5748 u32 32) u60 60)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2347,Z3866,(R Z6172 u82 82)⟩,⟨(R u26 Z1298 26),(R u113 Z2636 113),(R Z4454 u27 27),(R (R Z6650 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6849 u40 40) u104 104),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u126 (R u94 Z1536 94) 126),(R u126 Z2796 126),(R (R Z4526 u32 32) u106 106)⟩,⟨⟨(R Z299 u86 86),(R Z7263 u82 82),(R Z299 u86 86),(R Z299 u86 86)⟩,Z1886,(R u126 (R u94 Z3210 94) 126),(R (R Z5363 u32 32) u86 86)⟩,⟨(R u79 Z657 79),Z2153,Z3536,(R Z5847 u106 106)⟩,⟨(R Z1072 u86 86),(R u127 (R u79 Z2447 79) 127),(R Z4042 u60 60),(R (R Z6324 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6936,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2883 u24 24) u40 40),(R Z4616 u60 60)⟩,⟨⟨(R u88 Z385 88),Z7459,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1934,(R u127 Z3254 127),(R (R Z5436 u27 27) u106 106)⟩,⟨(R u79 Z742 79),Z2242,Z3663,Z6006⟩,⟨(R u88 Z1165 88),(R u113 Z2530 113),(R (R Z4264 u27 27) u86 86),(R (R Z6542 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z7052 u82 82),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1789,(R u113 Z2958 113),(R Z4716 u60 60)⟩,⟨⟨Z455,Z7754,Z455,Z455⟩,(R Z2001 u40 40),(R u127 Z3300 127),(R Z5688 u106 106)⟩,⟨(R u15 Z767 15),(R Z2293 u76 76),Z3765,(R (R Z6074 u40 40) u104 104)⟩,⟨Z1274,(R u113 Z2572 113),Z4324,(R Z6616 u110 110)⟩⟩,⟨⟨⟨Z261,(R Z7193 u82 82),Z261,Z261⟩,Z1833,Z3109,(R (R Z5120 u27 27) u106 106)⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z7827 u40 40) u104 104) u110 110) u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2133 u106 106),Z3451,(R (R Z5772 u60 60) u106 106)⟩,⟨(R (R Z941 u20 20) u27 27),Z2353,Z3978,(R Z6200 u82 82)⟩,⟨(R u26 Z1308 26),(R u49 Z2707 49),(R Z4470 u32 32),Z6672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6714 u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1389 u92 92),(R u113 Z2739 113),Z4490⟩,⟨⟨Z272,(R Z7217 u82 82),Z272,Z272⟩,Z1853,(R (R Z3123 u92 92) u116 116),Z5160⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z7845 u110 110),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z2139,Z3465,(R Z5796 u106 106)⟩,⟨(R u84 Z952 84),Z2363,(R Z4000 u27 27),(R Z6212 u82 82)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u127 (R u79 Z1589 79) 127),(R u127 Z2834 127),(R Z4538 u32 32)⟩,⟨⟨(R u79 Z335 79),(R (R Z7283 u82 82) u110 110),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1918,(R u126 (R Z3224 u110 110) 126),(R Z5377 u86 86)⟩,⟨Z693,Z2197,Z3591,(R Z5962 u82 82)⟩,⟨Z1086,(R Z2478 u40 40),(R Z4146 u32 32),Z6416⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6994 u40 40) u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1737,(R u49 Z2920 49),(R Z4654 u106 106)⟩,⟨⟨(R u1 Z414 1),Z7481,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1956,(R u127 Z3259 127),(R Z5589 u27 27)⟩,⟨(R u79 Z748 79),(R u12 Z2251 12),Z3688,Z6030⟩,⟨(R u88 (R u84 Z1214 84) 88),(R u113 Z2535 113),(R Z4278 u86 86),(R Z6558 u116 116)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z7132,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1814,(R u127 Z3045 127),(R Z4855 u32 32)⟩,⟨⟨(R u26 Z478 26),Z7762,(R u26 Z478 26),(R u26 Z478 26)⟩,(R Z2025 u104 104),Z3328,(R Z5720 u32 32)⟩,⟨(R u79 Z794 79),Z2304,Z3811,Z6110⟩,⟨(R Z1286 u90 90),(R u49 Z2598 49),(R Z4422 u27 27),(R (R Z6634 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6749 u82 82),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1470 u30 30),Z2753,(R Z4508 u60 60)⟩,⟨⟨Z284,(R Z7248 u82 82),Z284,Z284⟩,(R (R Z1867 u104 104) u116 116),(R u127 (R u126 Z3151 126) 127),(R Z5174 u106 106)⟩,⟨(R u15 Z622 15),Z2143,Z3496,(R Z5812 u60 60)⟩,⟨Z1025,(R u63 (R u15 Z2411 15) 63),(R Z4008 u32 32),Z6244⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6899,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R u88 Z1646 88) 94),(R u127 Z2847 127),(R (R Z4546 u32 32) u60 60)⟩,⟨⟨(R u79 Z346 79),(R Z7292 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1923,(R u63 Z3247 63),(R Z5385 u86 86)⟩,⟨(R u94 Z705 94),Z2218,Z3633,Z5978⟩,⟨(R Z1150 u24 24),(R Z2505 u104 104),(R Z4162 u106 106),Z6428⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7017 u40 40) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1761,(R u113 Z2943 113),Z4680⟩,⟨⟨(R u65 Z440 65),(R (R Z7734 u40 40) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1971 u104 104) u110 110),(R u127 (R u126 Z3291 126) 127),(R (R Z5602 u27 27) u32 32)⟩,⟨(R u79 Z753 79),Z2273,Z3742,Z6042⟩,⟨(R u88 (R u84 Z1226 84) 88),(R u113 Z2540 113),(R Z4294 u86 86),(R (R Z6574 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7153 u40 40) u104 104),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1820,(R u127 Z3056 127),(R Z4885 u106 106)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z7779 u40 40) u104 104) u116 116),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,Z2083,Z3378,(R (R Z5734 u32 32) u106 106)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z2343 u110 110),Z3830,(R (R Z6142 u40 40) u104 104)⟩,⟨(R u28 (R u26 Z1292 26) 28),(R u113 Z2633 113),(R Z4432 u27 27),(R (R (R Z6644 u40 40) u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6839,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u94 Z1482 94),(R u126 Z2787 126),(R Z4520 u32 32)⟩,⟨⟨Z295,(R Z7256 u82 82),Z295,Z295⟩,Z1871,(R u127 Z3163 127),(R (R (R Z5345 u27 27) u86 86) u106 106)⟩,⟨(R u79 Z646 79),Z2149,Z3517,(R Z5843 u106 106)⟩,⟨Z1065,(R u127 (R u79 Z2437 79) 127),Z4030,Z6298⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u49 (R u1 Z1679 1) 49),Z2855,Z4572⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z7450 u116 116),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z1931,(R u127 Z3251 127),(R (R Z5399 u86 86) u106 106)⟩,⟨(R Z719 u110 110),Z2238,Z3644,Z5998⟩,⟨(R u88 Z1158 88),(R u113 Z2527 113),Z4178,Z6442⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7029,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1770,(R u113 Z2953 113),(R Z4702 u60 60)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1975 u110 110),(R u127 Z3295 127),(R (R (R Z5606 u27 27) u32 32) u60 60)⟩,⟨(R u15 Z762 15),(R (R Z2290 u76 76) u106 106),Z3761,Z6064⟩,⟨Z1235,(R u49 Z2545 49),(R (R Z4308 u60 60) u86 86),Z6600⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7164 u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1827,(R u127 Z3063 127),(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R (R Z7823 u40 40) u104 104) u110 110),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z2099,Z3395,(R Z5759 u60 60)⟩,⟨(R u113 (R u65 Z857 65) 113),Z2349,Z3875,(R Z6182 u82 82)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z2670 u20 20),(R Z4456 u27 27),(R (R Z6652 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6851,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 (R u94 Z1542 94) 126),(R Z2802 u86 86),(R (R Z4528 u32 32) u106 106)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1896,(R u126 (R u94 Z3212 94) 126),(R (R Z5364 u32 32) u86 86)⟩,⟨(R u79 Z659 79),Z2154,Z3538,(R (R Z5848 u60 60) u106 106)⟩,⟨(R Z1074 u86 86),Z2454,(R Z4044 u60 60),Z6344⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6937,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2884 u24 24) u40 40),Z4634⟩,⟨⟨(R u88 Z391 88),(R (R Z7469 u40 40) u104 104),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1941,(R u127 Z3255 127),(R (R Z5462 u32 32) u60 60)⟩,⟨(R u79 Z743 79),Z2243,Z3680,Z6010⟩,⟨Z1168,(R u113 Z2531 113),(R (R Z4270 u32 32) u86 86),(R (R Z6544 u40 40) u104 104)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7069,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1796,(R u126 Z2992 126),(R Z4722 u60 60)⟩,⟨⟨Z459,(R Z7755 u110 110),Z459,Z459⟩,(R Z2002 u40 40),Z3317,(R Z5689 u106 106)⟩,⟨(R u79 Z786 79),(R (R Z2294 u76 76) u106 106),Z3774,(R (R Z6076 u40 40) u104 104)⟩,⟨Z1280,(R u113 Z2573 113),(R Z4328 u32 32),Z6622⟩⟩,⟨⟨⟨Z262,(R (R (R Z7195 u40 40) u82 82) u104 104),Z262,Z262⟩,Z1834,(R (R Z3119 u92 92) u116 116),(R Z5131 u106 106)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z7828 u40 40) u104 104) u110 110),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z2134 u106 106),Z3452,Z5775⟩,⟨(R u84 Z948 84),Z2355,(R Z3986 u86 86),(R Z6202 u82 82)⟩,⟨Z1381,(R u49 Z2719 49),(R Z4472 u32 32),(R Z6694 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6716,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1390 u92 92),(R u113 Z2743 113),Z4498⟩,⟨⟨Z275,(R (R (R Z7220 u40 40) u82 82) u104 104),Z275,Z275⟩,Z1859,Z3124,Z5161⟩,⟨(R u12 Z580 12),Z2140,Z3488,(R Z5797 u106 106)⟩,⟨Z969,Z2366,Z4002,(R (R Z6220 u82 82) u110 110)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6875 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z2837 127),(R Z4540 u32 32)⟩,⟨⟨(R u79 Z340 79),(R (R Z7284 u82 82) u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1919,(R u63 Z3232 63),(R Z5378 u86 86)⟩,⟨(R Z694 u30 30),Z2198,Z3613,(R Z5964 u82 82)⟩,⟨Z1095,(R Z2479 u40 40),(R Z4148 u32 32),Z6418⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6999,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1751,(R u49 Z2927 49),(R Z4658 u106 106)⟩,⟨⟨(R u1 Z415 1),Z7596,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1957,(R u127 Z3261 127),(R (R Z5591 u27 27) u106 106)⟩,⟨(R u79 Z749 79),(R u12 Z2255 12),Z3718,(R Z6034 u82 82)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R u113 Z2536 113),(R Z4282 u86 86),Z6564⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7133 u110 110),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1815,(R u127 Z3049 127),(R (R Z4857 u32 32) u60 60)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7765 u110 110),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R Z2027 u104 104),Z3351,(R Z5721 u32 32)⟩,⟨Z811,Z2318,Z3817,Z6118⟩,⟨Z1287,(R u49 Z2609 49),(R Z4424 u27 27),(R (R Z6636 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6762 u82 82),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1471 u30 30),Z2769,(R Z4514 u32 32)⟩,⟨⟨Z288,(R Z7252 u82 82),Z288,Z288⟩,(R Z1868 u116 116),(R u127 (R u126 Z3152 126) 127),(R Z5175 u106 106)⟩,⟨(R u15 Z630 15),Z2144,Z3498,(R Z5818 u106 106)⟩,⟨Z1038,(R u63 (R u15 Z2417 15) 63),Z4012,(R (R Z6266 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6904 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z2849 127),(R (R Z4548 u32 32) u60 60)⟩,⟨⟨Z349,(R (R Z7416 u40 40) u104 104),Z349,Z349⟩,Z1924,(R u127 Z3248 127),(R (R Z5388 u60 60) u86 86)⟩,⟨(R u94 Z709 94),Z2231,Z3639,Z5990⟩,⟨(R Z1153 u24 24),(R u49 Z2524 49),Z4168,(R Z6434 u110 110)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1762 u106 106),(R u113 Z2946 113),(R Z4686 u60 60)⟩,⟨⟨(R u65 Z441 65),Z7736,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1972 u104 104) u110 110),(R u127 (R u126 Z3292 126) 127),(R (R Z5603 u27 27) u32 32)⟩,⟨(R u79 Z754 79),Z2274,Z3756,Z6044⟩,⟨(R u88 (R u84 Z1227 84) 88),Z2541,(R Z4298 u86 86),(R (R Z6576 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7157 u40 40) u104 104),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1821,(R u127 Z3057 127),(R Z5073 u86 86)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z7788 u116 116),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z2084,Z3380,(R (R (R Z5736 u32 32) u60 60) u106 106)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z2344 u110 110),Z3831,(R (R Z6144 u40 40) u104 104)⟩,⟨(R u26 Z1296 26),(R u113 Z2634 113),(R (R Z4444 u27 27) u106 106),(R (R Z6646 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6841 u40 40) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1499,(R u126 Z2790 126),(R Z4522 u32 32)⟩,⟨⟨(R Z296 u86 86),(R Z7260 u82 82),(R Z296 u86 86),(R Z296 u86 86)⟩,Z1873,(R u127 Z3166 127),(R (R (R Z5350 u27 27) u60 60) u86 86)⟩,⟨(R u79 Z648 79),Z2150,Z3524,(R Z5844 u106 106)⟩,⟨(R Z1070 u86 86),(R u127 (R u79 Z2443 79) 127),Z4034,Z6314⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6912 u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u113 (R u65 Z1695 65) 113),Z2859,(R Z4584 u60 60)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z7451,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z1932,(R u127 Z3252 127),(R Z5404 u86 86)⟩,⟨(R u15 Z732 15),Z2240,Z3649,(R (R Z6002 u40 40) u104 104)⟩,⟨(R u88 Z1159 88),(R u113 Z2528 113),(R Z4184 u60 60),Z6446⟩⟩,⟨⟨⟨Z139,(R Z7043 u82 82),Z139,Z139⟩,Z1783,(R u113 Z2955 113),(R Z4704 u60 60)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1976 u104 104) u110 110),(R u127 Z3296 127),(R Z5660 u32 32)⟩,⟨(R u15 (R u12 Z763 12) 15),(R (R Z2291 u76 76) u106 106),Z3762,Z6068⟩,⟨(R u26 Z1242 26),(R u49 Z2548 49),(R Z4318 u27 27),(R (R Z6604 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7189 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1828,Z3068,(R Z5084 u86 86)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2130 u106 106),Z3397,(R Z5768 u106 106)⟩,⟨(R Z887 u20 20),Z2350,Z3880,(R Z6194 u82 82)⟩,⟨(R u28 (R u26 Z1303 26) 28),(R (R Z2671 u20 20) u60 60),(R Z4458 u27 27),(R Z6660 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6863 u40 40) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u63 Z2814 63),(R Z4532 u32 32)⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1899,(R u126 (R u94 Z3216 94) 126),(R (R (R Z5371 u32 32) u60 60) u86 86)⟩,⟨(R u79 Z660 79),Z2155,Z3542,(R Z5858 u60 60)⟩,⟨Z1075,(R Z2475 u40 40),(R Z4126 u86 86),Z6346⟩⟩,⟨⟨⟨Z88,(R (R Z6939 u40 40) u104 104),Z88,Z88⟩,Z1723,(R u88 Z2889 88),Z4638⟩,⟨⟨(R u88 Z393 88),(R (R (R Z7470 u40 40) u104 104) u110 110),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1942,(R u127 Z3256 127),(R Z5489 u106 106)⟩,⟨(R u79 Z744 79),(R u12 Z2246 12),Z3682,(R Z6014 u110 110)⟩,⟨Z1171,(R u113 Z2532 113),(R (R Z4272 u32 32) u86 86),Z6548⟩⟩,⟨⟨⟨(R u84 Z173 84),Z7097,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1798,(R u126 Z3002 126),(R Z4724 u60 60)⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z7758,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,Z2015,Z3318,(R (R Z5715 u32 32) u60 60)⟩,⟨(R u79 Z788 79),Z2295,Z3793,(R Z6086 u110 110)⟩,⟨(R Z1282 u90 90),(R u113 Z2575 113),Z4332,Z6624⟩⟩,⟨⟨⟨Z263,(R Z7196 u82 82),Z263,Z263⟩,Z1838,(R Z3120 u92 92),(R (R Z5141 u32 32) u106 106)⟩,⟨⟨(R u79 Z557 79),(R Z7833 u110 110),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2135,Z3455,(R Z5777 u60 60)⟩,⟨(R u84 Z949 84),Z2357,(R Z3988 u86 86),(R Z6204 u82 82)⟩,⟨Z1382,(R u113 Z2732 113),Z4474,(R Z6696 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6729,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1392 u92 92),(R u113 Z2745 113),Z4502⟩,⟨⟨Z277,(R (R Z7223 u82 82) u110 110),Z277,Z277⟩,(R (R Z1865 u104 104) u116 116),(R u63 Z3136 63),(R Z5165 u106 106)⟩,⟨(R u28 (R u12 Z582 12) 28),Z2141,Z3489,(R Z5798 u106 106)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z2373 u62 62),Z4004,(R (R Z6222 u82 82) u116 116)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6884 u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z2840 127),(R Z4542 u32 32)⟩,⟨⟨(R u79 Z341 79),(R Z7285 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1920,(R u63 Z3233 63),(R (R Z5383 u86 86) u106 106)⟩,⟨(R Z695 u30 30),Z2212,Z3620,Z5968⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z2501 u104 104) u110 110),Z4152,(R (R Z6422 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1759 u106 106),(R u49 Z2932 49),(R Z4660 u106 106)⟩,⟨⟨(R u65 Z434 65),(R (R Z7613 u40 40) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1960,(R u127 Z3263 127),(R (R Z5599 u27 27) u32 32)⟩,⟨(R u79 Z751 79),(R u12 Z2257 12),Z3733,(R Z6036 u82 82)⟩,⟨(R u88 Z1216 88),(R u113 Z2537 113),(R (R Z4286 u86 86) u106 106),Z6566⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7136,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1817,(R u127 Z3050 127),(R Z4861 u106 106)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z7777 u40 40) u104 104),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R Z2028 u104 104),Z3357,(R (R Z5723 u32 32) u60 60)⟩,⟨(R u49 (R u1 Z821 1) 49),Z2319,Z3826,Z6130⟩,⟨(R u28 (R u26 Z1290 26) 28),(R u49 Z2610 49),(R (R Z4426 u27 27) u32 32),(R (R (R Z6640 u40 40) u104 104) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6783,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1478 94),(R Z2778 u62 62),(R Z4516 u32 32)⟩,⟨⟨Z291,(R (R Z7254 u82 82) u116 116),Z291,Z291⟩,(R (R Z1869 u104 104) u116 116),(R u127 (R u126 Z3153 126) 127),Z5183⟩,⟨(R u15 Z634 15),Z2147,Z3505,(R Z5838 u106 106)⟩,⟨Z1048,(R u63 (R u15 Z2420 15) 63),Z4018,(R (R Z6268 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6907 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z2850 127),(R Z4564 u106 106)⟩,⟨⟨Z353,Z7422,Z353,Z353⟩,Z1929,(R u127 Z3249 127),(R (R Z5397 u86 86) u106 106)⟩,⟨(R u94 Z711 94),Z2236,Z3641,Z5994⟩,⟨(R Z1154 u24 24),(R u113 Z2525 113),Z4170,(R Z6436 u110 110)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7020 u40 40) u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1763 u106 106),(R u113 Z2947 113),(R Z4688 u60 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z7741 u40 40) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1973 u104 104),(R u127 (R u126 Z3293 126) 127),(R (R Z5604 u27 27) u32 32)⟩,⟨(R u79 Z757 79),Z2276,Z3758,Z6050⟩,⟨(R u88 Z1228 88),(R u49 Z2542 49),(R Z4302 u86 86),(R Z6588 u110 110)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7159 u110 110),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1822,(R u127 Z3061 127),(R (R Z5077 u32 32) u86 86)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z7799 u40 40) u104 104) u110 110),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,Z2095,Z3392,(R Z5743 u32 32)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2345 u110 110),Z3832,Z6162⟩,⟨(R u26 Z1297 26),(R u113 Z2635 113),(R Z4446 u27 27),(R (R Z6648 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6843,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u126 (R u94 Z1530 94) 126),(R u126 Z2793 126),(R Z4524 u32 32)⟩,⟨⟨(R Z297 u86 86),(R (R Z7262 u82 82) u116 116),(R Z297 u86 86),(R Z297 u86 86)⟩,Z1885,(R u126 Z3208 126),(R Z5354 u86 86)⟩,⟨(R u79 Z656 79),Z2151,Z3528,(R (R Z5845 u60 60) u106 106)⟩,⟨(R Z1071 u86 86),(R u127 (R u79 Z2446 79) 127),Z4038,(R (R Z6322 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6916 u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u113 (R u65 Z1701 65) 113),Z2860,(R Z4593 u106 106)⟩,⟨⟨(R u88 Z382 88),(R Z7458 u116 116),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1933,(R u127 Z3253 127),(R Z5435 u27 27)⟩,⟨(R u15 Z741 15),Z2241,Z3661,(R (R Z6004 u40 40) u104 104)⟩,⟨(R u88 Z1162 88),(R u113 Z2529 113),(R (R Z4262 u27 27) u86 86),Z6540⟩⟩,⟨⟨⟨Z141,(R (R (R Z7046 u40 40) u82 82) u104 104),Z141,Z141⟩,Z1788,(R u113 Z2956 113),(R Z4714 u60 60)⟩,⟨⟨(R u65 Z452 65),(R (R Z7752 u40 40) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1990,(R u127 Z3298 127),(R (R Z5661 u32 32) u60 60)⟩,⟨(R u15 (R u12 Z765 12) 15),(R (R Z2292 u76 76) u106 106),Z3763,Z6070⟩,⟨Z1273,(R u49 Z2551 49),(R Z4320 u27 27),Z6608⟩⟩,⟨⟨⟨Z247,(R Z7192 u82 82),Z247,Z247⟩,Z1832,Z3100,(R Z5085 u86 86)⟩,⟨⟨(R u79 Z551 79),(R (R Z7825 u40 40) u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2131 u106 106),Z3399,(R Z5770 u106 106)⟩,⟨Z917,Z2352,Z3881,(R Z6196 u82 82)⟩,⟨(R u28 (R u26 Z1304 26) 28),(R u49 Z2706 49),(R Z4460 u27 27),Z6670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6864 u40 40) u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u63 (R u15 Z1569 15) 63),(R u63 Z2815 63),(R Z4534 u32 32)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1900,(R u126 (R u94 Z3218 94) 126),(R (R Z5375 u86 86) u106 106)⟩,⟨Z671,Z2189,Z3543,Z5956⟩,⟨Z1082,(R Z2476 u40 40),(R Z4140 u27 27),Z6410⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6941,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1735,(R u88 Z2900 88),(R Z4644 u60 60)⟩,⟨⟨(R u88 Z396 88),(R (R Z7472 u40 40) u104 104),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1943,(R u127 Z3257 127),(R Z5490 u106 106)⟩,⟨(R u79 Z745 79),Z2247,Z3684,Z6022⟩,⟨Z1181,(R u113 Z2533 113),(R Z4274 u86 86),Z6552⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z7100 u40 40) u104 104),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1812,(R (R Z3015 u90 90) u106 106),(R Z4752 u86 86)⟩,⟨⟨(R u12 Z472 12),(R Z7759 u110 110),(R u12 Z472 12),(R u12 Z472 12)⟩,Z2016,Z3320,(R (R Z5718 u32 32) u106 106)⟩,⟨(R u79 Z792 79),Z2300,Z3794,Z6094⟩,⟨(R Z1283 u90 90),Z2594,(R Z4362 u60 60),(R (R Z6630 u40 40) u104 104)⟩⟩,⟨⟨⟨Z267,(R Z7197 u82 82),Z267,Z267⟩,Z1846,(R (R Z3121 u92 92) u116 116),(R Z5150 u106 106)⟩,⟨⟨(R Z562 u76 76),Z7836,(R Z562 u76 76),(R Z562 u76 76)⟩,Z2137,Z3460,(R Z5784 u60 60)⟩,⟨(R u84 Z950 84),Z2359,Z3992,(R (R (R Z6206 u40 40) u82 82) u104 104)⟩,⟨Z1383,(R u113 Z2733 113),Z4476,(R Z6706 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13848 ok13848)
