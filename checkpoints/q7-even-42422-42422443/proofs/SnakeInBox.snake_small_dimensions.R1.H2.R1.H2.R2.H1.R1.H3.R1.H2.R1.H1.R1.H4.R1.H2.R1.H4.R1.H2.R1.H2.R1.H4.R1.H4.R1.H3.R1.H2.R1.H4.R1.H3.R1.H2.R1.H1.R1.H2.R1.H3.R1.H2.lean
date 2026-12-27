import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s32723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 7453250308979743342630) (lf 57349)) (node (lf 1335331) (lf 9150548910053085855760) (lf 1335331) (lf 1335331)) (node (lf 1908937) (lf 1008916274136842312) (lf 1908937) (lf 1908937)) (node (lf 16980517101) (lf 1044943972181205062) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885902347) (lf 3195219) (lf 1044956066809086012) (lf 2885902347)) (node (lf 1433745) (lf 8265105201110486532124) (lf 1433745) (lf 1433745)) (node (lf 14698569875) (lf 666607518017028104) (lf 14698569875) (lf 14698569875)) (node (lf 13724918087124272316468) (lf 6567779555349635563528) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (node (lf 9002839869819446395028) (lf 113263120072776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305051) (lf 765693306889125908) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 6567707499954620760076) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 100066497495094) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 8265006135112823734324) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 909818390569893926) (lf 7449944167) (lf 7449944167)) (node (lf 8657838145) (lf 7453313349478921994260) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 729663413244969092) (lf 3227955) (lf 8560199070791429079082) (lf 729663413244969092)) (node (lf 1368103) (lf 119857237147676) (lf 1368103) (lf 1368103)) (node (lf 128657491869899) (lf 1117005965339246668) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040911023) (lf 1004423677276291154) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3178845) (lf 9003056054142271029322) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 11677564974) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116066455) (lf 1004418174752014344) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 8117333079141820743688) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 734172510832263184) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 123159127523406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 1004418175557320724) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 8117396131735627300876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230797) (lf 1135039058432458864) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 8265105214304626065460) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 909820589593149482) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 8707773011286746021908) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3277117) (lf 9002920932959310135346) (lf 1351813)) (node (lf 10994736881380318601250) (lf 8855256896282189807644) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12322920488879339913230) (lf 1135043453861691468) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177961) (lf 1099005865245966440) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154239499) (lf 3260771) (lf 3154239499) (lf 3154239499)) (node (lf 33538661834789) (lf 131953475846196) (lf 33538661834789) (lf 33538661834789)) (node (lf 1549304248956272712) (lf 1004393985764278284) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 16577880247) (lf 8560117987306438590472) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 136355548954736) (lf 106115288719541) (lf 106115288719541)) (node (lf 942187) (lf 860285396368900132) (lf 942187) (lf 942187)) (node (lf 1139548161054703836) (lf 6789140490831622602772) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319067) (lf 131951059927056) (lf 1319067) (lf 1319067)) (node (lf 1646725) (lf 8265006138411358617658) (lf 1646725) (lf 1646725)) (node (lf 1117024664621465828) (lf 1098976173398679602) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244301) (lf 801730897652367396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3195211) (lf 8560199078488010473528) (lf 1122313)) (node (lf 1351821) (lf 7896107269240841109532) (lf 1351821) (lf 1351821)) (node (lf 131955221397648) (lf 9298239994716249522262) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577896691) (lf 9002641686692668473352) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784716) (lf 3408241) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93091568025198314593337380) (lf 113262180548666) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956382669815962) (lf 990868890211549196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 8117477194329896861704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 15033172003) (lf 1269787) (lf 1269787)) (node (lf 67623924949019) (lf 9150593962542034059310) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852597349) (lf 1044925280483532836) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 7748398204264028389396) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 9298023783451228373008) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 1135012667535753280) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 115455096930364) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 945846087204700196) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 8117396146029278461990) (lf 155655)) (node (lf 417827) (lf 9150593946049359642640) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 7896134315027861192776) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 1099000917913403462) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476770955) (lf 3342675) (lf 1099005860212703292) (lf 11476770955)) (node (lf 1974417) (lf 8265123215508996046876) (lf 1974417) (lf 1974417)) (node (lf 14832787605) (lf 1004392885984198664) (lf 14832787605) (lf 14832787605)) (node (lf 16712114419) (lf 7453223270889304653832) (lf 16712114419) (lf 16712114419))) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772796967) (lf 131954818023496) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 1004400583371014164) (lf 14832853149) (lf 14832853149)) (node (lf 16980598971) (lf 8707529812508821061644) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569883) (lf 1080966176089964602) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 900818886621462580) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927751) (lf 1004418176765280294) (lf 7449927751) (lf 7449927751)) (node (lf 17249050817) (lf 8707691946493453205524) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 909824986230259762) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 138548935098396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173398212746) (lf 1080981565829988428) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856946281) (lf 1062964968028889170) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474236461060) (lf 3342685) (lf 9003056064037875679324) (lf 9887797112474236461060)) (node (lf 102816619585683) (lf 131953073193006) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 1044909887320743944) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147495) (lf 7305712368694143107080) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 864780748316999696) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1044916484390510612) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 1044912086343712780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720662262378037388) (lf 702640711807500304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238779568160) (lf 9298140896832749518900) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807751488355205487820872) (lf 1004423674591936554) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3318163) (lf 9002956945263654748180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 8560280139982768406578) (lf 4765048839)) (node (lf 11745452171) (lf 9150422815860589019164) (lf 11745452171) (lf 11745452171)) (node (lf 16040714439) (lf 9298122896727891165262) (lf 16040714439) (lf 16040714439)) (node (lf 1974505) (lf 5460866824533992112136) (lf 1974505) (lf 1974505))) (node (node (lf 13892722831) (lf 3211625) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412517) (lf 109963377180726) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961242) (lf 1004400582834143244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 909801896486076424) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897460) (lf 8264952088618760306734) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 122606552842276) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 8560027921910960783380) (lf 974959) (lf 974959))) (node (node (lf 1826977) (lf 7084360451406527102992) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 9298140900131284402234) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621449416) (lf 891813887665029176) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408145) (lf 8117369123332002562084) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 8707809059874974351416) (lf 9740205138888510980100)) (node (lf 129753781928076) (lf 9298059818845317169180) (lf 129753781928076) (lf 129753781928076)) (node (lf 1728595) (lf 9298167939321234718810) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 6567707497755597504520) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187983) (lf 3506545) (lf 1187983) (lf 1187983)) (node (lf 101716973740181) (lf 136351925076026) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555816989) (lf 1044957718492545036) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956185273) (lf 8117513223126915891208) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959644179) (lf 16643981347) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 9150404814656219037748) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 1099000915631702052) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 9002776801278559600660) (lf 1958079) (lf 1958079))) (node (node (lf 532513) (lf 8043681215233716191248) (lf 532513) (lf 532513)) (node (lf 1035945575462789254) (lf 8265105220901695832128) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68727060930667) (lf 127556167467068) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359007) (lf 1098968476816998436) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 9002812842170206535722) (lf 1106053)) (node (lf 1466531) (lf 98966515908636) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 8265123239698251857992) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927727) (lf 1004423676739420234) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 3227993) (lf 8560235114981610897478) (lf 11476885643)) (node (lf 63225610018867) (lf 9298167905236374257692) (lf 63225610018867) (lf 63225610018867)) (node (lf 2007261) (lf 1004403881100640264) (lf 2007261) (lf 2007261)) (node (lf 139104933028069) (lf 6789149491433807593480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 14362001484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218653) (lf 122605479100436) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 8560027917512914272268) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 1008911880586788928) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900736126696718364) (lf 927840484519936052) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15638257863) (lf 1062954526560845862) (lf 15638257863) (lf 15638257863)) (node (lf 17248952545) (lf 945837291111677972) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 1098976173398392882) (lf 9463472261)) (node (lf 819750800901554310) (lf 7379508363183486566428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468941) (lf 1080983764853276748) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723052) (lf 1044956066809110620) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720901) (lf 3440993) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 102266661453876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794711) (lf 1098953083654496264) (lf 794711) (lf 794711)) (node (lf 7986896951) (lf 8560090965708674318344) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 138552827412566) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821409) (lf 1098959680724000788) (lf 17248821409) (lf 17248821409)) (node (lf 139105067180253) (lf 8560199054298754662412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990878240020267148) (lf 98965710602256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705568800) (lf 864791189114060854) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044872) (lf 860288695843356722) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3383707) (lf 8707908119275567382548) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 891813885987225656) (lf 11208302727)) (node (lf 15771984011) (lf 7600923335263932383260) (lf 15771984011) (lf 15771984011)) (node (lf 16174932169) (lf 8265123247394833252438) (lf 16174932169) (lf 16174932169)) (node (lf 8255348851) (lf 6789032397843495747592) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706439) (lf 3342697) (lf 13892706439) (lf 13892706439)) (node (lf 64325524332597) (lf 119858981978166) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733373595) (lf 891817738975625228) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034805) (lf 1062924286098374664) (lf 8658034805) (lf 8658034805))) (node (node (lf 188425) (lf 12885450816) (lf 188425) (lf 188425)) (node (lf 136352328261814) (lf 7600959373956556062766) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990887) (lf 909817291058266148) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 6789149498030877360148) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 7084369458605781860368) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 8265042170506912530496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 1044940129259290680) (lf 7181262891) (lf 7181262891)) (node (lf 3391763) (lf 828752495416639524) (lf 3391763) (lf 3391763)))) (node (node (node (lf 109960357789828) (lf 3490125) (lf 8707908139066776682552) (lf 109960357789828)) (node (lf 11142112669538808283150) (lf 1008892084881031196) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470512453668972421186) (lf 9298276037806919712880) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9224480056519836713138) (lf 7453151213295266594824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187981) (lf 3178869) (lf 1187981) (lf 1187981)) (node (lf 134702322573461) (lf 113262583201856) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057741) (lf 1098955282677751820) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531563521933496) (lf 8560280116893024223240) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361547) (lf 16912769148) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078634) (lf 837768491838160948) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241445) (lf 1004400584578973734) (lf 15638241445) (lf 15638241445)) (node (lf 8658067569) (lf 7453286327881157722132) (lf 8658067569) (lf 8658067569))) (node (node (lf 6510092321) (lf 981863889644388368) (lf 6510092321) (lf 6510092321)) (node (lf 4899528713) (lf 9298140903429819285568) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930637) (lf 134148203995196) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490079) (lf 8560199067492894195748) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 891806189405831210) (lf 1138823)) (node (lf 1315106069256880132) (lf 109961632350236) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 9298276015816687157320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 1062972121162809418) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3391835) (lf 9003056051943247773766) (lf 1155085)) (node (lf 63225878437907) (lf 100067235512366) (lf 63225878437907) (lf 63225878437907)) (node (lf 134155184259220) (lf 909801897895477256) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114357) (lf 6789167505832317108232) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 16643981388) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 909808494965243924) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 8560090967907697573900) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 1117002669690388552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1080962874132234292) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1099000915765919782) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 1098959680723976212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 9002902918560800620594) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8264952078723155656732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254456089550860) (lf 1117015860944044108) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 16175194349) (lf 1098999263142862940) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 3539297) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286643) (lf 113261777895476) (lf 33538930286643) (lf 33538930286643)) (node (lf 8120967241) (lf 1004384090159480844) (lf 8120967241) (lf 8120967241)) (node (lf 16712130791) (lf 7305739390291907379208) (lf 16712130791) (lf 16712130791))) (node (node (lf 712727) (lf 819744752848519196) (lf 712727) (lf 712727)) (node (lf 4362543157) (lf 138553095848026) (lf 4362543157) (lf 4362543157)) (node (lf 876647) (lf 860278799299035172) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 8707908114877520871436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 113259361976336) (lf 221199) (lf 221199)) (node (lf 581699) (lf 963870381587398710) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 1004423675128807474) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227913) (lf 6567806592340562624548) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 1044936275599523896) (lf 11208417415)) (node (lf 1400973) (lf 9150449837458353291292) (lf 1400973) (lf 1400973)) (node (lf 16175079625) (lf 8855446079352376918102) (lf 16175079625) (lf 16175079625)) (node (lf 8255332435) (lf 7748263089678137262088) (lf 8255332435) (lf 8255332435))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 138550679928886) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 1004413776973873164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121032761) (lf 8560181037701221892104) (lf 8121032761) (lf 8121032761))) (node (node (lf 466965) (lf 622659) (lf 466965) (lf 466965)) (node (lf 33539064422427) (lf 8265069182209072152622) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990819) (lf 1004418176631062564) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 6789167512429386874900) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 8043645186436697161744) (lf 1564815) (lf 1564815)) (node (lf 118211393167559) (lf 981890277923455040) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 1098979471933562936) (lf 15906726059) (lf 15906726059)) (node (lf 3293461) (lf 8707691955289546227748) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1812045835) (lf 3457359) (lf 1044946171204288572) (lf 1812045835)) (node (lf 16040452267) (lf 7896134290838605381660) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 630578720997998600) (lf 14698602707) (lf 14698602707)) (node (lf 68727329300533) (lf 8707529810309797806088) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1543675923) (lf 3309941) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 131954281152576) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492374438441861196) (lf 1004392886789505044) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8389615731) (lf 9003056017858387312648) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111123) (lf 1008905283517022260) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 7379562419573154644020) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 122606687060006) (lf 2007269) (lf 2007269)) (node (lf 8658034785) (lf 8707664924895688933396) (lf 8658034785) (lf 8658034785))) (node (node (lf 12953329809) (lf 7896134284241535614992) (lf 12953329809) (lf 12953329809)) (node (lf 15638012103) (lf 9298276011418640646208) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091627) (lf 945864779774967878) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227941) (lf 9003001990056021557284) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 801731997163995174) (lf 90117)) (node (lf 303139) (lf 9298122862643030704144) (lf 303139) (lf 303139)) (node (lf 1646729) (lf 1080973869248512072) (lf 1646729) (lf 1646729)) (node (lf 16980484325) (lf 1062958370959122502) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033517067) (lf 3227987) (lf 1062970465587003452) (lf 5033517067)) (node (lf 1974447) (lf 8855401011470265925660) (lf 1974447) (lf 1974447)) (node (lf 1089990970954113170) (lf 1004384089891045384) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13724936101522781798452) (lf 6789140484234552836104) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 1098977826827436180) (lf 117661166649416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103322218715) (lf 1004396185324437524) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 6789068428839538032652) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 1008906383028650038) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 8855301945472603127860) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 1004413778718703654) (lf 7986815079) (lf 7986815079)) (node (lf 17249050873) (lf 7748461254658811691028) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3309875) (lf 9002920928561263624234) (lf 1089541)) (node (lf 56628540203047) (lf 123155772080156) (lf 56628540203047) (lf 56628540203047)) (node (lf 119860593516682) (lf 1135020364117164108) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040714415) (lf 1044950575089516626) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 3244381) (lf 8560280157574954451026) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 113261375242286) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553951430) (lf 990896930509520904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513076) (lf 8707628889501600137224) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 10939924496) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 131955220676686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 990873288258060308) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 8560117989505461846028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521223348365) (lf 85771570872336) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 8855401024664405458996) (lf 1564847) (lf 1564847)) (node (lf 62129454243913) (lf 945849386612178986) (lf 62129454243913) (lf 62129454243913)) (node (lf 3252619) (lf 9002920916466635718676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8117513246216660074546) (lf 1105927)) (node (lf 10994736874783047434250) (lf 7084387479601361141788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 8043744299713359953998) (lf 13893198023) (lf 13893198023)) (node (lf 17248952557) (lf 1099005860212703327) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154239495) (lf 3309923) (lf 3154239495) (lf 3154239495)) (node (lf 33538661834773) (lf 136351522422836) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 765688908842614796) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 8707691939896383438856) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1080953531236483100) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297269) (lf 138554572243056) (lf 136901614297269) (lf 136901614297269)) (node (lf 942115) (lf 860288694903832612) (lf 942115) (lf 942115)) (node (lf 1153060609204256988) (lf 738671706776043540) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1319063) (lf 136349106503696) (lf 1319063) (lf 1319063)) (node (lf 1876101) (lf 9150449853951027707962) (lf 1876101) (lf 1876101)) (node (lf 1080992019110461640) (lf 105015708975160) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293453) (lf 7305712384087305895972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1140924423) (lf 3244363) (lf 8707773031077955321912) (lf 1140924423)) (node (lf 1941669) (lf 8043681221830785957916) (lf 1941669) (lf 1941669)) (node (lf 131956429406352) (lf 9298276023513268551766) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846332147) (lf 6051198663690790535176) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784712) (lf 3441009) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93091568025198314593337364) (lf 119859250413626) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810525) (lf 1004423672578670604) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 8560199052099731406856) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946378259) (lf 15033720928) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 6863008549512073887796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 1062939679261450276) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 8117333085738890510356) (lf 2023647) (lf 2023647))) (node (node (lf 4362346525) (lf 900799095412162576) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865450695) (lf 7896134310629814681664) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15772246187) (lf 122609640030268) (lf 15772246187) (lf 15772246187)) (node (lf 3473693) (lf 990882084149493796) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 891803990382575654) (lf 155659)) (node (lf 1351843) (lf 9298167898639304491024) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 8265105225299742343240) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 945866978798223434) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 3424599) (lf 1099008059235991612) (lf 13624254603)) (node (lf 131954281660560) (lf 9150566931048665137180) (lf 131954281660560) (lf 131954281660560)) (node (lf 2007251) (lf 860278797419986952) (lf 2007251) (lf 2007251)) (node (lf 16980549875) (lf 8560027915313891016712) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 136352864600136) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 860288693830090772) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 9002677717688710758412) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129505521677) (lf 105564055633984) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810909) (lf 7896107282434980642868) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 990896932522786854) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 9002839851673342902292) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 990889780730888242) (lf 1409392645)) (node (lf 100617059360903) (lf 6715425576528734748700) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625469003) (lf 1117010363385823308) (lf 59929625469003) (lf 59929625469003)) (node (lf 70926084186217) (lf 1062972121699680338) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321394720907) (lf 3318163) (lf 9003074078436385194076) (lf 86321394720907)) (node (lf 133603213598867) (lf 136351119769646) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 1044957718224109576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7453286321284087955464) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147990677) (lf 89619861962768) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 1044957719029415956) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672121417788) (lf 1062926485121630220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 8855139796094808195088) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 8855446060660679245876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 1062972119015325738) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326211) (lf 8560280123490093989908) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79187223900077411688054791) (lf 3473729) (lf 9003001997752602951730) (lf 79187223900077411688054791)) (node (lf 15772016811) (lf 9297996768450533867548) (lf 15772016811) (lf 15772016811)) (node (lf 13893165199) (lf 8265123242996786741326) (lf 13893165199) (lf 13893165199)) (node (lf 2105585) (lf 6051162634893771505672) (lf 2105585) (lf 2105585))) (node (node (lf 11745222795) (lf 3228009) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 12214435894) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357895706) (lf 828739303625916428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 945830694041911304) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 12483584058) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 9150449847353957941294) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990885) (lf 891817740586237988) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 8707601874500905631764) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 7379508356586416799760) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 9298167921729048674362) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 1004411580903374904) (lf 1925227) (lf 1925227)) (node (lf 3457297) (lf 8560090981101837107236) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79174032212100) (lf 3375437) (lf 8560280143281303289912) (lf 79174032212100)) (node (lf 1433647) (lf 927827290380402716) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 9298276025712291807322) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 6789068426640514777096) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940489) (lf 3539313) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 138550948364346) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605901) (lf 1062926485121916940) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058410315284712) (lf 8560235080896750436360) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107127827) (lf 16644333688) (lf 6107127827) (lf 6107127827)) (node (lf 138001260109979) (lf 9297978767246163886132) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 860280998456541222) (lf 15906709733) (lf 15906709733)) (node (lf 1827007) (lf 6789203541226405904404) (lf 1827007) (lf 1827007))) (node (node (lf 794657) (lf 9150485859658302554128) (lf 794657) (lf 794657)) (node (lf 1035945575865442438) (lf 9298122889031309770816) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129722712141) (lf 127550328922172) (lf 62129722712141) (lf 62129722712141)) (node (lf 3408159) (lf 8560181053094384680996) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 828755793951522858) (lf 1138821)) (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 9298140907827865796680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 1044946171204460618) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3277145) (lf 8707809067571555745862) (lf 13624369291)) (node (lf 32439284424723) (lf 9150666010240467468316) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810581) (lf 74773166522376) (lf 1810581) (lf 1810581)) (node (lf 16980582645) (lf 747672308961034248) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 14630469708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 891817739512496148) (lf 16980353181) (lf 16980353181)) (node (lf 16846119099) (lf 747674507984289804) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 1080969474624847936) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 963869282075770932) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 1062972118746890278) (lf 15638257831) (lf 15638257831)) (node (lf 17248952513) (lf 990873288056471572) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 7748524321546269409330) (lf 10000343173)) (node (lf 1035927981531652258) (lf 810733699934355484) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1495254456089550922) (lf 1117012562409111628) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1657395039200723048) (lf 1044957723861254236) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940485) (lf 3473761) (lf 9731940485) (lf 9731940485)) (node (lf 8929061900174174208146) (lf 105565196386356) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120885321) (lf 1099000913752653832) (lf 8120885321) (lf 8120885321)) (node (lf 7986798679) (lf 8707664918298619166728) (lf 7986798679) (lf 7986798679))) (node (node (lf 188435) (lf 10469269532) (lf 188435) (lf 188435)) (node (lf 4362543159) (lf 123159932829786) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564941984) (lf 1098983322371915796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719085) (lf 8560235083095773691916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489035404) (lf 105562780467216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953526433) (lf 7896071254737473241142) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860028488) (lf 891810589130145842) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457287) (lf 9003056024455457079316) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 909828284765143096) (lf 13355786375)) (node (lf 129205167055019) (lf 7896071240443822080028) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893181585) (lf 8855419057754612645974) (lf 13893181585) (lf 13893181585)) (node (lf 7852679251) (lf 630578718649188360) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 3178861) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 123157516910646) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139035) (lf 891789698409218060) (lf 138003542139035) (lf 138003542139035)) (node (lf 8121131113) (lf 1098953083654209544) (lf 8121131113) (lf 8121131113))) (node (node (lf 2214764553) (lf 13422362691) (lf 2214764553) (lf 2214764553)) (node (lf 136352328261812) (lf 927837185985052718) (lf 136352328261812) (lf 136352328261812)) (node (lf 1892515) (lf 1004413778584485924) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 747678906030800916) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 7600878292670588829712) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 9150485886046581620800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 1044936275599810616) (lf 16040960235) (lf 16040960235)) (node (lf 3490067) (lf 7453313358275015016484) (lf 3490067) (lf 3490067)))) (node (node (node (lf 109960827576454) (lf 3539277) (lf 9003074058645175894072) (lf 109960827576454)) (node (lf 11142328850567594852366) (lf 1080949679992700956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 122606687084582) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007157) (lf 7748299118475156291592) (lf 2007157) (lf 2007157))) (node (node (lf 1187977) (lf 3195253) (lf 1187977) (lf 1187977)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555702301) (lf 1099000914021089292) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153058410315186360) (lf 8707854069482969071624) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550643867) (lf 16912449603) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078618) (lf 8264979113515059462196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 860288695038050342) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 7748434233061047418900) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813393) (lf 1008885487811264528) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 8855446067257749012544) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 134155384815676) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522847) (lf 9002920925262728740900) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 909820588183748650) (lf 1204359)) (node (lf 10773348927598900822020) (lf 10469605404) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 963883575726948428) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1098989367538212938) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 3473755) (lf 8560235117180634153034) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 102266258800686) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 1004413776705437704) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 765686707470549000) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 16912449612) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 1004413777510744084) (lf 778331) (lf 778331)) (node (lf 70926889558077) (lf 9002812825677532119052) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280076) (lf 1080977171206242382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1135006070465986612) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 828755796300333098) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3506491) (lf 7748542335944778924082) (lf 1155205)) (node (lf 1400875) (lf 8855247889082935050268) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1135030259721961548) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 1099000919389798492) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 3162467) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 117659824472116) (lf 31339638579237) (lf 31339638579237)) (node (lf 794697) (lf 738667311078342668) (lf 794697) (lf 794697)) (node (lf 16712130775) (lf 7453313342881852227592) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 864780749122306076) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023605) (lf 131956428636256) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 1004393987374891044) (lf 942183) (lf 942183)) (node (lf 1153060609606975724) (lf 9003056020057410568204) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778267) (lf 117657408552976) (lf 778267) (lf 778267)) (node (lf 614467) (lf 8855401025763917086774) (lf 614467) (lf 614467)) (node (lf 136904835899593) (lf 1062972119552196658) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293449) (lf 765702100633337892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 1062950674377441336) (lf 13355901063)) (node (lf 1941675) (lf 9298023790048298139676) (lf 1941675) (lf 1941675)) (node (lf 15101141137) (lf 9150593984532266614870) (lf 15101141137) (lf 15101141137)) (node (lf 8255332403) (lf 8117197971152999383048) (lf 8255332403) (lf 8255332403))) (node (node (lf 18143082815497) (lf 3342701) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299813) (lf 105565599039546) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 945860934504169484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955258445950943288) (lf 8707754990291166740488) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270345) (lf 13825761358) (lf 270345) (lf 270345)) (node (lf 67624059232299) (lf 9150512897748741242926) (lf 67624059232299) (lf 67624059232299)) (node (lf 1089999768121016482) (lf 990882084351082532) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2056431) (lf 765693304540315668) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 8265006115321614434320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486189767) (lf 1008911876090331200) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 1099000916973879352) (lf 16040943819) (lf 16040943819)) (node (lf 3326229) (lf 9002839860469435924516) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885787659) (lf 3490127) (lf 1098989367538040892) (lf 2885787659)) (node (lf 16040452263) (lf 8855364982673246896156) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 1004379691844468744) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 9002677715489687502856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812111379) (lf 3342709) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 136352327729216) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12839366271999406604316) (lf 860278798225293332) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8389615707) (lf 9003074032256896827400) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 1080962877555081268) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 864790089602433076) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547813) (lf 891803992060379174) (lf 16443547813) (lf 16443547813)) (node (lf 8658034753) (lf 9002812830075578630164) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813457) (lf 8043744265628499492880) (lf 15100813457) (lf 15100813457)) (node (lf 13490512009) (lf 927851479636213832) (lf 13490512009) (lf 13490512009)) (node (lf 16175177963) (lf 1004418178912763974) (lf 16175177963) (lf 16175177963)) (node (lf 3260709) (lf 8707908128071660404772) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 9002812839971183280166) (lf 155653)) (node (lf 319523) (lf 8265123208911926280208) (lf 319523) (lf 319523)) (node (lf 15638012041) (lf 1117002666804346952) (lf 15638012041) (lf 15638012041)) (node (lf 1135039063399416036) (lf 1062972120894373958) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9597722763) (lf 3277139) (lf 1098999263142838332) (lf 9597722763)) (node (lf 1581201) (lf 9150548916650155622428) (lf 1581201) (lf 1581201)) (node (lf 1810643) (lf 860277697908342792) (lf 1810643) (lf 1810643)) (node (lf 13724936103172250566708) (lf 738665109706276872) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296204436) (lf 119860189937736) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709890977949) (lf 801722101760671764) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 666609714691473420) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 1080963977066709046) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977629) (lf 9150449850652492824628) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 945860936248999974) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 8117396136133673811988) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3326259) (lf 828760191998033970) (lf 872488965)) (node (lf 56628003266567) (lf 131951865233436) (lf 56628003266567) (lf 56628003266567)) (node (lf 128656686538890) (lf 981902372551442508) (lf 128656686538890) (lf 128656686538890)) (node (lf 8855513644349823500462) (lf 1044950569250971730) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797105876965343236) (lf 3277149) (lf 8707908153360427843666) (lf 9887797105876965343236)) (node (lf 102816485367955) (lf 119858445107246) (lf 102816485367955) (lf 102816485367955)) (node (lf 999917328870719638) (lf 990866691188293640) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 9002776794681489833992) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 819744752043212816) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 136353267253326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 1004423673115541524) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 8707691942095406694412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682637) (lf 7084252365015470014480) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 8265123228703135580212) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 1004418177033715754) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 8560235087493820203028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 8560235103986494619698) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 7379535384781250838556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714443) (lf 8855401038958056620110) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 1099008059235991647) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3342691) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 138550545711156) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 1004396184787566604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 9002839845076273135624) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 11678277678) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 138555109113976) (lf 136902151184567) (lf 136902151184567)) (node (lf 106994141370981130044981282) (lf 828752497765449764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 7305649324896429572116) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 138548129792016) (lf 1319055) (lf 1319055)) (node (lf 15302459524) (lf 9298023806540972556346) (lf 15302459524) (lf 15302459524)) (node (lf 1117020816129425608) (lf 101161445589048) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326221) (lf 7453286336677250744356) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1140924421) (lf 3260747) (lf 9002920936257845018680) (lf 1140924421)) (node (lf 1941645) (lf 8265042150715703230492) (lf 1941645) (lf 1941645)) (node (lf 1080987069697294480) (lf 8855446081551400173658) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16443662547) (lf 6124985639985762959368) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971768328) (lf 3457393) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93091568007182266614972436) (lf 123157785346106) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332555817037) (lf 1044912086343737356) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956283577) (lf 8707773004689676255240) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 15033172035) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 7084369478396991160372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 1062972118612672548) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 8560054943508725055508) (lf 2023615) (lf 2023615))) (node (node (lf 6509830173) (lf 7600959357463881646096) (lf 6509830173) (lf 6509830173)) (node (lf 963883583378350214) (lf 9150512907644345892928) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9224444023324234301610) (lf 120952655151164) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490077) (lf 1044925280483246116) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 990883183661121574) (lf 286739)) (node (lf 1368227) (lf 9298239956233342550032) (lf 1368227) (lf 1368227)) (node (lf 58829174317131) (lf 9150548940839411433544) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211023) (lf 1004418179181199434) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3178841) (lf 7748542346939895201862) (lf 11476787339)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 1728661) (lf 1004393985495842824) (lf 1728661) (lf 1728661)) (node (lf 139104664576181) (lf 8707601867903835865096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 138551887888456) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980386013) (lf 828743701672427540) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 738667308729532428) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 927847087293972544) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900736126696767540) (lf 8265042163909842763828) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16040927463) (lf 1004423674323501094) (lf 16040927463) (lf 16040927463)) (node (lf 17249018081) (lf 891794094777925652) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 1044932977064640562) (lf 2483134469)) (node (lf 127005875364007) (lf 6862999529118679597084) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 1135024762163740748) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 1098993765584724050) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940491) (lf 3375457) (lf 9003074085033454960744) (lf 9731940491)) (node (lf 6863008549520194945170) (lf 138550143057966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510272585) (lf 1062924286098661384) (lf 6510272585) (lf 6510272585)) (node (lf 8121147447) (lf 7748434226463977652232) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925125) (lf 927831143100301328) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 131955757547606) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821469) (lf 1062930883168428052) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792886373586534460) (lf 1098955282677465100) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084564) (lf 9150287701274697891856) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96718788228421268288241696) (lf 9298167918430513791028) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040712) (lf 1098971775352168490) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 8707854076080038838292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9003056040948131495986) (lf 9597689991)) (node (lf 12550758539) (lf 7379562406379015110684) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 9298140911126400680014) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 6272523563778688778248) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3260777) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286629) (lf 113261912113206) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439179) (lf 76972189777932) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440393833) (lf 990866690986704904) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675913) (lf 12885426211) (lf 1543675913) (lf 1543675913)) (node (lf 1116998273120780468) (lf 9298023799943902789678) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876131) (lf 891802892548751396) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 9002749779680795328532) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 810727102864588816) (lf 1269903) (lf 1269903)) (node (lf 56630687883271) (lf 9298276008120105762874) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742795) (lf 945860937456959544) (lf 7315742795) (lf 7315742795)) (node (lf 3490065) (lf 8707664933691781955620) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900799099506311300) (lf 3391821) (lf 8707854095871248138296) (lf 900799099506311300)) (node (lf 25841409253391) (lf 963856087936237596) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757748243) (lf 9150666047623862812768) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315699) (lf 666607515668217864) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 109964048269376) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398229021) (lf 1062972117002059788) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445854497302812360888) (lf 8707809033486695284744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 16643981379) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 7084387492795500675124) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443580645) (lf 1004396186532397094) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 801722101559345172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 9298059812248247402512) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 8265123235300205346880) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 129757338239036) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440927) (lf 9002902910864219226148) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 7453313361573549899818) (lf 1204357)) (node (lf 1315079680977813508) (lf 102265050841116) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 99740291179273090748661770) (lf 9150593976835685220424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 1044957722653294666) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3342681) (lf 8560280150977884684358) (lf 13624500363)) (node (lf 63225878470707) (lf 9298275991627431346204) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482261) (lf 891787499385962504) (lf 16443482261) (lf 16443482261)) (node (lf 139104933028021) (lf 9002758780282980319240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013756563) (lf 3408255) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 15033172044) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 891794096455729172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9298289549712696230074) (lf 8560036924712169029644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85835946946058649289785356) (lf 1135012667535679552) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 981883680853688372) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1098983323579875366) (lf 16040911047) (lf 16040911047)) (node (lf 17248821441) (lf 1044916484390223892) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 8117459203021131530290) (lf 11074084997)) (node (lf 1035923583015338118) (lf 7600869292068403839004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495245658989871116) (lf 1135026961187029068) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 1657395039200706664) (lf 1062970465587028060) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537279629) (lf 3490145) (lf 10537279629) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 109963242962996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 712777) (lf 860268902083624972) (lf 712777) (lf 712777)) (node (lf 7986667575) (lf 9002812823478508863496) (lf 7986667575) (lf 7986667575))) (node (node (lf 188423) (lf 10940022812) (lf 188423) (lf 188423)) (node (lf 66524816023607) (lf 131956025983066) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 1098959680724262932) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 8560280119092047478796) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 109960827043856) (lf 270351) (lf 270351)) (node (lf 17248559289) (lf 9150449851752004452406) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803303) (lf 1004411580500721714) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178761) (lf 9003074038853966594068) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 945857082320977976) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 8043645193033766928412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079631) (lf 9150566962934502342742) (lf 16175079631) (lf 16175079631)) (node (lf 7852679219) (lf 7305541231908302716936) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 131953610063926) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 1004411577950584844) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077753) (lf 7453376393276635529224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825377289) (lf 622627) (lf 3825377289) (lf 3825377289)) (node (lf 1531963) (lf 963865983540887598) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 945860936114782244) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 9002758786880050085908) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 7379535378184181071888) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 9298059838636526469184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 1062950674377728056) (lf 16846266603) (lf 16846266603)) (node (lf 3178773) (lf 8117396144929766834212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109960827576452) (lf 3359055) (lf 990900775847247932) (lf 109960827576452)) (node (lf 11142328850567594819598) (lf 1116978477548535836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 105014501302310) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329415221) (lf 8117233999950018412552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1319057) (lf 3228021) (lf 1319057) (lf 1319057)) (node (lf 134702591025317) (lf 119859653066816) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057693) (lf 860277698713649172) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410180968632) (lf 9003001974662858768392) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698127515) (lf 98961147199523) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998013082) (lf 8855274923874838855732) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1941733) (lf 1004403883113906214) (lf 1941733) (lf 1941733)) (node (lf 8658067521) (lf 8117369114535909539860) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329821) (lf 1116971880478769168) (lf 12953329821) (lf 12953329821)) (node (lf 7047028745) (lf 9150593972437638709312) (lf 7047028745) (lf 7047028745)) (node (lf 13429734148749317144652) (lf 909835982755938374) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178789) (lf 8560280132286187012132) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3522863) (lf 1044928579018129450) (lf 1204363)) (node (lf 10773348927598900822020) (lf 113260167282716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 981897974504865868) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1099000918181838922) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143932939) (lf 3490139) (lf 8560280153176907939914) (lf 42333143932939)) (node (lf 92487031319405306755432466) (lf 105564793733166) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5839151175) (lf 945860934235734024) (lf 5839151175) (lf 5839151175)) (node (lf 139104664461493) (lf 7305676339897124077576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3557007381) (lf 3539327) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 117661569302606) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 945860935041040404) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 828739301277106188) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 1117015863829921888) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 8855364995867386429492) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 1004411579963850794) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 9002902902068126203924) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 8117477217419641045042) (lf 11074183301)) (node (lf 32438747488267) (lf 9297969746852769595420) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322848423038629232654) (lf 1117024657037197388) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974511) (lf 1062977062656868447) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 3195235) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 991329) (lf 1004392886252634124) (lf 991329) (lf 991329)) (node (lf 16712130743) (lf 7748461248061741924360) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659591) (lf 89620667269148) (lf 5838659591) (lf 5838659591)) (node (lf 8120639541) (lf 136354475212896) (lf 8120639541) (lf 8120639541)) (node (lf 843843) (lf 765702102982148132) (lf 843843) (lf 843843)) (node (lf 1153060609606975708) (lf 6272631656766815633428) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 516111) (lf 119856431841296) (lf 516111) (lf 516111)) (node (lf 680003) (lf 7379562422871689527354) (lf 680003) (lf 680003)) (node (lf 136905372803273) (lf 1098976173398417458) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 7453250307880231714852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 1098979471933276216) (lf 13356032135)) (node (lf 11476967565) (lf 900805692481929244) (lf 11476967565) (lf 11476967565)) (node (lf 131956429406408) (lf 9298167937122211463254) (lf 131956429406408) (lf 131956429406408)) (node (lf 7718199347) (lf 8559919828922833928200) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3285391) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 109963645616186) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675162) (lf 945832893937762316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 9002902895471056437256) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 466953) (lf 14362632278) (lf 466953) (lf 466953)) (node (lf 32439015923739) (lf 8265105211006091182126) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 1004423674189283364) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 7305676346494193844244) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 8855301925681393827856) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1080969471202000960) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 122608834625596) (lf 16040943787) (lf 16040943787)) (node (lf 3473689) (lf 891802890870947876) (lf 3473689) (lf 3473689)))) (node (node (node (lf 5033271307) (lf 3539279) (lf 990907372917112892) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 9150512887853136592924) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 666607515869544456) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 6125057697579801018376) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319140) (lf 138551351017536) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861148) (lf 747678908379611156) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615675) (lf 6051198665889813790732) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 837769597188259894) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 7600923348458071916596) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876133) (lf 1004411579695415334) (lf 1876133) (lf 1876133)) (node (lf 8657969249) (lf 828743699323617300) (lf 8657969249) (lf 8657969249))) (node (node (lf 15101075617) (lf 8265105194513416765456) (lf 15101075617) (lf 15101075617)) (node (lf 15638012103) (lf 963880277192048712) (lf 15638012103) (lf 15638012103)) (node (lf 16980484331) (lf 990900776048754758) (lf 16980484331) (lf 16980484331)) (node (lf 3309861) (lf 9003056033251550101540) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 828753594928267302) (lf 90119)) (node (lf 352291) (lf 9298140877041540218896) (lf 352291) (lf 352291)) (node (lf 15638012041) (lf 1135017065582264392) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1098987168514957382) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 3293523) (lf 1062977062656868412) (lf 10403029131)) (node (lf 1974465) (lf 9298122869240100470812) (lf 1974465) (lf 1974465)) (node (lf 16443482323) (lf 738665112055087112) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028083) (lf 7305649318299359805448) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 3375485) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 801722103908155412) (lf 16980353243) (lf 16980353243)) (node (lf 16980599003) (lf 8559955859918876213260) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 1008908582051905594) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 9298023803242437673012) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 945847187588923430) (lf 7047274535) (lf 7047274535)) (node (lf 17249050849) (lf 8560117993903508357140) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 9002839868166017318962) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 136349911810076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128657491845258) (lf 1008923970718318668) (lf 128657491845258) (lf 128657491845258)) (node (lf 1974385) (lf 1044957723190165586) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474035109892) (lf 3293533) (lf 8707908158857985982556) (lf 9887797112474035109892)) (node (lf 133603213615283) (lf 123156980039726) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951382) (lf 1004423672310235144) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147507) (lf 801715504489578504) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516339626117) (lf 837759150552727568) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 138552290541646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 1044940126843371540) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 9002839847275296391180) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572181645) (lf 7379400270195359711248) (lf 121506572181645) (lf 121506572181645)) (node (lf 70922862567457) (lf 8855419039062914973748) (lf 70922862567457) (lf 70922862567457)) (node (lf 66528037642313) (lf 990885382885965866) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 8707809040083765051412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 9002956961756329164850) (lf 4764803079)) (node (lf 12550791339) (lf 8264979100320919928860) (lf 12550791339) (lf 12550791339)) (node (lf 13893197967) (lf 9150548944137946316878) (lf 13893197967) (lf 13893197967)) (node (lf 1974509) (lf 1099008066416705644) (lf 1974509) (lf 1974509))) (node (node (lf 9731956871) (lf 3178857) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 105565330604086) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398212635) (lf 860285394758287372) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577650871) (lf 891787497708158984) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 12080930868) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184565) (lf 7084360467899201519662) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892581) (lf 90166329311268) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 7453223277486374420500) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 7379481334988652527632) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1135009369000869946) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465800) (lf 891817741928415288) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375377) (lf 7748434241857140441124) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899086345) (lf 3293515) (lf 8117513249515194957880) (lf 4899086345)) (node (lf 15906152589) (lf 9150485866255372320796) (lf 15906152589) (lf 15906152589)) (node (lf 131956429357200) (lf 9150593986731289870426) (lf 131956429357200) (lf 131956429357200)) (node (lf 16443662515) (lf 6272559592575707807752) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 131953878499386) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057755) (lf 1044912086343999500) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 9002920909869565952008) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 16107462768) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 819754093328646196) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 1098968476817285156) (lf 7315693605) (lf 7315693605)) (node (lf 1958111) (lf 8707628896098669903892) (lf 1958111) (lf 1958111))) (node (node (lf 270353) (lf 7896107262643771342864) (lf 270353) (lf 270353)) (node (lf 1035941177416278150) (lf 8043744292016778559552) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941613) (lf 122610311200828) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 1062939679261163556) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 7453286339975785627690) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 43435877294091) (lf 9298122893429356281928) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584210991) (lf 990902975072010314) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3211609) (lf 8560199086184591867974) (lf 13624270987)) (node (lf 32439284441139) (lf 9150593952646429409308) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 860288693024784392) (lf 16443400341) (lf 16443400341)) (node (lf 16443662517) (lf 9002749773083725561864) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 13825065036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304989) (lf 1004403881905946644) (lf 15101304989) (lf 15101304989)) (node (lf 16846250203) (lf 8117306059743079727116) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 981890282822516800) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900734477227950108) (lf 9298059832039456702516) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577798375) (lf 1044940128051331110) (lf 16577798375) (lf 16577798375)) (node (lf 17249018049) (lf 909808493555843092) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483200005) (lf 3473719) (lf 1062947375842558002) (lf 2483200005)) (node (lf 127005875298439) (lf 7084360458003596869660) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551710733) (lf 1008926169741606988) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657386792662171752) (lf 1099000918718709842) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537246859) (lf 3408225) (lf 10537246859) (lf 10537246859)) (node (lf 8929061901273753084066) (lf 100067638165556) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120967255) (lf 1062972116733624328) (lf 8120967255) (lf 8120967255)) (node (lf 7986896983) (lf 8117369107938839773192) (lf 7986896983) (lf 7986896983))) (node (node (lf 810733704834072708) (lf 981874338628845584) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 136353804124246) (lf 3825655861) (lf 3825655861)) (node (lf 15101304993) (lf 1062972117538930708) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245805) (lf 8560181039900245147660) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990879889489084556) (lf 95667175669776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601568) (lf 9298239976024551850036) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004680) (lf 1099000916034355242) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3482023) (lf 9003001981259928535060) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 9003074055346641010738) (lf 10134560903)) (node (lf 15772115115) (lf 864776895462899740) (lf 15772115115) (lf 15772115115)) (node (lf 15101190345) (lf 9298167932724164952142) (lf 15101190345) (lf 15101190345)) (node (lf 7986913395) (lf 6567671468958578475016) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 117659958689846) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003542139083) (lf 122604942229516) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621122665) (lf 1044909887320457224) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3825393685) (lf 12886237248) (lf 3825393685) (lf 3825393685)) (node (lf 136351858475188) (lf 900815588086579246) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 1004411579561197604) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 6567788569145960087572) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 8264952072126085890064) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 900825483691229248) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 990893079467360312) (lf 7315742763) (lf 7315742763)) (node (lf 3522833) (lf 9002812838871671652388) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900799099506311300) (lf 3457357) (lf 9003002001051137835064) (lf 900799099506311300)) (node (lf 61026049810471) (lf 981870486714155036) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 9298276029010826690656) (lf 63228026183699) (lf 63228026183699)) (node (lf 16309182643) (lf 7305577260705321746440) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 134702322573477) (lf 12885524544) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725718605853) (lf 1098983321835044876) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 9002956938666584981512) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 16912449571) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 7379535397975390371892) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908965) (lf 860285396503117862) (lf 1908965) (lf 1908965)) (node (lf 8658067577) (lf 7305712375291212873748) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830161) (lf 963849490866470928) (lf 6509830161) (lf 6509830161)) (node (lf 7047028807) (lf 9150566950839874437184) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930661) (lf 134153237332028) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473695) (lf 8117477209723059650596) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 9002839863767970807850) (lf 1335429)) (node (lf 1315106070263537698) (lf 105563585773596) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 99740291233316286277107722) (lf 9298167929425630068808) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 1062960569982378058) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 8707908146763358076998) (lf 7453250302387237781643)) (node (lf 63225610002451) (lf 98967723868206) (lf 63225610002451) (lf 63225610002451)) (node (lf 2007189) (lf 1004411577682149384) (lf 2007189) (lf 2007189)) (node (lf 16712114405) (lf 6567806576947399835656) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161436819) (lf 3441023) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 16107044940) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1004411578487455764) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 801717703512834060) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 1008916278633300040) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 1008905279020564532) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1098969576328912934) (lf 16040911015) (lf 16040911015)) (node (lf 9482761497348356702400) (lf 1062930883168141332) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1122437) (lf 3391803) (lf 8560181060790966075442) (lf 1122437)) (node (lf 1035927981061849222) (lf 8043591149838238384156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153036) (lf 1080987063388209228) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507192107241) (lf 1062972122370768988) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246853) (lf 3514795) (lf 10537246853) (lf 10537246853)) (node (lf 1482805) (lf 12080218164) (lf 1482805) (lf 1482805)) (node (lf 991319) (lf 666609717040283660) (lf 991319) (lf 991319)) (node (lf 16712130803) (lf 828737102253850632) (lf 16712130803) (lf 16712130803))) (node (node (lf 450583) (lf 10469531676) (lf 450583) (lf 450583)) (node (lf 8120639543) (lf 136354072559706) (lf 8120639543) (lf 8120639543)) (node (lf 942181) (lf 1099000914557960212) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 8707854071681992327180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221207) (lf 9664299024) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 9298023804341949300790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835915977) (lf 1004418177570586674) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 747687702123823140) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 990893079265771576) (lf 13355835527)) (node (lf 1400997) (lf 8265006121918684200988) (lf 1400997) (lf 1400997)) (node (lf 15101190289) (lf 9298140915524447191126) (lf 15101190289) (lf 15101190289)) (node (lf 7986896979) (lf 7453115184498247565320) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 3260781) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 136351656640566) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407790235) (lf 909804096918732812) (lf 138003407790235) (lf 138003407790235)) (node (lf 8121131065) (lf 7748524298456525225992) (lf 8121131065) (lf 8121131065))) (node (node (lf 172041) (lf 1335372) (lf 172041) (lf 172041)) (node (lf 33539064487979) (lf 1008901980485681198) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925283) (lf 945846088077295652) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 6567806583544469602324) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 7600923328666862616592) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 963875879145537600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 1098983324787834936) (lf 15906726091) (lf 15906726091)) (node (lf 3277077) (lf 8560118002699601379364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138699) (lf 3408207) (lf 1044943972181000252) (lf 1138699)) (node (lf 11745452199) (lf 1134992876326453276) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 860264503768612872) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 8559955857719852957704) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 123158187999296) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718491165) (lf 738671709124853780) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056315) (lf 8707908112678497615880) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 98961147322420) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9297996781644673400884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 105014501015590) (lf 15906676901) (lf 15906676901)) (node (lf 8658034801) (lf 8560090972305744085012) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813469) (lf 1134986279256686608) (lf 15100813469) (lf 15100813469)) (node (lf 1646791) (lf 9298167925027583557696) (lf 1646791) (lf 1646791)) (node (lf 13429788191944845590604) (lf 1004413780866187334) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195173) (lf 8707854084876131860516) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 7453376411968333201450) (lf 1335435)) (node (lf 1026919682161262724) (lf 117658213859356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314768011) (lf 1008919572671742028) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 990907373118521426) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 3539291) (lf 8707908148962381332554) (lf 42333143965709)) (node (lf 102816619602099) (lf 109962840309806) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 945830694914506760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 7453250292487068925960) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836931262867980292) (lf 10939367491) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 119860592590926) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 945837291984273428) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 7453313345080875483148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86322065875085) (lf 1117024659922944112) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 9298086853637220974644) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 909820588183773226) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 8560199058696801173524) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3178813) (lf 8560199075189475590194) (lf 1220741)) (node (lf 10994520702000933650442) (lf 7084369465202851627036) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12322920488879339945998) (lf 1135039055815114828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177961) (lf 1062977070374420584) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 3228003) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 123157382692916) (lf 64325255864371) (lf 64325255864371)) (node (lf 991305) (lf 860278797688422412) (lf 991305) (lf 991305)) (node (lf 16577880279) (lf 8117396129536604045320) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 927831143905607708) (lf 5838921751) (lf 5838921751)) (node (lf 8120705081) (lf 138553498501216) (lf 8120705081) (lf 8120705081)) (node (lf 843811) (lf 1004396186398179364) (lf 843811) (lf 843811)) (node (lf 1153060609606910172) (lf 6567779561946705330196) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86441664369572614215221262) (lf 123154966773776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1876169) (lf 864793388137316410) (lf 1876169) (lf 1876169)) (node (lf 9150666052579048063176) (lf 1098983324385181746) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178765) (lf 6789203550022498926628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 8117477220718175928376) (lf 7305658333200028598407)) (node (lf 15906201741) (lf 7600959364060951412764) (lf 15906201741) (lf 15906201741)) (node (lf 123159128375440) (lf 9150666042126304673878) (lf 123159128375440) (lf 123159128375440)) (node (lf 111830139851395719213236274) (lf 8707493781512778776584) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1224988445433233416) (lf 3375473) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 12482871354) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029609626) (lf 1004418175020449804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 7748542312855034740744) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450144256008) (lf 14631067738) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 67623924949035) (lf 9150548926545760272430) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 1044940127917113380) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 7453250299084138692628) (lf 2056383) (lf 2056383))) (node (node (lf 270365) (lf 9150449830861283524624) (lf 270365) (lf 270365)) (node (lf 118210990497927) (lf 1116998268757835840) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 111057050353724) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 909817289648865316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885804043) (lf 3162451) (lf 1044950569250865212) (lf 2885804043)) (node (lf 1581231) (lf 8043744272225569259548) (lf 1581231) (lf 1581231)) (node (lf 16309248211) (lf 860268901815189512) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250681396) (lf 6272631650169745866760) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5570207763) (lf 3375481) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 13422395464) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105181121531399715726917660) (lf 1004393986301149204) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8255332411) (lf 6272559594774731063308) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 864791194952532022) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 8043645206227906461748) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 909832139229970470) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 7305739396888977145876) (lf 8657969217) (lf 8657969217))) (node (node (lf 1008911880453062800) (lf 8855401004873196158992) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512009) (lf 981894675969966152) (lf 13490512009) (lf 13490512009)) (node (lf 16175177957) (lf 1004423676470984774) (lf 16175177957) (lf 16175177957)) (node (lf 3326245) (lf 9003074047650059616292) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p32723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab2158c211056108c610682308957149425544a98a4a12a2253c525094d0c861d08320864b0e8419242b584220ad2157c211055d0ace10882b284ab083c12a44a38a4a128a252c525094914ce290853289c3148c27044dd8a46137226dc52309b5137e29184dea2eb15ec8ba51978416465a884c525221106ce10881b2a22b0e8488a51e78076435211ac59d04691fae3f581be905b240441651e5a1d60a6a8f1c24706dd47860b981a8a3bf1f6447c51dd80ba16741f540cf84221c2438182b48197033c0658020a3b7143429950b982f642e28ecc1650331475e2b585c4a3ab079445c81990fcf21443f351d38e120dc28e8c6170c2a156a8e7c33f066e2b1a8e5c0b5036139d68e58e750322064c7244e759cea063472d51cd8b2617028e5ce6d1ca6063c76651c980a200cc03551c78ea21d6439c51c582e202bc0d451c38f0a180439d51c18a4a1b0c1ee84a886e70e7c1b951bf806a014403548139086204a8decafb06662b5a8ddc17b06e946e60288236a36f166c2cb876ca36b091c1b8429b84120a6a8d9c70906e546c62e78207224d45063c29140876f1e241db51af919e1eee45587baa1df08342c98232902b43bc40a51ad817a09d21bac39f06e946ae1cf870906e946a60b981aea34f1dbc33b8728a34b2e148d051a38c4218742ad51a1840e01ec1224c0b897e302a8cfc4b7096212d460a4bb582ba055c7814b85a1ce1efa5b4cbb5170a2d9419f8b68970b0ccc19b8b84a33b1d643a786f2986f30c461f84e7186d466e3b88728a333081c0418244a32f15f4020821e910b15ec35147d991561f6210dc5690406221446e87fb04351f6e42187daa32b153c2a88714a32715242a587148f6316743d851918ad6164c8ae518f8ebe1d6c3ac822d0652074c13e518d873a1e540fe83b6901b1e2439f47cb83de1df428c860f073602f41aa88ad1166244c47387e9102a24443e588e5231609d407080e30c6218cc11d8587008a01ec01285cf0abe0914408880d115623f43d388bf100a003c2a2822902761ac40df874d02c21bdc1ba518b8c1e0e6c05e8272a3131dd41d651878a321df42954743816a02bc3a18055004145d610582f922e946162b28029223d44a62b29128a307159c2e7820700f6448c1219181a1ce1fd28bfd15d0f061db28bec5270a4a0faa8bdc6e10dd21db28bcc0830485207e481881ea2ef082c1799175807a087a8b9c11709050c461cc8310a28f0e548a3517180ae034c1f54235841a017413d8234a2df0c543d8516d8116108a8b5c17502e2108a8b4c84522cf244c40a5165915e458e48587e0a2c318cc8afd0ef10e9457638287030ab5456e1068234a2b3022c21247b1841a1ec28abc39d076d45562b686e70b81454e0dc80e0a2a31c1c285873ea29f059c265514d8c1e18ca8a5c08b084d452628c81f1228e14ac42688b5916e22d28a3c1f107614516380816d06c5450e1cf8711228318543b6513f8a42143c299513d8a460e7c389876ca27700fc1e251398b6e1baa89bc6930e7906ce3378117056106c60d881c10365449e2a291270bed44d62b1821aa267162c02483d4a2630864897c0690fee1ede48287b68deb1c243b646f18dea1d44378512d91aa1fe2895c71d086217da894c71f0bed449e46989031175449638e8682842f080c10b5123840600b410e51218b9a17d288fc203223b0b6c10e511b8b9e17d246ac8fd11a9446616d91178e3e1a0a3d2c7a511ee1a0a88ac6c702920c92889c0f300dd44463138460a21f110c1f3485f90be240c3fa510d81fe047a885c56905be0872884c6c70292129a883c3bd0ca603fc23b47d7823e1fec46e87d6a20b06fc44c890b0fd5440e42f89030f7d440636e86e30ed943fe01d83c480eb1c1c26e407380ea004403950fda1e604ba87dc5cd085617da87cc5e3012a109287bcf9905ea3df287ac71106e143ce086810b03b543ae40f890311e1436e2d78801a1d62002858c3f708860f142a484249013149c311844c8e87067c0d180af03b6042c40447418e821d3c3a14809841a02e4010819f034642c23d6c7ad1011216e455885a9017436c40550f18e9a18cc48890ef9226237a429c90310bd1e6e3cd8852a1db214c875c903118d43a60cb84390fc621be473886ea1cf240c40550e58f4a2212464c58507a51e7e3cf88c8a1c70fdc79748558f3e2152870c7a91021437e2fb90dd90be436e48188d2a1b30fdc1e250d78ee218ca401c905100543562b784010789219e32485c28f531ea443350d38afa15bc78850d1920620023d1c8d50f4623d434148219042433e47e880ca19b161c2d750cb81ca432645990c791ce1f2a862c143028e0082861c14502820082860c70702ea137285fc0bd01c51ec602e8236875f0e541d747af8c1e1df428d80bd03de14ac45688b30f621ebc44b87cb11ca132c070842f0c6142f6174810f05612ed619e8339065e2ed285dc1c3039606ba85bcc39096230aa85ac17102ea109a859c1c5039a06ba10cc20304313cb685a90b721653c5e78b8f0d05923cb285bd0b71fd20aec81850b98eae1d3c1268374a16b42d416882b9059a3f3a85bc2bf05aa3f02859d0b3216b42d416282db1f7d42d67ed82c1204d42ce7e8902505924172858c05903b542be85790b1004a00a477e50b1a15e398c0168e48a15f009c015802f1c95) (ReplayFast.packedGroup 6 0x49ac20b52b78fb2204295ac47922114ace3d38810a5631c44957c24f06e94ab62cc83e8a55705d428281aea5531e1c8fd52a7a41a451a952c3af03364a8e3f2884ca54302fc070529f8be2497294ec03d043d4a6e11582a900414a6612391aa86cb05941b2529782de05c4010436587060d9294ac64b227d4a4e0ba81aea523431c3f4528f84420c9a946c89910ed4a2e46f8630a5131e54299528782de048c0d65285813249723d7c16d0e021eba941c7510eb21cfa940c7c511b549fe3c387090e7d49f63ba837d247149ee3009150a4f31afc3b65277881649d6309843ea4e719a43b652718c2609ca937c5af24db1e7c3fb526b8f521fb2934c05300d9499e2f08254a4cb1c441ba52638e0e140c39f52618a1a1cfa92fc1fd122b1e1c48a525d817a183c8a752258712489292dc0bd01c149661468310a4af13d43b9852aa45b0e2491652558476462a1b2c6fd06c9494e3ba9251875e1cac927c8ef108d493603380e2a49707c48de51ed8efa47b48f552378efe48da924c1b92471491e8b387c6a48b1c0420584caa4870314220522d83c648b2920c71309c117fe1108312816717fc2ad40ad816602b4010523f88f21382903c60d240d48f605e9238a47700e405c5239875e48340705237a42648d68ff8630a43317c43b884f702ce1bec205872b2432132a919d1630fd548c639587e78fce243a917c16d0e020d928f8c19b23e20382916c4f5237948ae0b684caa45301448ad5227a3da14aa8a9d153033548963ba83aea44705d426f52218c1a10fa90fc59d07d148760b384ef24371bec26552199086243290bd12d0bed45960f29164a42b05fc38984de8c6b1d84254462f8c6a1d14317521383c648463bf83aea41f1cac3a38630a41b1f3442650c18a4a11e4860520b8f020eba904c035043d45968f59165033546f63c091bca40f02fc21f520591ca18ca901c19b22ca14aa900c70709bd47fe42788eaa3fb07ec29951fb83f624528fcc1f70a6547de295914d916a23a28a4d14d2292038a8fac0f300e547ce3098274a3e3431c3f151ef823e002c05351ed8e5623bc45751e3a3d6432407151dba36a0eb28dec3af236b213445a852aa35b15c410f5191809a013c0ed51898ad61702865d0cb23d545e60df88c2a29f038431891498f9e23aa8a0c01900d544e61ec84a8a26f1bec47e5135817e038a898c1490d8e442423d8329022e0aca895c83d1171449608b866f0565447e39485650e551f2e1cf87ca8e8700e43a147af89ca1eba10dc2d5043544660149130a2171594892491d8ad2446248dc565225524661ca9148922f0e7c8f149158a42476a489c705228124461cd91ac92170e8c8da4909a39e46f2482c20d2321240e1ca9188920317448bc48fd8a36453a464c3b9119123de017910a91cf15a488f48b7840644d2455c6b9227122763c19136842b080c10a43b1872a0ec2139c39b04e509061038240848b081c1224243840e090a20cc3bb083121460f690be8a57146429543cf87720f3a1eac3b907a90c4e1cc8312845308141144227840a089a13ac39b04e909c61cd8270882b0eec20a430f87320c3a11fc207047d0876101821c853b082414e43ad872a0eb21d5c39507550ea61ca83a888eb0ef423a43d187720f421e9c3b907a50f5e1dc83d688e30ef42384473877a11ca265c51b099510fe28f843e8fa721443e9484f90a2213a41ec851107920ce4288832903b214440e47cf90a21f3a0dfc8b7037d042645b81088fcb22dc3f24871916e21c243dc8b710f5210e45b889c8f9b22dc3e6400f9086003a3ffc8430ffd1f1642187c48f7b210c3de4825908620923d3c8ab0f4d229e45588a68f8722ac3e148879156221a025c8e70095239647388e490f3239c43c481991ce206232fc9010cbd20a648088289117240444547ab92161eaa477c90b12112266485889890db242c4364837921620da45fc913117d1ece48987b2912f244c44b4875922621d241ac913106920ae489882a91bb237447b48a591ba2292449c8dd1125210646e8840914723f4451486391fa218a3e0c8fd0f81223e482888e8fe3240c3f8479992061e6243fc90310fd1d3648c874c91db24743a648c5922a1d32461c91b0e99230648b874c917f24443a6465f91da197a45ec8ef0cbd15164608544917722fc2a247f3917a15123f8c8bb0a891fbe46285448fdb230c2a241bf8fe206fa3f4c7ef037d1f4e3f981be8fa31fb40df47b38fd206fa084c7d302111eae3e8810880971ecc025400f8f56003a3d3c7a7001d1e863d0800e8f3b1e7400747998f32003a3f0c1e50a3214ac457890b0fc205940cc89090dfa1ca44568913106a0b2c1b1511d8406159488e4363872e0d8a1b2c39706c9132628d84c8893f147424f443d8a3e10f2220c51f0881104e1dd8412882f0eec20b44118776104223bc3bd08ed474e1cf91d280eb148c03a43b7873a0eda8dcc20d237146ce1cf91b2a2df16748b751eb83de461a8a3c781228d46662e89198a2e719bc8b951e98ace448a89fc1f7227d45161cb9144a2670ee489950f5873e43d2860c50b218109f61d1827c843f082c10f444d8a4e113226cc52309b142f610890bc86470e84191432787420c9a194c3a106510dde1cf837686e30e7c1b8436f873e0dba11bc20d046d08ce10682328473083411c42ad8422)) (q (ReplayFast.packedGroup 6 0x2654017821d0ffa0e0c0604b4d85f234e40548d8f0ac60aec15b8995005e08743fd88dd0ffa1f6408d8673080a0c0c9b38d85221a063448e8cbf04ca36424cac0a9057633ec4ca82f71b1e2d346ca840505d235bc6bb82f91a72158c15b8bb71ad60d5c9ae8265197e00b499d4bb7880a0be469c82bb056e096412d8cbf1b2247a438f87fb11ba19f25a6c2bb05ee1b4c6ca499587420e746b991cf1afe0aec4ca82f11ade35dc1ce8357169a1a5457e8383142e35ac0e381cf04b2124c0d74b4d873a2bea4cac0a91b1e35cc3ab8765073a365437686d515f502a6054936d05f234e4017811b05760adc9af85370ad236544ca811f0faa21fc2488bb70d3e2d325dbc1c7039e06b25a6cd8b0eae071c1ce8a5b091614cc6c28a5709ce11da4cac2f91a724d7c2b48d95268e02a21c9c1911aed03063ec82bb056e0be469c802f26da047c0ef820318ea0e7c1c983a107460e7434c869f17f226545e28bb7169a467c0b28137106206fc06180c10f4d4d7e9af8d9505f234e415d82b7015200bc10e87fd0fb24db408f93479aee06449a344058caa10146b7536d81fe03f46c293671add4d7e17c8d3905760adc054802f043a1fec46e935f26da35bc32a82bb056e0e841ce86810d960d429b6c2f91a720aec15b80a9005e08743fd88dd0fea21fc20293671b0a03fc9b5c68126d312dc23a5367873e0e849b2c1170cde0ad29b1c5d70c094d8601b83c4a6bf0be415d86730152046c1824405873e0e843268653056a045c6c240a999f60be469c82bb056e0e7c1d080a91ade0ba4178810f1ae6365415a85690c9a4d7c202821d0ff6237436b8680880b0be469c802300521014645535f815235bc1cf83a1021e0ad432682f91a720aec1788d950ad235dc15b8d910e3e4d7c3d287faa6bf0be469c8d950ad20aec15b8216a6bb36446bb875f073e1d5c1ce8d950e761c7c5e2535b91aa17ca420ca2f014902a699c80a8880b15ac20283c48007000c002824510420a721c6c7170c0902a617c8d39191600a46bb82bb056e02a412c82651ad636441ab8567043a1fec420935b071902a66458cbf015235fe1cf839d15b502a617c8d39005235dc1ab8d6b266e035c054825b1b2102a617c8d3905760adc2b391e91afe1ff43fc87c311aa4d7405483830bed4d7621884931b154d6e38f84971b294cde1d1839d266d207640e88ec85f3098417c8cfb197e071c0e7826304ae35dc0d48d6b031a4d6c6bb8d9105761d7c1cf8757073a290c1ab8d6f05de365439d871f14b54d6e6bb82bb0ebe0e7c3ab8a1506ae0df46b78a2905de1cea17cc2bb0ebe0e7c3ab82f905da36546b78d7704c6095c6c8873b1ad61c7c1ab8aea96ef0dec5bb535980f6029a6bfc39f0746172c2e68255012a35fa9abc35726ab173c8d04a2f8f821fe2516ca2f145a0df451e53538da62b0a9a8c6cb06994d3e1f98585269b011c1ea534b8eae1d9437953498b220fa2997c65d265b041c23a42bb87424cbc15d8d6f265a2aba9a2c8dd0ff50aee8cb8d3907420e7415d932f268a35da9a3c4911b154d161d0839d16ca0e7c5b1875f0eae071c0e7835706fa0dec6b58b6b1456096c12c873f092606a29a1d33306954d0601b90d4a65f0e841ce8349265d4cfe32a8680a67b15a432a933b8d0223ec3ff821ca6730e8c1ce80f3266f1924145532fa65e0e746b9933586662aca999c7570eca1baa997c75707421d941ce932d1ade4ccc69c93351b2a0b2c15f8cfb1ae645dc997834aa6674cb46b783a1073a0aee15d9332a66b4cb46b783a1073a45d467d82bd26670d246b95331806a15ec10f532d873e0e84996532f8ae21baa996c2af055a4b2c2a58667002a33ec10f8d9505be34e2995c3a10746014411853298c1e18c2993c3970dfa22fa992c82b10894c8e3bf923983da48e2939c66d24e54c8637e872aa63f00bc10a531d8af243fa98dc68b0d36468a98cc5d90c0949d60629274a62f43942a253158be210e2989c17f0e261372988c7830d261bba987c78d0ddd4c36287930b8f1a47e2984d20d07614c1e0b293058dfa0d8a981c6c506514c063b984e70a5504fe35a813f06254bfe4168838a5fb13dc91852fb8ffe1fba918c38324614be625e84b118c54bde3068630a5eb23943f1519f866e04dc3568312a0e3467c83886d72159467e36986d920e5302e8cf8c0b18b54bbe25d92eea5e7169c5a252f1829212aa977c4b1097a3032976c16f03514bae25e90b6951b13c427984e515194ba6201803700e14b9e23c84a2a5cb04ac0d44bb9826e04e45dc52e383d20e1c3ba833907594b861cf817303b54b7e0b98374a57f04fc95f52dd856e4b2c796520b83e2482a945c1e10ee2027c94f45c9917e4a2a2e3c5c70a8e17228a9c1e10f9a1f948a950c9a192038244dc173253121be437889aa5b704fc35a81bf10620c42948d29101c14b6623c84a6a5af15cc35152d5808a08a2969c11d03be066292bc1e524ad4b4637d872aa59f4b3c54784f718714b3e27a84f114e94b36019806ca28b0a3c8a252c7827e4b1a965c10f05594b260a484a8a58f14741cb86b5051e4b16188883311d92d6e05f80bd16b5489e3b99226a58712c462a52c182e606b295fc6b506214af600d812e90fb1f4c43e52bb8fce066a918c1650dfa48c40cd47e189ea1f8295cc79f0fe549ae220843f0b0a) (ReplayFast.packedGroup 6 0x3fc734404b8ad2004400a8023007e010401b83c30782399432985d70bc608743fd88dd0d021a0c3b782030b960ef43fa87f110fe153c23b84750a36126c37d83e9104a012c24e8e9c80971acc101807b23061e641cd8611027a030c11283cd00961d32412cea31db601ec1e687988473004400a8023007e010401b83c3078239942f185d70a9e172c32983bd1cc63a3473f8e8101fe1594103807b1176090c1358ee708ea22248728825001e151414d8225060e08e473e4ee78936127477348bb8a9e172c1de8811219e221c3d388bb08ea126c1e68ee69ccb39949e3d3c705920b2c73153c79cd20b7c7404e65856e178c2eb85550a9e194c1de82b305620d541cf8e651cc63a3473f80ff05ae081c03d93551d06204418a88870f4e39f423a804909363b9e1f48e869ccb178c2ef85db0bae153c2e5820305be15a416a8c831cf2399c7359355062a433c73288bb0b0e4f1c73b4e95806e010401f80231cf63a3c07f8e951df6159c9fc4e95806e3a5477380411d1e00fc73d80ff0046004c2eb842709864fec43f84770a6e4fe29fdc03700823a3c01f8e7b01fe008c9ff93fa9d2b00dc01f8e7b01fe010474783c100460044a0094031df23a549fdc7d5023e063476953c7a2f6171274ac07d040603fc1de887f0f323a549fd8537278d50162a08476a80703fc2b193f8a3af18fc302854f0baa174c8bd91d6a80300dc01f8e7b00824ffc74753c788ea126c24e93c6a7ff0b6476953fd91aa35fa9fdc0ff27f34f9c7694e958b26164474a80491db94fde2c883e68faf1f5c8f453f5a21a11dc43f87d4a7e70fa473753f1910e208a9f7d26f08e14fb616e818d22194fae38384d8a7d3154411b53e785b206349f2c7d704394f8e2eb8424a7c319ec9efc5f10b514f762f18426a7b749b410c4d7f8b9a10bc20a93d91afe17d29ecc07d085e02929ebc3bd020a01e43cc53d5856e1a0220ac07d0b9a10529e9c58507e6011c1e953d185ba445c0c688f90fb244329e7c315046d4f36384873aa797161c96a53c98b0a0fcc2d7480388ae0f9a3cec8030f394f1e1f48edca7874f0c1e753c591924f0e9378472882b10bc20a53c1862a0ac234ec7590ea21a7439d52f18d8e4bc29dfc5490a8e110c1f380190849437e03e85cd085e437c20a53bd849a05ec1b753b5820e0b0414e93b504392a3e25f8a8ea7771e0429553b98ad219549dbc21d05364ed640f87f4a76748943d98844a763078c95253af820e197423b53ad9b1e230a9d5c00b05394ea65e48bcb09d2292a9d3c8dd11ad1fbe14e88250fdd2d9640f883e96c71dec1d84a2b873e0e841ce8b6316ca0dec51553a5817a49f60f6927ca7471e643ea53a1a1a2089a9cfc7ff11ed35de0188d76a73b005400e80b8a737147423a5399873e0e8433382eb055d445e3299116a72f17c48a753958daa1a029c9c015003a4e4607880b8a71f173c48d538d898a105a9c5c7ff042d44b689685f4a7130e8c1ce828aa70f1b642d753858b0a16b29c1c3a1073a0d429c0c67305fd1e963d28858813b02743cc537f905a1f429bec54f0c094dee3cf85aaa6f30e7c1d09377821e0ad240ad329102a24429bac6990dd94cd699a8aaea6e715543515371a4da16aa9b7c5ed0fe14db603d80a4a65b10ec464532b8bc6025412a4cfb80520b2445b40a9815233ec1d183a10a8e08ca975c7f10fea085a95cd2b90b5d373693685ac9b8f173c3f84d859b0a4bac6134db180220f126c8c5d10829361624d84b7216d342e2a7842499f702a467d839f0eae0e843b283a3073a36141e283ed2656100411882331b16010c00d85510afe1bcc15a89091b62371c6478d0b1b9a364432e932c9a1712340ab8d0aa65b0f5442c90e502ae342c246932d1b994d7e25e8c50a6bb15841658d38a68f0f5498fc47524df439442c51cf8ac649bc45b519f8ac216bc46688dd0cf613c42758c669b2b12c46334d919b8e12746e64a09896e12f44fe4a01940212c45044d8b8eae0e843b2839d1b15363e28f80c5037d362e1a883490d321baa6c2c3a1074600441184d7f8876035c8884d398caa030267dc3a1074632fe2ce805d0471322e64586d90dae3902645cdd10da6375a5dbc5bd0dd50aee2eb914a815302a467d82bb1b1e10162b782f9880244ea15dc2f91a72158c5db87fb11ba02a467d82bb056e125c6ca840501812ede17c8d39176e32fc01680a919f600fc15d82b721aa22dc6c74bb781e202a467d84971b2a101417c8d3923ce363c2b182bb056e1b4c34088fb0ffe00fc5db80291916100c0958d7780da35ce00c80b8976f0be469c8563176d35be324845c9ad701f43fe87c3014d31d62c283ce890f020c2e88416872701f405340a9a6da31d43fd88dd05760adc17c8d39005e1ff43ec811f1ad602a41c98d94815302a415d82b7080a1a0c1c48d7687270be469c802f26da0aec15b83931b1631d43fe87d9023e1fd440f80a902b235cc1758d771ade0dec14e865d090e36126b5c2f91a720e4c6c58569092236521c9d36d05f234e401782bb056e31d41c987fc98eb0be469c82bb056e4c7a5dbc2bb056e08721c9c7d907252d362bc8995806e100c1e240a9815235da1c9c393023d03063698680815335fc17c8d390152363c2b182bb056e2654017821d0ffa1f649b6811f169a365417c8d390152363c2b182bb056e))) (q (q (ReplayFast.packedGroup 6 0x153c1de917d1b3a1614a0387f50fe2194c24b8daea80f00b46ed540198fa11aa6e6cdcd04314fee087812ea68f041c14e51238b0e01141134ddb8ac60862237ce0523ba364a235c46b092611ba6a9c2631aa536c6079845e9a77161c2c28a759a7647746a7446f88d6346c2378b4d0eaa1d8c2488d370dd61b4c2428c47093a3482237cd1b08d62d3468b8a7508de34bc2ba83f70a4a149c6d883e488df149c29291dd19fe4e346418045004a1214690820500fa0eec619855f0b9a11bc3fa8219253a33e2237c79908de1fc253acb4d0eaa148429287630a46124469b86eb0da64fea235c09903920744891846b1a4a346c0d58a749867149429385870b0a33fc8ee8d1694eb10b469b8b4d0eaa14843b186eb0da630cc53a84e9187130361fa83ef19064e3468b446ba24611ac6068ddb085a5002704c5210a4a42da619c5231865376e2359123181a10b42468b4d0da614842918e2f098a30bc2928523095e309262dc6d30db2376a606cb4d1c3a316c3698c0c98b71d543b186ea981b2d342468e0d18b630341fa83ef19364e346fb4c0d8a42149460a84b11819316e29085250a460fdc6fb849d18aa316c2728c2a90fb149429385870b0a360c8ee8df6831721f421f40a38316036c3dc80a29b3314942938d9923ba38226cac10f056511ae8918b4d1c2238ec03e934708d5363606b862708c511ae5a68e3b0ac21d543b1848d1c421bac369846b07ea0fbc653938d1bfd11aea0183bb0a4214942918527188e12746ff91dd271a36346538205008a16bc463879908d63652623c5250a46149c62a8c47081630aa9a3d403000200140128ca7091a4e347108dff0ca612741f79346a807149429385870b0a4ffe6c691dd1bfd448e24b8d1b0916349404c81c903a206ac21685231a421314688819314dd39be2b1912285e3199c08782f1056538fe0c980a69c67148c293916c9a571e6c43f847508e614ec20583ce99d3455c7374cab806203b40354b4d99d2125c6958157169a32aa3dcc7b900d1389e024858b07a538563299205221933a69ff85210a46149ca038ce922da38547138e3f085638cca018cab01da100c22f4e278a4e4ffc291940719d245b470a8575132a389c6555407a8123854217842d1c7e38cc2ba8995280d5026291852718fa108471f8549086226547199407a80632aa9fec0f108bd389e9fe8e271c66500e24994029c4f1314713848d2807055c69553ffa802148429293fea8031d5429085250ec61bac85b53ff896e12f461353fd8eaa148429287630a461bac9af93fb9b2a31529afc5210a4a148c25b935ea7f3014c8be53f38b9a10ac2628410a71b1494293938ca73f2e5c51984e917294e3602983fb07c94dae29285230a4e108c210801d0aaa120a9b4c5230a4e02542f18428a54b199c159529d808215f486c5271a49e1c9a928c5250a4645ca924c69306a5487e34f873ca40b477c3415183818a49c276ac5250a4630942738c2c8f833b5429547b98f821ee2867c77f0c1a07b4773ce9507613b568a686328f4302943e087a09d3b1dfc1d54e95a40a212a73fc4b309722caa088c5250a4619343298cdf0222120a2bbc57725392e8625b8ba09cfb149429180f701fe03f466f8cc90cde120a737c3251211399614283529cc70c1c14d4cc199aa47746604c7d8a46149c504c5d7084114463c3851123f1280627b809f03c21dc41c49249254922ee389817f06e920de3ba86fb24a1209602e921e8deb1e2c37942258f0a1bd2025c04b006e010401f8e631d2a089416e8e84847328245004225844a23e40208037007e398c07f865300463a149f687d510fe11d411c849d1d0e164474586a98ac20302112c041006e00fc73180230fb21aa2025c2251d2a15a402582df0406194c47b87fd0ff62374340838d910e4da209ec049044d012e01f80370096089474a85690ca60f041e18023002208643fa87fb0fee21fc46e879f08ea126c24e8e6f07d215fc2c8813d1cee39e436985ab0cf6189c1c646b38b264f3a112c03f006e012c07f8e950d6600fc01b80ff0ad2194c1e18023043a15a43fd88dd0d061a0438b813d1cf2181436986411ced04f648e8e6c80973a5432983c1078600dc020803f0046153c02580ff1cc615a409e87fb11ba1acc34086cb0da6171473b413d8ad22092025ce950096194c1e08037008200fc0118011027a398c73882030ad201f411287f5104b0874359c2db1cd908962a785cb077a21fc3f8879908ea126c1e693f2827b3a5401b8041027a0894359939f0d6615a416f8653111223ec9b546b3808200dc2a78653004608e444487db0d534fb4742461180fa10b49c64239878200dc02080111dce11d2112c203040e3a342ec8e7e827b00dc02080230aca4f4409e82031d0904f62b285cb0ca60ef409e87f1004615949e8804b0a9e194c1e08037008200441de885310fe11d424d83e9044a1e641e68e871daa159447b87fd0ff21f0c9fe422580fa3b2209ec0230aca4f4401b80410fea23dc742404b806e010401f80230bae012c7318e8d0aca4f44742404b827a0a340088015004600fc020803707860f0473285e30bae172c32983bd040615a4025821d01fe04143fa87fb190231f473c8e6721ce1fc446e891d2306468434186810c221bf43b786a9118a20dc1b1413d806e00fc11c804b020e) (ReplayFast.packedGroup 6 0x8743fa90e7103e090c2a080ea857735f40288caa80d735f42d082ba800716842bf85870b0a000c1ad93f91afa01ac15dc46b181a345c088406b8b0e1614001835b00d60adc2bf8d7d057634ec90493310a96366416b82cb020a30cc54542bb858e0b4c54582bb0209000e2c2858700060574082400382ae000a619cd7d08df0c54158801b279d000e1fa85850b0e1684606800308de125c6cc446f8b4223d469d802908de303429a853b0da608643fd88dd18b635b2545c5250a4e32f229ec2f5232d03ae18383151b6a03f414d406b8a7a16142c3857f00d6055c075835b10fb4e346be82bb80a24f3a035c5870b0a30cc2c187630b421d5403586eb1b321b4c15d875d0a4611ac60681110256124c71994030e7a21f42628e09151613dc6354c338a4a148c2d09173198203ae2c2858700d6366436985350a761a04478881f0afe055c1ad938d1afa36d48dc80fd1cc501ae2c2858700d6122c2c1406b8a7a16142c385350a7615fc2d0857900d603ac69d8d1b01fe00bc0ab835b271a35f48dc8307062a4edc6da40eb8082087a035c53d0b0a161c29a82f505ee34ec61980ff005e055c1ad938d006e35f46ee805127ce01ac07581108a7b161c2c28cfb0b0604142d08c8d11ea34ec606846b022214d429d8e3310fa125c6cc853d11e223ec43f87ff043a001423b84c51adb124ca014cfb8b423234660c48d181932f66da91dd1ae132362c2858718e7056408245838a4a149c6c491dd1bf514fe2bd82ef241114f629a853b2729145e2bf91b886b714942938c9723ba323215dc6730eaa1d8c2d086eb26a5041629285271b9647746ba4003820a346c60688f508d62d34291857f0a7e14f42c385851a76366408882bb10fa000c6be8d7122fa010c0298c8d005233ec3fa825f1ada020c3cc8107091a3622001cb4d0a4a149c8ee825f0b0a36d41648523057621f429d85391b3a020c6ee8357048a000c87387f511cd04462928527198104162358b4d0a4a149c08885870b0a33045a681110b0e346c2c28d990b06160429d853d0afe14e465e8c0d0a460aec43e825f0ac6080c17492510eba074428b837525960c546398d891afa35b46bc917d01060b6c0218053191a085c01487f50ffa1fec3d390e70f76237408081052332090c034835b017a079c3e988ed0d9e1a02088cb4d197a158c60682e9021e494468d846b0a4604446798e2f00720aec70e812f034e38ec262825f24a238bc1de82030eba07446d783750ba20acc32687f10fda1fd44438219000a11da088c2651a3630342358b4d0eaa148429287630a46369408886eb0da6467c85b4cbd91ea11ac1328cbc9a7714942938d3a9b4b3034235849319c534863de885c974312f45d04c55893a315268dc4971819345e07591c89a07148429386471a11333e2ba90fe981b11ac65c8c0d04ca34ba606c46b197234845a68c0d11ea33e41018d031a2e34dc6678b4d1866158c1dd87f30f3e11ac65c80f1169a23d467c85631866148429384630da6189c2d44d178af2345a214c5230a4e022c2144d038b9a173c68d93691a05345e6d5846b197200ec2488d251c66346c21584c50a4a148c1e28c25093a0fdc68b4d219c66346a684c0f108c5333e29285230ca6195469091731a1123d613088f508d6124c65c4cc983de432a662c2070abe371a47ac75d0eaa098c39f826308d623d41308ce319da1c8c66748f591ea11ac01e875d0a4207240e8852304c2095c6718375198a06bc66793a906ae332469fc10f05da0acc2a5821e91eb11ac1308cb88fdf041c32e87ee88d711ac63e82f111ea33e46d2846b169a1d743aa87631a7e34dc37586d31b6e349439c84310e3a31026dbcd370da64da468185cf040e30cc2af84851a420ef432987f111e24f548cb4d3f892223d469f8dab8916348269fcda511ea34942188099039207440d582f119f215ec02085210a4a148c1e283f71a2e12746128c2709d229b247acda505e211ac9b48b4d11ea34fc2498d5d091a35646d584971ad136ae2af86d30ca64e3c9d38c5a91eb369447a846a9b5317a42d44c5b8e3a19ea47acb4d0eaa1d8c2be849709261bac47a8e3b086238248bb8c5a91eb1d8c24b87550dd61d74249873926d22d3447a8da908621c743698c4091eb1d743aa849709261ce42469369169a465c2e782070abe02643ae81c903a20adc17682f325ca0dd462d8dab077a194c34088f111ea1fc446a891b280536ae29085231bc638846db871f06ae4ea26d2c46b1a5e0bc46b2809926d2124c71b8dab0eba1d5429081c903a2148c8ba91971c8e1ce417683751bda06bc6dd83570e424ea267fc6530d010bc62358b4d2802369467f8d2f08de0bc49b58e2a88df149429385870b0a11ba178d4090ac6080c291852705e2172c2105409805a158c6e6c7f50431363600e812e85e30ef487387f12342197432983551b760bc47234cff88d62d346c68c33005a158c29085230a4e108c21080190a9e33fc313828908be0fb46e64cff8a42149c231845d01ae03cc14083ed22b6320c67f9407808a44626c6cda508d600b45a6856326d6501c6ed85cf0a42149c3fe87f90f8623549b68d8d0be9501e2e7802d0ac6080c2188497092638eca018e210ca60ef497dd2fb1bb5369623593691a064da45a685630406148c293936b084610846d280190b96)) (q (ReplayFast.packedGroup 6 0x510e0f18385075950ce2a885550c49469e28f8e150e0250ca3f3c1990fce469aa02c3391585363e0b28d8e96cb1a7ca02438f96ca0e3aa20c325064605148ad543f839601d2a1ec48b09451fbe10487eea8770f642515439807204baa1bc29f06e550d699386fd0706241c394543391322312a18c58d0b8150be2c685bea85b00a489782ba9a2f187c68b542b854e0dca23fc47f1b3119be108866f0ab550a602d8328a84f1c040b684c8a84b159c10c5423a18a12a223dc47b0945508623d9108a83f03540ed51db83e20e148ed4c39980212fc61c541d9c2a4a3470e541b8df6059c39494198fce0662340c0ff0d0146d63c081e909e246d497154178a16488aa0ac29f2229504e0a483289ae335c46ba83f31d1d50463a987610dd5503625b89baa3ab47542954acf826e04e45674f4583d6079c4df4d719ae23d14a068ffca81f12c45975369808e4d3c69080689d1f4da4747540d85960b7c7e5540b853e0c0aa04c1c109b95016289873ca8070a7c8d981cb0651500609b8da4a3b713cc8ed4f459ae23d226bacd751e894fe64168312a7db16148e753e7a1e6052a5e9c4bb097a2f4a9f2c3d90c494f56391871f20dd1c6638c88bea7a33bdc771842f1cb94f1e2c583d6a77300a415d83f3008e44ba9dbc149064d4e869d087f4a76b006c036535ba6b61fe209ec58b02794ea644c8846a72b00b49b68a2f04314aee0b392bb25a14da610993c71cf60b1c75a535f90be105a998c02f04311f863b987e098bf31b42588c5ea62f016411b4fed95f20ccc56a4f459fda3d141658fc2a60f449419452fb823a2862975cb41096e2cb2972c47d00414b6e02e915aa537016494d4801900216b2747d3c71d1d48a63ad875324512eee09c813717754b2e009801900e14b26356813722f14aae403885b22654a6e18d8236a51310bc21f527786aa0902922cf3b1e0e0b2c78c523d821e0ac2914c50d0e71489617481a8a41307cc0d451ed888a45628f2c65501fa0a728e4c0fd053546fe2a58547062a4f3c00d82b48e8708343a147ef877a1fba8dec65d27691f5e01687d6a33f147496d518184224a6a71fc07b1c7d316e2b28c5aa22f0b7488b50cb85924ee285bc56527a1205630788149cc707b491e47e187021f826c1c58d1b0533ee0f78cfa9c6700b410c4583805e160a178c2cb05e108961cf82249c5f00ac9f64d8f8736363a70ec0c524ed38560b692449c1307b492d4dfb83de46f26f6c383260d378e0f192249bbb07dc9554901840e240247bc20311ed372e08d88f49b8f01ec6ddc5cf0485133626684269b6f1b1c9644db58b1a163c3b64daf8ade43fa6d5c4f523d9369635683109b3b091c45d4d9982ea13726c9c05b07c936260e581c30355360e2e9856b0ab535f62ca83e680af015c0ed443d817e10f26bcc343046535d66ba82c9058e3e726bacf6f05be40e26b8cd71209a0b7c7bb4d7185920b1c7d94d6da4e60aca6a7c5270192076a69dc20d0b3a4572171c28f05c5345e30d855a99f702f486491ea92331e0448c4cbd817e18342204cab83fa4a22646c7830dd531ce0fa9156988f1a643784a75805e0b7c70a440d8f361fc420693d28537195414d40338b4200cc2bc8491092e31ca019c033188e148429281c903a2148c2718c8d093a125c0d58a6d14ea309c2768c5094eb14942918a7494db1484292852314da29fc2728a80991b311c24585790b42337c646846a988f16842bc848b0066125c6238c0d191b26540ab8ca0988f15e4248849718e63034719849d132a311c0ab8c9a988f14842928523098a314461284f126be315c3498c4698e730344ca8157194d31ae43f8474986712749974a8b85d60ac253ac4f309d2309243ec6670d451a0601793e48b070b4c10e457b8af60bd410f453f898a5014308442989161baa1add31708e90bc607e865523ca4d72088c20311ee4604480406b90b61ff2019c06b022200cc1ad85a104bf055c47a41118a4a149c53a406b8b42097c606806b091a160a035c5a104be11ac088803306b600a42b1820300060ef41788d990ca614fc97d85cb085201ac6fb453f84be168423581110a4a149c8ee826505e2366432983bd0b42097c235811100660d6c01485630406000c6c992fb0b9617342148d8285e3097c2d08d1a857700a46ed425f8066055c1ad41058052030646887ff1bb500ce9c68ddd271a03046a7803305760442060d38d1afa03cc8df4033806615442d0856305e20304075c02f27cd0306292852301ee03fc241858280d717442e68d9d04be3812019c7550ec616849fc8d7d041a01440358a8b24a221f42c181050066353c47a8035237248a4135853f1b321bb416b86d50ca62b0c15082a30ac21a04478857d21ce00842ad80770492172c1218d9c806701ac545887d020a4fe401982cd1bb900ce0358a8b0ac6080c9288583077a4fe400185a10066367407581111c6637dc2e880c1181a125c6cc865325d503ae0358a8b10fa04142d0815905e100ce0358a8b27f235f4028820d0b4203042358c0d022200cc0878089004103060358a8b10fa31ca035d3f91afa01440eb8763051a01ac192823680d74fe46be91b9245201ac6198d4f01d6366416580eb1b32158406040eb85ea4cc2060cd7d0caa03ac40f88f1018130ce035802f058e158c1358d7d0576044413b8d9d00f6) (q (ReplayFast.packedGroup 6 0x4f7604a93dcaa7b0174a9e45b98b7216d42ad553f80ce26c2a9ec59d07cd54ee36184a89d1f3a3c1f88d74a67749cc15746bf8ad24cea335c4f709d628da255c6bf0eda19ac25553f18aea0f12331c6630cc21db214dc655020e0a6c9f88474aa73048c09480ca824f048409380caa3e703148f955378ad616faa9ac6b90d6e156aa45c5fd291554ce3c7834718e54c260f69308aa631aec375552f8b7a1bd2a96d3d922061052984d30901c554ae2db85bb22b949a63c1873887ff0ffc9345529803e109aa93c6871919549635d84a8aa470f8ca3595218b321db2a8fcdb50b7d5476306860f16a1546e3c68532aa33169c5605517841a09f2a8ac1ed2955544e0f683ae903b147c1cd8613103a09d2a88d30901c1543e30694aaaa1b18341d5550b8bbe1082a84c74f0eb21bbaa83c5130e81521ea439114a60f05246db910925b64c1aa82c6cb069d540e34f8740aa031a4c64654ff8b7216d48ae5235a30649d443d881a806700cc5a643ab8efe48d41d554fd8ad6153c2ea917b0b8118b6205860d0ee217c427586fb0c5a23a4421887b099653ee0dc843ea9f3072c0e98096a9ef0df450a51bb8aea181252bca1715fa0e0c56d4a47948e295a53ac56914e9445e2b29116a16f00ac85b424d849a46ea4d2c1e713492216177888497e71ddc5f954678e06519aa17c637285d500619b940088f71afc23d52438c26490aa7ac029116d11fe385847ea82f1c1ca0b53b78d8e4eda96dc59d25b547b62ed91ec8317147c0c540a3804a028a1c6c0ff0719475e2b591d6a9e71a7c1824d7d889235f2a60c637298116362c6856f0b8553c650d8adf06f62bbaa77c5db0841515ea2b9108a9db2cf4a75c4b7165518962c68624a9d30f646db54e7842e4d1434254e5839613725b2c28929222d92a71c1e323fd53860b3816515c5537e13183048b2f165c11954d589622f5a5f4cbe917e947de3be91f70c61513e0f491fe96cb1d6c3a9944f04c62d92a5dcaed16160cd456454b795da0cfc585540f897a503a5b2c69f16c947fe8ff94ac96cb1d4c3ad8b65060a124c39e4b658eb61d4ca278b650ec25304a5b8b65280552e614f91d2a80752e4a5d4b658eb61d4c5b2858d22aa1cec2e9828108a618925b2c75b0ea6513c3b094b70502174c14287690eb61d9c3a9845329aa18948db8b650d3e179c3ad87530e7a138c19586070ec20d44a018db725d6537c57b8a231cfe48daa6fc919097a2beaa6ec5cd0b9e4052a6dcaed12322c1a897c56307e6011c89754d995de0ccc56554d795de246458a54d58b2a112431254aba42247fe8ff94aa9b23020c6c841f983f20edaa69c22b06a1532ea658350a9a312c458854cf96320cfc57754cd860a532e18a8302a15b158c85654c98b0e473aa63c6530caa3ab2a62c6550d05530e3298682a9831634a5fc56b0b8552c61bd94b09cff2bdc511837b15c91f063be87c0895b39fc25654bd897a3012a5dcb0b097a2c1aa5cc4bb097e2cf2a5bc695191952d6022912f805244bc10e54b38ace0872a21c1e928853a563bf8e95242552c60b293b0a95f07a419f94aca88707aca2154ad8efe0ec25f4c4b717d152ae3bf863096cb1d6c3a98b64a29b45343174bd1897a12fc5e854a982ae3df2a3dc4bd14c9291ea3d837d0712291aa3dcbcb06f62a42a0cc24725bd1cae37e81650e55132637d816709de1322395d4190e5544ae15a830286cb495c8958364979b4b6428a4a9582f251ea524ca9506fa0e245244a95952a0dec5e6487d8ae621f29f2c59527c9529e278852a933b176c2228420811b1da43b385dd04aa267404681da907b0e5c3568331051e23b4419883d036f36940db8362a94b141c39c520383de480a5dfc381177d480e04f84f3240548c604f9230a947012411454a1825606c2a4fc501195552760e18532a937143439e54998d1a0c0aa4bc37f0702296aa4ac50524452d6605f80bd16b1524e01880b88fcf0e2c3f3419d823a0672a28d45117c152463ad87530a1a487a4d2c1e903be2692a47c5d30c0952367be9025058e3f42a45c6030ab552264778724a3b71e048ed49df8a061ce24e4c9c906720cf44ef49c995860cfc4e45459853e51641b949ab871226aa9e3c049278d01b6018806ca90f44948844b5f89622d7a5aec4bd096e2d72a42c017003e02e26b9c0111ae54d1e32a9346a90704840d4548187124aeaa12c02d28492ef61bf8bbca8ff0a7c9de522582e648941b9546f849a025a4cec09128dd265e25e84bf132d26664cc84bb133951f63bd83ac94af295c5e0838317ed0c3e09b830e98bf317c25e84b718b151ee24084e0a8f317c49134fcd9e960b2c7e654778cce0ac25f9c7790ef62fcaa3ac2c91ef151ce014912f042951c623e84a6a8df177412a546d9b6e302aa35c59507c551a6063814500bd518e2a39462a5df41747be82cb2049302e9778c0aa8cf1a348e1546586f20e141c38a4aa887077c52b419d870a510c951819ca85f15aca1754638a921892a30c77518dd517e27b84ef185d51762ed8424910b199c442545b810e02140ed44ad967a12b459751b3853e46cca2cc1cb0649515e0a4866f065151560b381be8fcf1bec27781670fcd514e27884e7172951462778bd888ff142423f544f8d3e1ceaa26c5131139512e3a98761176d512670e944790f62132a22c58d0b85) (ReplayFast.packedGroup 6 0x194c1e290b11d2e100475482071d6212742c2835a899b265475742e388620b8c266899502ae3abc2428eac899b0b8c217843101fe133481e8427084a2654261843b08863abc81a8481808e0fc424e8480899b03fc171842f092213341f68157132a10041fb8eb51d563ac47548653084a161424e843b2b4e11d2266c49105c60f140ab804a890355ec23942e3885e10c42a685790ade0f0c1df82e30042010c2409041209a13342138425277e411c261843b207203fc1f7849d278912061e1854d05c6008402183bf0ade15f4217843109021f5c47b87f50f364f0c242903d2092209c21283ef26594f0e1df856f2076411421293bf087640cc1f788c8904f40f49df90348faf56b47e3448187861534171802100860efc2b785790afa046c2178469013a3f142138425277e130c21d8826813b03fc1de802b04060b7c47b87d7013a1fd2171c3bf0ade15e42be855d0a8e00ac217843109020b8c81d8fc5207e1b6e82086530da60b7c35f42e3803603dc08d8427084a130c171843b02860fa441386db208e413481c83ef0b0a12749e148279f963f0c7e3882707de161424e95a7ab4e220236dc2df11ee1fd43fd87f710fe23743cf86db208a40cc36983ef0b0a4f7a240c4850902109c81e44cda082133482555ad9f9213347e255ab87ee40d2ad4c43b27a5569e42a83cea7bf4f7c342545585920b6c16f8f6ca1bb437416382d9206143767cc82c11ef5026e05f81e3072a147ca5690cf109a515442588e5109a21ec3e6877f03da4bdc30680bf0abe10fc07085cd013617dc86e8416a41b483406f537f826e4dfca0055a583c2027c92e472d871619dc39652bb866647fa405c5f710164662521c4ef257528b65169465292e290aad1c07d032610b405355a181164e4293cc52524f1567e93982b4a7eb1dc49cb41b58a961812072c0ff01d60b6429b93f481bf037c0da80e4ab3b0e6409b87d2ab37072c1b953b18eea059c27793b0ab2f02fc991542b8e1a50aaac1c709101945368a691ea836f0e040db55178f1e560aa31c1750a16454413281aea80b0d149ffc6bd0de54f9e19f9404a7431dd43bd8c40842f158c10b538da8c6523a936c5d7084d2ec65d8832f16f5441e9f381da9c77083c1058268945f00b410e8a2f014138de2b586050a9e15242e04e218aae15343024e118a8e0fa26ffc20f2a2d379e6db92db276d36e635e83249abb15bc2c883f90b893496020857d07891e763ce822699c700ac0c680a6994f159c896942491ff0e7c1d082e9055920e62e785f688cb081c03d879884bf11946ae857d00820f144ca840104be329a415c2b7232d1196290852708ca11741f6882b169a119429085270806118c65380d71b7250b223dc5250a4e0fe423d446588ca159c2b18e370c822d32232c62708ca20e447f91e7169923fe00185ad118e23443cd87ff04320aec000802f194e34949c6848d1bfe388424e83d490731194290852707da4ff2415d1e708cb1194653882b0ac64d045a6482b99c61194653882b268211aa415c82b01d6379a232cce311fe38ec2b4883908ca384401682190fea080c291852708424dac21185cb0a92388400983bd078a1fc420080031699119647f8e3b0ad2119467148678b2615bc200886688cb01f41dd8db9005a080c290852704321fd43fe87990f7620ac692846b0ade441c06b8464a20f01a41f6913a9b7314942938045008e4ffa47fc49702ae349241ec49d269d1196324840108c920ae07f80fd105520e632a8653105736e49288e20904f3cfc7e791071f8d1b6e32984768b0315d49b14331807602e2171c17902310b862b182bb24da4f220ddd3a1043106de198828f0d5a1bf43b78677036e209c47f890705c60b8436d87270abe20ac41c8363037620f431485812b2d56660fa81acab2f00bc10c87f70f3e12fc2d6482b851e20b4a0041b7905620d40db559582ea07dc28281acab2702f494855918d76128aac7c6490de5563634b86890ab5558e0f980b5035d11ee2c883e282fb05f423d40318062558aac5c90f0e4d0bbe1778372ab131c2c33284deab0f096445d55858ae61812ac1c34518e556061a0918caae705fc3898372921f243c42783ae833b0ce40ce51398d7644e2332c5732ae5198633186650cc20754253557f88f2126223dc1790041107e23c847b25ce12943ac86c3039643142ad841f09c154a6a94855aaafb0734270524182fe4902385c70b0e1e156a617c479185d31662b4872105b6530a4fecc59051227f2abdd26f07a155e613b92daaaef0a0496d44fbaaaa063c43288a509f555d62ea85d709b15576aae9566aae7175c2ad557184c6099465d556f805a239aab6c51f0a36020c2e88418aa9b1044aa6955eaad71e2ca9840718f1a54c2029c05307f601c21ffc03707fd5586ab087f4aad30b7ca7a55558a3e146caaa55678ca6146c28e8470aabf146c28c955eaacb554444487ff11ed5586329851b0a3a5582ab1c08b0041558643f8470aabf1c7427c555d90fe2232aadd26f2aa1556644988588823147c28d85cd082131d628f851d18e9555e1318e44aaab01f42095553831e13eaaa8c51b0a3a03fc239554f8826553642988a0aa97070c2525549808e0f42aa3d0e7010209140b48798882f173420b5545804a01a2aa1c85d0ffe0aeaaa0c3a10d7a1db2059c5fb0165))))) (q (q (q (ReplayFast.packedGroup 6 0x18148e989671246253c49a894b06f6181a4cdc27f0502580c71d8099290a57d4288914f1262266c4c98989134202fc93e514f8132580c4b8914f0c1a256a8a7c5f10ee2256c491894f017e07b48a7550fa61a0d4a915c6fd09d6102c9154dff83da543a303c1ed264602eca5586071bfd58161be9512ac07034c3118dfe91fb102c47e56018c0209a41449484abff138ca0f55fd8f0a1804383873eabf742147f182c9205557e6383873cabef13bc39455f58422083cad655f389e6492aaf8c795227d57be0e19156abdb084410791d2abd7187413e55e98ef64c22af3cbb70de21af41a455e5868231caa32c7590ea251941b955e38d261d64a958c8cabc3022c91d55df8b0e158c2d755dd92ae259c2f8897080df00dc03755db870e29daaecc70d0e2216e2a63d4c71d6a197477755d787062e1aaeac1e503c607844ed55d38c8e09a2072c18d01c957460f483a89dcf1dfc77355cf8ad618125dbc78b176d57363c191faa48f21449238910ab971d6c39e55c98f1e31ca9d9c39502ce4ecaae3c6bd064d5716110959aab871c248e155c184b24b7aadfc7590e79469e1cb8777234d4eb628f93aca9f707a4a5651a78c1a469a476d0ed279120ce476883328011e962b087a511911e4e3c98c72a43721ec421840b29f6486aadec29f05fd47661c191d898d731ac47853ad8c264eb2a44d489115d52060f1877f29014ec61c493b09043197441055bb8712492aadcc45d08ce56de064844cab6b1dd498443c98792490a951c38925a64a8c9715325a64a0c42ad9c09f19f544de2059136ab63078c0b381988e531bec3ba8728ab5f07443b64821820e0d5c14e8821233156b60b9836eab571efc4298610a7c3191c3024b77a7c22ddaad3c5bd188d44b60148567225a0862acdc29f06460c843ac959aa947162ca51557b89ca5072a76c0bd28ab07bc0704877881621dc4368436a19307bc864852aa1bb515486e5471a18e22cc295546f863a08da919c137073248cc96954658382455aa2bc1f5076d4a361a3918c958f1bf456348fda4424a3447e541f8f2247e2664c09f199150560e581c3035920260698808a8270a7c6dc540f82de04840d654058b7a55aa9f7c5f123ed4f861c48a2c96ef28b4a328b76a7bf0d0ca0a508b9f2e3f9c16f908aa7af4f5c16d90dca7af4f5c7a682c51e7d4f5e16182dd1f9d4f3639a87310ed94f1625f84bd17194f0e0bd946ea6430df49905227a47e1452563c4f503ca489a197c339065e2b1a9dfc5d30baa1db29d5d45b283d4dce45d8514a6df0cf455952ff87ba1b1ca2b52cb95f62ba41be8b44a28b1af498850d58f061bca858c54926e541266ba8117822e4422822c1431d61410e35d94708d231d843a986f28d0f1a1c348855aa07f1e3ca024bc587162f1281eca23097a289a81dd40f29d940de58a84bd163140d60a184a6a0671aec363834e9faf1e249e64fcb8b321aec1f54a95952a14527e3c3dd2842156a7e2cfd70da63f6a19acaf7066a2b4a7e1c357275609127dcc7372b093ac635d84a69d57091c13e4e9783ca13a42954e8189e647da6d4d58d2a6135d636394129a170e04147914525fe4afa682c047077a1e6c3cc846d269d209e9f7934e8faf15c48bb46db88be0a2422e44cf811e111c21143cd899e542a1adc6490b8d056e26193dc813b10c41e686db0fae10c404e83cd0db6209c692835b1a0a3dd479f8491090a3dec7b983f10ca6056a413c7d71eee4d0473447d7a276124c2b790488db70d6c04e84310fae0fbc36d47d78abe3dd424884851ef63dcc1f7800c8db7157c24b8493091a412c0069042879b10041f6835b013a10c41e68f771eea157c36d8f73001a12447bd46db813a10c42428f74879b10041f6835b0862125c249904b20921594006848d2085056e24e8047005a080c21794250fea1ff43cd887f27ae1eec1ea83d108ea01a42c4810102b603640c5400d893a16141dc86d30ca63a04006800907aa21643cd885511ba231c3f98da90cf50d6e04e842f08620d6c1fb83cc86b70d6c17183cd9ede124c81a435ba07a124c7b842e3a77e110c1e280110026342c1f3409d885e0b8c009809d06b60f341e2856f206e4efc81f43cd88020fdc81b435b813a0d6c20183f702ae3aa21adc431085e0b8c009809d079a00ac08d8d25078a15e436d93bf06b63f0c6ba87d68db700ac36d8fc48faf1b4c266c6530d7d0f361e683c5104e121481993bf20750f361e684852b550f361fb9032813b13342428e97013a0f3469287d71d56100c0ab8eac9d570fb407f8e818ca616142b2849d0da611d4440887f0f3e23c49f047d782ae10042018eb0813b3a5c266848505c6004c01582df013a0fbc8228653097e1afa1e6ce970aca133424283b905c610bc7e38fc501fe194c24e8157012a11d47408fb921ca4d0410385cf0a8a16147e5409d9d2e133424283b905c6004c10182df11ee1fd43fd87f710fe23743cf87d7208a03fc329809d1d560f3423a5045a1aa41123ebc5650b0a1f5a755c5650ca64dbca614e97899a124417181571d6a100c96544cd88623a5c825857902ae133274bc4310aca055c266857d0ade3f2482482df11ee16143fd87f711ba1e7c1f787d78da64f7a1add035092240e2171c15708620b8c2a484cd090a12442e5842f132a3ab47558eb5077a03fc02585e30aca) (ReplayFast.packedGroup 6 0x8848db85930065256e7f482cb1f810346068802092af578c44e469da916093c34e855a929f02dc05790c4929711e496c8507287d25260f791e2928f0a0c995494589d6183490d49438a0214cc0e192d8928313c49f745b3a556528a2d8c5b30a6a16c22cac5952a4124f6275860d0be21dc437d921b121a1c9249dcba1158524e688085e12b1924c69c793a718b524be017933c925b189c88d492b8d325012492c5bd12471aec37a4921839e56ba48fc771253d23fe0f683b090771dd4b0247af871257da3d0c4eb226d1de63ba93208e8b0e945bb46618a4a1982395c70729491c061a194128b07158c2c146f781160cc2355c6b72a4d0b8e1fb82e28c0f043c47f40cb84d60c34065455987324b22285c3830e550d8e0f291d4861713bca0d419d83d20672163c3f326d1082e1cc919e84030de4a4b40c382de520a00fc0c30402007c22a8962818725c41008785018618048a8820b041e09a404c828705120c2c285895709ca0804143830b2496253a00fc2010616030c4b8830d0416007c2ab820f084a505c1448601050e09a404c82c70a1615644958363131515668bc830b061a55ec272924b1319142e186898f125e0d8e3c08e62858f08044b886010186155c00f8425282e255c4ad895f018625c4205851306160844814820b1fbe08044b8854d002e1d041e2849708b21a7c7c782c712f10806303820122f2030c4b8830d07360844105820d041e0d8c05a850b04d2505c2f3894f12ce25244af860f0efe35d4355851b0e0225742ac896a8d57030c4b88211041a1af4194851321750d8e0618201016a082c10782690bce181c185830d129e259c30783ab065a0d8c4a34607850a08022acc6ab0b91142e4b880c30ab215342ab8553216a54a428595628617030c18580b512e2082c10782690bce0a24142821123a60c344b3894b129e183c1bc8947289e0d8e06189710422082c106832b05fa1cdc30390bb06410c2e4b8830d0736082c107820122f2248c05e830b03da0d8c28d816d0c0209a404c92910422083409b8139129235d44ae436392e208043c280c324f6257a185c30b129d0d660f687c7218e459c42589110e8a0ec2185c287040345e44b389230616030c4b8878903ea518c18689710186257c4ab87af0a22258a061c30d04d6030c9f082010515030e4b892a901850c2e186826b051508f63c39262840325c492f80c392c608f449d85192c060a149f0820101863a5c108820f12e2474c186839b1312250c498835906ae0dfc05e897b125a4dfc4cf423d847a2514b01423d8efa0c34307893b2c060e9406185e723ee0c2c11e893d03264972185c93b061a183c2f391f709e624d2149c60f257509d642687cd1c11080610095f501860844107897123a6261c4a0898313220dfc4bc83410ded08064a48211041a35d441d40c39336258c0618939040225fcaf9898084030844107897123a625f449c8165050a0a1c49289850efa480c4c040c38422083c4b891d312960c34061860f27c2259a061c211041a0c2c8018e9706ba0c344b1893b0a320e6c061820104ea206c09b81be8403258c49d8971061a02f410085e70c0208f414989211d0224c2149c285274908f64c5828512550806105820f252609a2061c211041a0c2c80182931d2e0c3411e89630416007c107801706c602f40619601041a082c7db89710402179c30082652c0e3c4c01695f3123e1e821b1d20b22d209d2185ce97061a258c49d826f04da0c2ca42830d127625c41cd8789050a0a1c49a89671246059409b836286170c34136826f0a320e6c1ae828f06161e043bc8287129d24ee0f881ef03ca24ec14289208ef31e043bc877d1326267c496897aac131af4a80560783e2581c18652498d3e4922b03c9430c1e52aa9d2c30d1276264c4c581e527495216a42894e933708441068d7512c620ee258895c8def25c4108820b13350d8e3be85190f6606fc45688df107647ac318836309c6179c37b873e9d2f580c143960312e20c3449a896312ce0a14307877d1246462c40d9167116a237c8f58e970c62138c4af85e70e0e20324a2c2850416083c4a25603861a082c00f820f002e57d449d899103ca4f844c9898b0c1e13ccb0191f6abeb45e4afa837b1269580e2f39601a72209a2afad48512c54cf6164933ca90b24d4af98956a7c3083c105960112e14e963078e80a2f30844107897123a6252a4cdc69f05f925c68bc830d0416083c9f0899b0c8e25c44a5828904d2248c04c93a49337266c186826b041615342ab820f051618140788268a7c3266c4a7530982560d4a8bcc20f041645e41348211041e0dbc0b99293803e005c9c851798a9a155c9f0514f83c6494a4cdc285133538ee0fa929293370a1c4cd8963061a082c107892312ce25c40f7860f229e33ec71d91f6a29f13c44ab4e3b8bce026413449a190f6490a4cdc2870f2a44fc105854d0aae083c3028945a90a09a2186c94505020c32496c21104160d1c496493f8d3255aa303c32b0422082c17e869512110d7e34986f0861b181c4a2960308c60a0c4a2430b86be0c2c1869178925b1a6417e4929817e4c22493c1ed2959181e4a28957050609fc1409603042215342ab820f1336179c30291d30a22181c4968935013e24c449489270c1a0dec91b492d925a027c49f46078bce0844107854d0aae)) (q (ReplayFast.packedGroup 6 0x18eca22480b8b9e202a6fbc70b09bd0db61b682549be71c1c0c04dcb873e576429341d780fa075a6dac49d01fe194c98f87989b6305ec6b7c177004135b625092ac9ad3024c2134d65828204624add0dd12b63d0a20dc41b0e1e55f42264d59853e3a5a6a9d1a31a93032c13e4d3780b201540ed4d2f850a0d4268dc5612199344616591c89a1f1c2439e4d09a18a04a46c44d0383ea478267cc4250846177c26e4cf383b64a5c3b140578d761bca001c00300ad165600185949273000c49c4ced80064cea674c0032755337e00193be99b3000c9e64cd58006441a660c0032b3d12ae00184aa9967000c6b64ca18006547a64bc00328b5198e00186629913000ca914c83800653f262ac0032a8130ae0018db4844b000c1124c178006475a5c6c00324e52e2e00192e0969b000c8c849138006244a546c003236d1d0e00187429083000c8bd482b800645fa3edc00322011db600191428ec7000c87e4755800643ca293c0030ed9076e00181da8a4b54d437745238006067c87e45218006015c1f342c7951a0b1a23dc02d00563d020c2c0fb030a047a12fc3ef0da6158424e800d1855000e00185210a4e100c6d841d7a3d200b442041d187da0d6a0e4c5510a96170a0aac58b0fe1009e3fb879f2709000e0e481d70ce607440aa8c890ad220ac013825f092612146418ca1005e194c07f852308ea127464b847b169a000c36991ce8a4720ac013825f0a42148c444887f0fb623c488694c303061c5c28a41d18eaa1484292876307da302c0e886ea83af009c12f8491196507260e4852103ae149481d48f5893a0a6a3ebc54b0b81103624e83d083af10043aa876318aa1baa0e4c1c90eaa1d8c0e88c170dd61a6441585210a4a2e2c2588b8c83a314842938d6e8393148429383ed07ea35bc5a6415583a20554013825f0926103468741558ec607443aa8c550dde075c0e48155064e33020aac1d118aa1f5c0aa85710ec61d543778649239905560aa88f48faf31540e881d70eaa07243b186ef0fae33a2660d15712111f5e4158c5519661b5c56182ed02b2320a3aec653198907468cb82f50fae009c12f875d0eaa14840e481d10a4609840d482630e761452657c2832399326e9ed85ae905720ac62ac0270922097a415cc9b105635a46f982d918aa34da64dcc9b1056352416f8c551a21326e41582db05ba315467c4c9187e230d263ec3ef186931ee00892bc98ab009c249825e8a7f214c43f853e986b12743cc926f265d305e29085251815303e1448072981b19042e34bd986722bb2537c5930b85155e2ab8c168faf1f5c6e54a6d8dce0d6a4aec4e7144121ae13e828a8f33127489946bf805a1afa3b5c569059253123b3c5a7144d155e25884bb181d10360ab81591921009e27180270aae1d7429085250819155e2ab802709623b522abc0270a422c52265c12b2b3111ae4fb84e713e1117e5ec84e717c1103e58d84e71625103644e8d84858f02cc53b84e714dd02ce27484f5186900ce4c98b9a804f02cc290852708ba100422f846b081a10b405980270a42149c22e83f71a063352013c45f08d6103421680b30a42149c013845d0806340c63d402788be11ac206842d169a02cc16380331a36009c10283f3008e0eec290852708c6035c03487b50f364f4c20787991a0639f2163c45f08d610342168b4d01661d5429087630a4e055c60688f5091a1bac23180d7099600a41638d03093a337a265c5250a4635a46ac86d3098a315222fc45f08d7148c2938c7d08d61082206c0b30a42149c206845c88bf02cc29085271a12132a206cb4d01661484293846307ee100c6fb840d01e2132a206cc9b01ae4ee46a940b38a42148c2938627016610842068649169a191c2658e1901e2157c22f83ed07ee100c6fb8c9b169a000c2d688c70f3620f40ab8cc11c19103620685270a4602cc21085210c8e4ff4265440d8c8e10ac2938523016610841fb8e05080632bc265801f0c922d3400183ed0c4e138c3b587670eba1d543b1840d0b3e257413087391c8e359453686d3005238ac8e7848d24a23a02206cb4d081a09846b2440d80060fb4206864d077e156a206c3bb0406158c2d6840d118d02ce435854f0aaa155c0594cb9967e19dc59e4a6d8a42149429184c5093a315c2788c5090d71d9c3ae846b0bca0964265c4cb19da10b470c44cb886210ac66c446b8a92153c291852726d645b4211801300320f148be83ed099611ac2188cd519e6337c2b28401001a2d32235c4e319da1004235811b0931132e27181c903a2125c0d584cb1a5e38ac6768e05093a063c53644cb886232e44ca815718f510d60b3840b086a21ac43a8897087e1d1c2654f1389e2246274ec1670a3602fc88287a09d2f0d04a329459064a1d3caf74e819f9a0b7ca3a4e63802645025d0d2db1b6d2dde2e895ab2b45267e32a85650e3e173c34188f121ce207c7e148ed91da4d3a4cdc8bb0569264ea298b9709d62e924c8c7752961263e3ba8e62931b183c4a0498b89e2492a4c4c7710be24ca24c3c6bb0ddd25fe15d87f50fee43443cf93cb060e25fa4a4c0bd129126162f891fe930713ccad9498188f212924bfd3510b5d015e02d805692fb16ec2db855a92f7027c8a949798ee219dc19d8727249e3a724b8c17f0e2650da4b5d079085642024b3c2b31e59257e2de95e692bb) (q (ReplayFast.packedGroup 6 0x4946a1986628bb7176c9285639a1625612b1bc1f323c1030606095dea6df4f9c9b78afaa5774aec1a452ab98aa4aaa5aacb5509622d5a355c6ab23465562a1bd43718015346a688b14ac6b17842ee920a86170474185560787421af466f537d8a8e4df231ac6e52c0d12ae31a84aaac67143ca5051e38c06478ab18d61b2b9d5836b068af8a4a71d1c929562f8f1a1baab16c7830e7958ae0e2844ca5c30e8497056298c065562b13d45d084a108c387920a96cb2d94a4756258bfa1874b11cb6519b14ab69568afcac432b7c577837d1635583eb078af8ac3f2bfcb0ec4bf1631586e2a785490b850dcea1b8372ac3305ccad756178eb21d3c3755615a7ba55cc99546718ec21d6c3388d168faf15443eb561386fa2b92b08c01f0cca202423155598f0655623b3c7671449583e19f8b40ac1b169c57d560ba32a2a325eeca73187e0e245ee41b58aaa06d24fac9f5096e27ba870c7751251121e48090e1090d581e36f8cdf2b1957be14f8370aa1f070c0d44dcb8f16372a4cfc2c5133d4dfe095950e9a7f078c9bf429383d20a4a006c3ef001906160158184816713cc059403d807a34fa386c70d2bdd106e30d841a9517199c5454d0f8f12343ab02c4032219410e0a19042ac07007c2ad4a8d84422a329d9c59b0a4d48ce0ef92328f3b08143ce514f8712453a9d6c39b27594dfe28d93b29a0b0e649bf45438a863412006c5610019551e1039546a90313bca4052ffa5fe36da072c02f01c91cb63b7872ca60f1b1c9834c838ba6320ab00c2d905b63e2a155c17705554f8600f93e08fcf077c3f352d382ca4b4a7e4c2db058a3f22afbcaf706722afa192c325041a0c82abdc33f142d2f6621084230a9e00648ad4b7f95ee0cfc59e4b7d97b22ad25b6c4e1090a37da4cccb4716da2dfc5c0957b16f9265e4cb89988557007c1558374a5cb40eca1184a707be4b92a62d4c503b557d608a81daabdf0a9c1b855e7956a286458391db15d9576655b8387163553de217905e94af53dc52b838906f62baaa7bca2929ee285a0dbcad3167e2afc59e81b715c949c63ba92711205575e59f8a2307122bdaae3c4b515010dce25a8c268557093c1558372978b575c5b6420184022f12ad5d5ab1d9956ce86284a6a7c347449f041d7885e075aa7fd4ff0dce470aad7c09104a92e3e5188b7907122e3aad5d0811fc60b8483a54898ee652242955437897650da93cd2790a4d567ea7f8840ab3354d4a80557d8f0a1cfaaacd53526be1cbc29340b18126108a055c0ab01620082aa0c69f06a554a63838526aa4f1d6c39f55239d9e0fbc76355219e4e10c48375429a6b60872546c0a91519493e96d859128520fa25d0cba11ae9185630b86148e4f1dd4393924f25c5547e0be84daa9fb13942798a20a8df13c4a3754d586ea05dc7028370a98b05f46b4481d818a2072a58c30323c20ad29b8d371116d52a657b833315a55296a6a8bdaa77f4efc57b5497966212c459f548595ee2cf45728a2329071deca585475966613b4511546f89ee288a255c4ab2a76156a875d0eb267d519601b8052a8c71b0c2cf53cd82864f32939c6c324e5516e1cf81daa8a70a846b2544b803e1a1c39d52698d2649a2400c58710024f2aa22d0c306a150fe1ef8020a86f12c45fe432d956a2bb41968ac8a8271e2c37587652825506e2bc83c4a82f2c1c2588b02a8271e2c375956b0eb232229fec663171a0c0a937c6bb02952f465e88bf4864b18741924bb5976a49ba9f7c9c300ce2c2a250c4a10a4d4f862f2855aa7b740ec9e6c47d09494efe2588af296c32d745b0517195ca1bf459f437786ee1c348b853ab8ec21d4c3774117822e44529d2c5912a754dae0928020a6a31d649a85369894a1b229afd5350dd54d462f2861ca67b198c96b46158c2a5634a2547e7823a1f9a99dcd3704614cbe0f981aaa643055c76152e18c3a149a964ca1b023a2ada95ec30b16254aee3c18c54a55b0ccc56c52ab951a08da94fc1e503c226fa21ac4ed08694a4e2ea870d0ab549e693c86c30ab549ee27a8a32a4e70f742cf48ed8daa23b28b8c7110ab53c961d1859522e12ed65da81591c913c7e7928f1f08563c82937cbb51ca1498e3698f228c3b1b14360855a89bf05f426f430d84d60c34310861d2b1a5042928c5df0a4d486e24886f0a4171b7c3728526a40b0fd41f78e54a3df05748c84d6d80b635b28ebd1d70db21b5c84451e9a40a047a8f1d5350dd9475e82e86d320b1475639e87592393167c8ae51b781264f8a8d2c6bd0dd9467e2cd946ea3230564736517fa9523ada18fc22101522e3418f8cdf0ab545f61a186f0a2f71a548bcc7830e7545b60e681c5035945a63ac874f0dd912be57d84af15e545460d281a103b5450ea658352a2830a9401051378b0e402a88dd05d05be3df2886c57526c10aae155855aa20f54d441551058e66198a880c44d08c532fe18a8cbea1fb0b5c7f440ef8dea1bc42b9953481cf03bc07381daa1e746949b650dd83e605cc0d54119839a074c08c4e97a54a0abc0a08e968e73457439c50cd9daa1ff2833d3c515853f3612785e49f871c2c26c4ed580561f643e191ee9d2f571c193858f0b7d3a067408f83090a3e12740c493091a419a73ec8a711b1391e2b385691f6938ae86284a49c3355642604525ab1a1492706c5cd26bd38165c682b08c77) (ReplayFast.packedGroup 6 0x2f7430696c6945b09fc55947459fca1b4c7f44201978a28b43a282009f773eec80e8e9b05c24062ae3c4bb2b8d5b8eb038348978b1d145e28a2cadc3034422654b187c236da5f2c919097a2f92061c0c32961034606680d0888f118c00f828b06a60d4497083a310125284a66812d063608ac0ff8446adbf0d1c1454a4586f22912ae7c01f073e1c34ae7969eab9732ac1a953038ea6572a679c01f036242ec8598129260608bc6795475a9fa51d2b6ec7530b3d56fe3a895beadb711848fe845cadb324644ae546387c2518ab6bc60f0c1a2a8ab6aca8d29155b4e30783aaada357bc25356cf8ad659aab66c58f19b15b2e72a849d1cb158961d086032c49431604b90c4ad930ff402f52e1851652f423142358f6208d497056c794362bbca718b16ad8b30ac8c456c3803e180c8ae873cac1719b496f51c9803e180c8e4436b83b60dacb3451c98e7a1d6c8e44b478c1e2d1a939c75b24e52b26b05915a85272b245848aed05262a7a8c7c56b1956007c12d87870e7a463c48291fd22ba0d4477485b708c15b061b8836f0e9e0704299518f9956007c12d86030f0e1cf48fe915d231e0a2a774c4571d4352f414548219dd23abc7668ea110423b82979d2f316852f2ea62828a97930de45e44bc1ad822f041c3837917955aee3a896baad832fe45c05613967e584c57b56bf8c1e47fab5ec9931759354e0ba84da854b0a946a956bb8eb21d8493c55fb836246a46ca42c1858257eaac9c39b2b255ae604f80dea7eb18349fa56b78d161cbcae7c59529153fe65608abf13622a5c4c18a109907320cae74fc98dbe5902160cfc91ff20b0482555ef8eb21d843b292789ad3175c6b4545ba8b60ac2a62d4bd0f622022223c5d7088e53121b4cfe31e86063c7864095812a0da412a4b4b8e2257ba2efc5df22b106965a3833d169506860d281a119d137ce1198a8d0e120884054823304624cec5468019003637cab5acab114220dec55944e18e161382b29ca17013e26ca0c0d6530032006c0c056b39bc62bc215fd6b305ae0afc7b656b39f320af481845218006076c29080cd00415ac60c98a76ad5f006c06a95f4ad031ae4b4056ad95ee0e1c59f51378b0a44da9ead3d520e61c84836558b8eea562aa9ec3692a794f8635c93e0ad571e2c00f8dcb19652f56a708194971f2f545c756a99366268c1c489c4abb357645775539838a54e40d556a3811e076a5fad6a3067a0ce45fa56a7a5be22eca8556a5a35622ec05856a395860cfc5c056a18246067c001802092bb2acc56d838115f917ee27a895c81df19042fd80ee99db52346e18ceca28309348a08370ad3f09341b882a506ea00840e581cd00bd5a7614192daa5cb007408592e4ad374e74a1c5035856a4d9481a56998a1a540a13ac27511fd5a5e58a8aef14362c4c2748918ad2b325c05c5693961612dc5815691960a286457693b116195a3ea0689c2ad1b5a2405c568b956e2b7c50d8b1b0fc22c529bbc2fd26ee0c12090c1210e855a2604582510bc94d6e05e820aa66b571c532432f865e4cd25e1c261060929269ad8218948f291c25e8a491785418683086d320c95a1e2488caaaa7b178438a4d93aa7a364ab42c50d0e8135b66b6844c9273083c49c53e18eb21adc9f0568387be017a792d1dd1e4a57aa30ecc2b0ab50c9e30e83269b274edc1f18d930b320c9aa5ec62329795a0635d83e8a97b034c13e541793860cfc4d94c01a97a30025f7d417097612d4595425384a62fbab3fd44121dd17762ee85e10fb559f60e6827cacf757d415a41818302000a1b3c367030159e663784b718b959de24983048d0b4d9424c467f8d0a14dc33f536ba5ee457c65e5263825a4daa793d2631e4d59d656184bd157d4c5e3d893172a4942fe86390be8b3744243d884a3094a166c98b56738d7a1bd2b38c78b18a954ee6f3823125b608cc0a3953aacdf3afc38e8ec2acdb15bcb35c5910b85446e88d8fd0acd357d4159565f856206cc8224bd3a62606ccab94bd197a62f42b2ac373286d31b670281b3021e12625f9ccc1056a152ca474be1a95a0ec45f98c6c977f2efc5f04bf996e60df45d64bc786f20e1c5e34bc3acaa2f0c1c18bf89adf51fc6b7836e97ab597c5ea838b14990dce1f68372ac23191c9be96110515599e0799665880601ca34ac6952c2e45eab31cc07179e0e2452e5661961a2bb41be8adcacbf0e1c1c28a68aca7594c1f4565d819e1cf25e0cbc107022fdab2dd08720f23ca40eb8fe497df032caf54be597ca2d2c5f7941d17852f7e5eb84b717bd28be0c98a2eabb7308425b8c1a9467576c5bd8a3307122e6ab2cc9f3096227bab2bc357156158a62fe962892b74f5c4ad55dbabb62f841c58a4eabb70e14aed565594922962a4cc2a32931594e8ca8594aca31ccc39792e0ac9f5614b26c79719bd543e0e5950eac971bc42459590a6a31d849a84aaf95860cdc5575433856650cc65955f5822657d2939d27322b94ffe3c693feac930d4c1a4878d2c8f1af43755645946e28f451a8a3b0c5a28ca376c7650eae1bb2997c175265d590eb1a958ca65f14249974c9b8ac6326ab20ccdf2c754a8e0b392a2a8b70454089945b055d54665619519156958fe57f8b170b4e2c62858c5db084d30a661484b718793ee67dc8737216158f63bf89288617269418555298f1254a2b1dc6932b09)))) (q (q (ReplayFast.packedGroup 6 0x19ac08989abada240ea45bc7312c0a573a335c341073a33043b0903b27ca128a066c0970aea124c01f8cab019a04ac091831303ea0e7498187891a1e5b0c132834f196633ca2e4d45f16bd0c4e2c0948f2dc1033604b8493195612342ba80cd0b02523c189834f07bb442481d431399562a4a066c097092632ac01f95bf019a04bc00f92e4819b123424995bf012e0ed4b6183130e7a0e7498195290bfa0ecc655803f06820494b7084272a160064066809319a90c4e1ee84a2859344ec16440978696025c13296c68593143c0d84097812e15d41e2913b0696096c13183130f1a0b24a47860526fa06d4b03834900220c0c0ee828b279e59f493242c98aea0f1400a913b0696007c2fe850d0592463cacc431386a615d41a580972276098c12d94cb1dd21182164c01f0f0e526c2868a7d0e0e033c24c8461296245ca090d02920f60b247ef4097812e15d4302812106960c4c3c696e2899b2e1c3359622862704841a941dd802a00fc8954121812e16041a5825b04c6099400f85750c0a4df40da83c10242082c18181dd06861aec98b90430516094c81a41dd84c6007c132825b0696025c2c0812104160c0c1e08575291e0772105c3c10926123410587512b6653e4253420b8a660fdcaa54121878215d404b86050baa172c0da937d291e160415b83ed069614a412d826304ca179c195812106aa0e7c45d8b4b24ca43d41559173217a0584146849909c60c4c36596670f1a113c420828b215e3c9466f826b1a921a94110820b1f76090487387f5099a055c7678e531cde3a12266cf991e8613347c8420b8b9222dc4d289a91356082c0c681572d9526ae5eb8be317662fac5298e9d17cd26a64d589a918c20e2454149aba95a47fc424860d105a0c3c56648b7a15e22dc26089a5178a26ac105809f21d1082e528820b147d26ae47a89a993520e245a149a9948229ec105c0bf041523d6a5691ff1092183441692bf159922de446889521ce1ffc1208f3d116e3d922e4c9a511ea27744eb89d113b2278428f860d07321bec3b885c891eb23d44d58a0c91eb52b48ff88490c1a20b44e992bf13f10c4e30281b516960e7c9be86c9142904862ba80970c0a17540da948f0696096c13185e706560484181828d06260d0c3c6844f05160ad434283a30036138c28092ab2bd602ec52b96fb2dee53840f091f1013e2b2c1058b108627098c09083030782025c2ba948f04b60776a6596fe824315d404b8605056e0d2c2f3832b0236124c24682e92aea0484183834307ee113c52b89f52d1e077452a89a52ba221343f28313096e26b404f8bd486270c4c63084f715050c4ea868b1c83bb40ac83e908511ea41d2090c48d0aea025c30284932aea04941e085d5291e0d2c12d82630bce0cac1a886cb2cce1e34227828b1e4a14cc09084011a920774352822114ae56ac18989a913e202fc4fb8dff177230fc5398d3f186127dea288a4e93e3308c53584ef183926a64fb89a909de27c2189ca552ba221244168a5b17760c4c56a4a5b959e2956b268a5514b52b3e3bf83b12a1a21245668acf27f104866348cde812f0d2c3c385fd04b6098c132801f2936143448a87590e0e10041fb844f038207148e48a09012e0484145434b8696119ab81c57522765baa1a5c34b0b020fdc231970190120a2ab7fc28b06a20a846a456fd946e0aba9b4c58104b617541fb9101039a074c0ec837519be4d949b455c78baa0e7c87a8a3729a92a4e01f81252dc128de1d0831919bd0d2e1a5828a8d5728dc9cf4623845a3522223d6ed16310d2e1d185fd04b6098c132801f0aea118c20083f725c2188c355834b088d28de27284f3146d0d2e2ba849319b20c74549834a970f2ebc5c3950d173d3a761cc8e9ca66b571c99a84b114c15bee52b96f7144a285c6ff8a1c80df01440375101a202119aaedc76709ee4bca4fac9f518522f7c6ff95daac9b13b427b8bf094ab13ac52a53fdac9a1812549c22101521cc439a8cd9151a4ff493c86c894fb1e1c8ae949a94b30fdc6db49ad935a29645498dff14f95b8600f83f72dc2118a0becfc309b608bc0be510187ee440290cd2df1b292af690c8abca6870e849a153b5802a4ed279ecf4712023cf2685cb1b16262c445658adf1a162adab7cc39f05595ade0be84e0987312ec61c4031803e4e7401856a18e665ada634c1c70a652d860d196a096bf30ec2768c6896bb2d845ae8b5e99431cbc3998ca0adef5bdc4d15231958626c45088ac1158a2ac40f3877719562adc2719230adef26e44e289c1136e48644de4ac794222afc5628ac715615bd63a391f6a59f4b3c5a256f3941e027c55056f19ff25a2a318c7770c615bbe009821eaddb289c04f89c2ac472e445cc89cd1bfe2dea74ec1371d39534e1749572a4c71e349af4a158a5a337c302423f86ae08fa090c6032b3228541a88121062a498aa1cd6230e6a57ba931c30329a6498a80ccb3f097a2d125bcc1b526fa15cc332948f08992dbe057868d816e0082090c72f0e661a34b6a410d844202a4090410b836a4df480c40e7a8725a6c085810d01cd26664cc8b7a94632dbc5bc837b1461285611080a90d560d4a1bcc37914295bae28981b0add307340e281a8adcf18345a956e591764ef421356c78a1e4dfc0d8436b862e0c641b5892103b5406631a92d697bb14ec35f4bc5961e) (ReplayFast.packedGroup 6 0x17f43978733076e0e7413f918d2d8a070c15f44cd8c8a180431c92d70cc2116481d42a380ae033c12d801f1f7258e41458733054614cc0e289d9263609f2151c057019e58e412d801f13b24b8202bc0cf0ae6007c0778057073a1e3c8c69157038a0a8c2fe872f0d0e54d461590d4854715cc1514057819e1a4c14583a3019e15cc131825b2b0a06d4a4793630baa1f6c26689f91352015cb03832f29aa33b45e582011e4a4c34b0849a9819e1e3451f44cd819e15cca47828b074656142ea87db036a4df4132825b0bce007c4fc8a09036228fc3c693ff089e14cc19794d5038208044d484cd20ad28fe0da8a0d87ee5842504c491019d27e624b80cf8c8e033c4fbc4010de127c65588ac506fa2aca4f0c7430949277675f81571f092766345872f0e665b524ebc5fd0e6a478a291c1cf0a45172696e82d0806335cc01840b3816617224e9d0f92d4d274687c96a493930a245b245e38c3e518a04ac5e3012926b63c68056935702d4b1b470b8cce3a5a18fc70b16d90846108831e8a4707042914979870e25e234ed5ed0d3926a62b99588920b1e0ca254727870e1c9a47ac6090c161fc244dcb3709d22cf23b1c2d1247a3cb23a1c1cb03a64312335c5770326064478142a7a25e3b32152c2a70549188e03d9359170a090a2e0c0131b1904a60948123004115de7be9057031e3c72087c10f247a582c1564337967a0cdc5694503a9e22bbc5878b171bfe26da255c787293506963c385032bf103366b496a324d9032e1328263034a033406580cf012e07d41a080c32dd606d20d2c1a5019e04ac06541a5a9be033e06581a5012e57c406580cf034a15d4a478581019a0994b749100834b098c0d2434b844202a43a141a584ca0d2c0d280cf019612ac2878ddd03ee38dc56181af1ad23c9c3109061085a2ada255d6750697032c06781b506963cb46ca937d003e096c96f8575252506961a580cf019612ac0d2827f26dd0696132825b036a4df42f385c10aee07dc28790bb2bf606922e0cc730ea21d3c5579219288115de56184bd17e912ae06580cf036a0d2c7968d9504b64b7c3a78c7326dd0d2e06582650362143c1a5432197362dec1be8b70834b2b0c5b489c90d0a0c843bb8221102a0692168c4ab025a0b4487e8f4285a30b441678f4c8957446c223d6011fb60b747a0434b8aea032c13296e9019e0a8e9b1948f2201033e06580cf019a06ca067c26301961444b3a80cf0546032c44d8f2d25ba44941ee43138ea257ba151c0cb03670994b7540cf8196515c14540cb8366098c12d80cb04fe033c2ba82a3036a1814a478313019a0ed4ae396fd12b65bc2189c575054618142ea81b526fa06cc13180cb04fe033c0bd8f2d04160b566f3903a854715d4065827f073a033c3c485fd0cd60edc0e1801f05460afe81d953b09550a8e2e093a5207506ce06781b30cd606d4065834126fa0ed42ba8605291e098c0669369060506ce0d9826305fa0c1408780cf0aea00fc18941b381960edc0e186030bfa1e241318305019e007c24689aa82f73fe455b40cb84c60a2c12d80cf0696032c18281771e5a118ca5e903b29d206cc2cd4177860a59d2088c4f31991032e14580cf01960e8c01f81ff0ec6034c23140cb819e0d2c00f82fd021e04441518575007e0a2c8d180cb02ee4df43cb860504b60c7caf541778c06522c8d1822d04b63522088c28b019e0d2c17e810f003e0e8c2ba8493007e12340bb937d036a18149fe825b0baa04420bbc03f05fa043c981825b1a92166c81d412d85a60b3416a8f9882230ad4364824d22820f7c71540cf8bce033c0888795231a033412d82630aea1814a47812d069e571c51b895b246104b63ca839d231a15d43028cdf0baa098c12d827f019a06d49be801f06820c0c36482332c0a0fdc9e683c12d3e2fca088c263088e033c71b812d012e096c15f80cf025a111c145826b04b605dc9b780970aea1604302948f0222080493281cd02f609f41e0918082233f447be901320ba04448294177888e033c71b812d012e096c0bb82bf857e46ea0bbc25b02ed111e096809729bd0afe87a820123ae0aae56182bf25dd094e3a8949c82ef06d415882af02ee49948dd420b85620aac157412d819e38dc249820b0aee04b401f93fa825b025c796825b15865b04096420b8926025c067826305fa082c14f8e3726fa179c00f85750b0212347e18a5723ae2c645a28afb144e2d04b769481166d082e12d80cf036a098c04b93771176124c132862324da2f2c48482fd021e0a341458e3726fa179c00f8575007e082c3029293255e094c0b0822111ea475c2238f1c91eb242448289a5165e2bec47a8b40920b242479388b7978a5aa4b2981e91351188e85c88bb0a6607142278a092785188683786d320d504b610091d6819f497c31080970c061e1c00f825b04c60c1417e810f051629f4a48949b025a188c0674621812e180c3c3801f04b6098c14583a3116e3cb448a8a7d0a1a0714310827d045a31b245bc787003e2b0c48a8a7d29360714310870904fa2414b5a91d6834b0cfc0d24685867e2e0a255c4ab24e64f9493c466b8cd617f42ba868520764bfc6db8cbf17411a1613f80968cd70d3c04b925f019a19ac13180971a1e0d0434283028cd7121413180970f1209fc1a083b31be6096c1e080cd060617f400f8575116e)) (q (ReplayFast.packedGroup 6 0x74c6b64bb39f8a1b6436b8ffc97570d4c31bd647069118763ab875f0e790dae1b5945a88df152c2a3846e8bf31e142b6872f0bf218dc882861c8ebb0ef43ae4ba998aa49ba5d2c6db252a11825cbc40b240d2e1e32a80fd23d12e163b885f125ed26163068984970702fc0f3833f295e2dc68ff884d0f9a21ec94480e096db512447f4b6783ce019c8a44b658802170a5afc12b069d0ff61fe93f696af0e741d08908963b2bbc19c8ab6848b173c1224acfa75650c2542c1eb03d22f6a53dc69f0e5529a6199833916cd27663a995268bf717ec5118b3f165611e44ec45fb8bf613d42748b3108f22ce22fdca1f145211e42fd4a5d8b220ff488749438a0211e44a185330eb25022439c0f108cd0b2e16591e49013597418140df80ae037c292c64708cd037e29280de8f9f12d454245258ae61244245869f0c8e14922ecca69157a2972292ccab00ae118430293630bb23ba4145859b104a202206fc2650c8e015c2f380970aea119c0fe834719560b2448a84e304fe587c06f8439968212fc58440df94f6037c5868a9f0a4a286206fcacf087221cc43887cf11d2037c1fa862e959f12fcb764a7b938612fc4da431d863a08ca01fc03f27e1299e0f0809f032d282669b919e8e332b3c1f783f51db90d9e5048a7b1d150a9e38e867f274e43ea048d47b14cd023615381f3051202d414081b113564824a87828506a20d9c173831904d20234048852d0a261e5a1b3c2a7016a0c0c14283512c660d9c692445d95ca2c84553941d16650a9e153845b1a5e0d9e52c903a854f0adc1448d2506060a04078826901d203d414295f506a2502c18b8319265602340ed8367012256bc2a78549078a004415388030f2e141c3a042a7851256dc22e96850a02295c06b8719054d2b3e84c83f11df12b3600f8128957b13dc2758a62955f4d441944a938ade0f12548ce1107890b765488ff305ba3d1a548c2db05b23e8a53ecc1f23062d5a401c45b100529ee1f88fea94e7299c25b8a6094e31aec6464a6ba1020fd47664a4f971a54f42934a459c9e0274759454d8b8e586c2a6856b298258c4a9a8cd894831d4c3ad873a946315ec13449d78ace485ca1249218f0e47f22cac59507d10f8e1f1946b0b32024244dca3114820e1452247679136289a26bc567149d11161b68afe8127111404984d71241178639b89d686db2c642598b108123024449085e106d9154e3b38a188a9b154c2a685c2949b083402e8020854f41d484082a71fc5135e26b842694832ef4526470da1ea1c321daca6b076a2902535cb9b24f62e5a52dd5352621134626880b094ab578c8bc4a5392322662528c569223119ee2b0867a949f293c7fd85651ff9293e2b185610abe3ffa520ca3d09e62eb2355cb8312322eaa330c6ab0cc24e7a1b3c09106cd075e79a8ff5214e075c84e470d8e1a156a503cab3158a0e245034a3f803e50ac8d592b126fa156a506c43114ed282e58485f1161928261fa83ef1d0d19ee369867a940f2ae455b8ac5157a2b024fcc3ef07ea3b5c0258e5493eb548c1fa83f120ed1c6614480d72cb658fcaed8b0d09ee2862330c66109da2e92314c6290e31276e0f481e713b527ce59d8b150be22cfa4f0c9b7138217c44e249d989de13d459949a99566492c55f49938a1206c245bcbc7177d165e2cb8bf68e87079cac94503825648ea23ec01d08fa56ca22fc45f09e2140a393d6f91c09035604280d48e4b10843a1403380665af2343c6770e4d142e27b850a8cc31aac51c40dd83ce037231ac7512db916de3b787248b2f2fb42758bda8a07117c2728bf0806700cc4c984e517510b1eb568abe82f751bc0bd8a28816702cc1638a71152213ac544446b8466165c8ca93b2819f033c502850313e5033e067846a8a0713ac50543b589e213dc51c434ba05641f483a908118fa40320bdc4f3167d042e091834a819f13c42728a0680af015c132825b003e033c1ce8287076a15d40bd85030782122c08583410d1e1a7cac2937d26c6337c36483f713c1042e0678057050e05ec2488cab076a140c1ce801f02161a2c00f810b0bfa15d42318d172ca20d3a281c39d1f9105ee02b80cf050e15d41da801f019605ec2fe840126bd05ee02b80cf050e032c1a283470aea0ed41d9827f073a0cac131826504b606d4641948f0c0a1bacae396fd0d76140c4ad83c10aea4d8ca4785e7156e05ec9868ac1158a2a5c50889b10a4b1dc4ad2417badc24bb40bd4503a6fa15d49b1801f091a124c6558fc309260f042ba9363291e5b84091817b058251d468540cf8c8e140c02b924904ca140c02b84972cce12440d8828b0746122c1e0857304b6179c00f958526fa523c08585d52aea18d4175890b06a2033c884831d2c9e113c52b89f52d1e06c4b7d8e75013e055c782450380ae191c04b42bf8dfa453a152c5092941015e15f805704c60a94143918d019615cc34f9363291e0f0424b82fb2dc20fdc08993da854b191c15f805704c6099412d80cb051615cc34f85252c660f0424b849109160bec14686052aea4d8c2f3801f2c0a0fdc22789e10a060a7c93282a502c20884484917f116e2ed2281c50314ae5becb7b809f1769149615f80cb00ae1a7c3478a0c899b17f488342bf80ae0a8e2008c46823354d437985b70a49033e13e81191a91015e0678573003e015c26696390546) (q (ReplayFast.packedGroup 6 0x2306016936c90cf1a44aac481785a22b0a176c2ed232d20266d891aa8e9b077c6c74681988e0cba18ec7590ea22a3418e465f93622afc5608cfb152d196e3a883190e4d099e289878903ea04aca81869f2bca5284a078267101115c6140805689432f6c34a426f813208ec1344241a276126210bd6bb0945060610b826f03023ef42be91770941060614481812002599c74f824107da2f1c1fa90208483060480082412aee407a120c571056e011c014865b01ae01a43de88d1048240842b193c90d963992120c65b0302090480045718cb6060480080d7225e15c232dd01501e6057474f45718482408210bc0f31d3d06060798e9f04de060410b44a182ae3d7a10bce9f008a0a248118217204215c41f683f12cda407a10bce9f07ea408c2b48e9f01ae085ca5a41819d3e00a402280d7094240841fa806903021ed43de90d111a216ae9e595df060e5412250c2890dce171c1f684a08ae3035c52844a18052011406b80690f6a434414491550afe08a4183834f056e51ca120c2890b264554811828121de0c1c18a900f01e63a7c2508fbd04821fd440f8d11080a3d7a250c59322b600442b891ad1af24732232c26103610d861fc8d2484df057480a42418ad200a410e821785b6406a0c5c56312fd060615b94f50fee1e7c3fa881f21a200a42b1832b1b42367c0c581812002161c96a94c9224616b409b81e70d5a1ddc30780bd2316205c40d8819105a06fc3a683110206196c1b0829c83030adca7a87f70f3e1fd43cd8563042e0d0c10a901f07ee2c2c0ab86d30301085e15b94f50fee1e7c3fa879b0ac61ec480f8215997e4f220c5c2b729ea1ff43dd8563225e52d480f90010f620c1c18a900f005201a40048157219606067af82f7204505462c883f90b8503e632096ce810310ec230407f98623f3c10b904f0ace02043fb879f0ff223543fa90e700fe40141018dc11b7a03e478d91e7209a161c0a8903905c641041dd85cd0fe2062c7bd802f04b2404448091990dfe060413786270bea16ac524842b0ede1a9ca1a88c10cbe256c340418182a240e4171904101021fd487380f91e3603c401d8259202246641aa8083042e413c2e683f721fe214c6df846708c210ec2248d910856106482584c30a1e1434297852d23265a542508180831703e478d815120720fdc171904101e230c47e78217209e159c04087f911aa1fd44298493091a412c823842b27e6448421d911082a303e478d91e7209a02043fa879b02a2062c7bd4151acce055c75a40f998623f3c10b904f0ace02043fc88d50ffa1f0c3fa88530f3600b404e80f91d6a100c9a08d7f209a4104171903903163dec0a8818f12b63b520a8c07f200a412c2428150831701fc802848d02a3411c1f7879881f305446188fcf005a085c827856701021fe446a87fd0f861fd442990d100fe40146bf904105c640e409e826b18d236f46188fcf01021fd44298151005a1ff43e187f911aa085c82785671afe4104171903919aa41342028f7b21a201fc802813d0772011404e90e726aa4d649ca846504da09bc10a816503c203e40c5421781021ff43e187bb0fea01fc8028c311f9e581412d8eb5202200a4022821701ae03c40348f1b07da01ec01f80a11ef60634818421780fe4014b028eb5008a30c47e780290c8e096c808885304ca3c6c0a88461007e10ec7bd821520720b8c82083bb1b2211942168c3e842b01fc802879b07e2389a0a8cc311f9e0fdc200903919aa4132040c081209a30c47e781511e365094827802d042a100401f895a82a302048f3904c810330c47e785631b7e0aec10b8ddb1c664cc475a82b700463c6c7bd84030a46444a03fc07f10ce413203fc07f18623f3cb338eb5194e09dc808826b05020aec3fa90e71202410466c8081209e015c17e8f2d15690206b338eb5194e09dc808826b18623f3c15d87f521ce09fc03f85cf04820d5481882fd1e5a27c40d996b480ff30c47e796671d6a329c13b901104d637046de8283050209fc15d80970fea413c87385cf18c224041219041000e020403f8cd9285a079c0a8929099b30fcc1719038994f329c75a805180a24ba2653c867209a30c47e78ca719ab0aec664c7f50f360b8465fc4b7269d329e96d9038804f158c15d83f3004d320e2b18027266131b61f9938498d358548084c6184d609dc6304b658ad62d92618d1971862409c131904f1a4a40c417f840109264134378904b0e821b643918b4498c3371c8084c3f81fe412c24290469863465c5a68eb505e6055c7bd4bf7880234925fac3ed1a492d362be89948a4731ec02680110a46068c5a648cba84a329c3fb853926f520e603d88c7119e232c87387c311aa4d54053838310712fce5f9838b07122aca5f9ca11070e285a5f5c3ed08cd2f5e906892685f3129c00f894f2a1d06ce17c801f0a222fac30185fd17ae015c05a81b30926125c24695bf21765664253903a836706cc5f54bf189ca12f49614bebaa0e2fac248848b282a4a0c25386930a2240ea5f5c4972a0d11f6a11847d287d21ae12c886a97cf015c2a64bdb803e54ac8bd42f9a3ce15bc17c96ea97af333cb814123824603425eac067136d29262b38a48978f15bc5374bc58a3a146c6124bbf80ae11820b8c1af02e22b325dec02d1ad638ca5ddd359250220e25c1c60d17052ee62dc9616976b) (ReplayFast.packedGroup 6 0x1b6027934107e239ea027cfb300ee39ec0808f0b02763e741f78fb31a6601dc73d81011e16036c00780ed08ce118409d8f9d0b0a10ec87f8549003e333c7da8b4d1e9a158c01b93b500da35dc02680d10086013c0fb8faf03b60f4c7cc90b510ae1c8c7d188d521f504ee07683fe81b701dc06d410180ee39ec5a68f4d005a3ecc2b1960508063ed4a1287f50ffa1fe43cd88530f86235437f8f9d02023ebc21883ef15fd040603b8e7b08063ecc2c2800f090a3ea41f7849d079e10ec0798460814710bc03e94251c1a17342178bbd09de275a03bcfb300ee3c2c0808fb502ba028c7c581bb0ac6096c15d8f991ed21fd403d90e702c64b6c8b7826b047e01fa080cfb300ee3c2c303855f004a0cac09d8f4d0afa01048cb825702020adc87b8f6906ae4d5c2e788110f8643647ce85850fde3ea42428faf086238fa09dc55f004a0aec3fa87fd0ff2214c3e188d502761bfc7ce413b8abe029a03bcfb3027609847a6856300ee43fc1fb8163814e3e7203bc2651f6a3d3415d87f521ce09647b485cf1f3206ec01d854702c601dca668303046646fc135927680ef152c03b846f272201fcad6895b2cad058e2a58f9904b23da41328fb500762f0c16880772722541c56285f1156d01de03b801d048a0d541ab82b300fd04ee7d9800f02760fd4584413b82760fdc7ce413b9f66009c1308f4c801f058c0078f6904ae3d341138e7b0c4e06ec01395791f39003e1138e7b0c4e19247d9800f1e1609847a681bb004e5a747ce400f8c8e3ed43248fb30abe089c73d8627004a3e6409d8fa3085e003c41c969d18da3e7209dc6471f6a173c3248fb302d63d347cc82271cf600942af862705c634947ce83ed270a231c41c90e70f3610c48d0883d02ba04ec740416b8c8e3ed41138e7b0c4e44b4013842f02d63e72113c403181d05ae1718fa282c719247d9413b82020d5c7cc40db880639ea053c02919920862051c2631e99003e1fa8f550b0e173403e842f001e4b5440388050f5a1f0c3d488d5052e029c20b86cf0bed003e217807d0b9a0eec1fa8f55008a34d4007886902c61ef406d8068801f10bc03e83bb07ea3d540228587040a34d46988415082e028c7d7829710261eb43de87c5001e089c03480a7027605ac06280db0fd61fa43e89163103221e441681992306490c0ae883926ae36949e4429783763d347aa885d1a4a12141fb8fa90f323e72051c42f00fa0fd47aa80450b0e34d469880a3052e236c87d87231f310a5e217807d082e131c2e68611082a0eec10287ad0f8a003c11380a70276031427787eb224e0a5c3d54163808a161c102886910c21ea43de87c5001e1e7c3f68069014e0a5c2d780d902c634120ddcf550ce216ac78583f705c6333c7d18fb5077617341fa8f0b0b0e01140148ddb0fea434411487fd0f76158c0dd8d3500d204dc3a182592a8e3da22d5cf550ce200a46ed87f911aa1ff43e187f510a6158c2d58fb50dff0fdc1718d7f1f451b3e2778fae8ce3161c02280291bb61fd43cd8f9d07e60b842e8c4b707a916ae7aa85630b55150e2b5863f1a66181c1958a6f182e34947aa81b31e9a150c02285d101ae0a14a3985c715fe0adcae695e68c0f05747c545ab805208643fb879f0fea43442a1815d280e3e2c06b80df0ba216ac7d945d19a6618fc2008c1708ce172648a81fd012d150e1f683f507e23ecc07c8f9c83b307643b4844c8a7b0f84ac840598ad650bc2df96cd26f901360368d77009a013c8a84055844202a46b9805500b2454229bd18d08cd11b6338844c874f47741914391aaf6289a184cd8517e22f9217ed0251d6e401c82a8c9120a10a666f7807f01520bf46eb83091455090e07893890c921d5c3af8265092e1cec1ce8261073e0e843b286eb04860a649a18b690b9227c46e142998eae1d9437583a1073a0d4417e42438eae1d9424b82650dd61d7c39d83a3073a0a241cf809926f2181c2a58c8b21fe2ba44e18afb168a11445ad927c82d303cc02b4153a7aa417482b871d20b504261fa853b0a6e4e1a080d1970a7a0b9c03f4083919e1744041851f072e1bfc14c81010212054c1218811101e216c46e934f0d5e22f4461871b0d9e19fa0a9c81b07e614dc2c281690d4e1ac40a991f282d30e5c37f85370a3e22f40b4934f10ba1e6c3d688c7106625fa0b4c51f11861b3c41883f30b0a4afc4bf8153a1b64f2a084c8cf020204cc0b48299072e147c0a98108820305a437f839707e614dc04185850a3e150c080846d0cae20fc463934f10ba204c3d68901106625fc0df874d103a0e9c1c8876f0ee216a24bfc81b23e5233e1f980470a6e020c10383b90a3e1e9c00788071022233c42e9199269e1abc41993850772020c10380470f4e20448cc89010a6e003c42e934f0d5e1bfc40e88cf0eee4f220a9c153037d20ce37f839707e614dc2c293cb0b5e16b414a8777106517e62b985f9194124e6069828a8b2f117c2cb462583da0ea442687cd01c202fc3128939183e13ac62549399316139c60e4625984631342728c4e8bbb177459f84eb16291776272840e821f05cc087836e84f319242ee8939089209e431242ab85fe0aaa08cc7350c06007c2fe897f0232143413196772cea124c168497f8802255e30185fd050a007c39a8bab26be58941a844298d7610a4ac848d1803e255a1b5cb8d06d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd402785650e3e17dc46988d711ba23643e182b702aa0c6c7ba8e3f004a599c734431b8ca612147b94155840e1c7c2b291b10cfa05542c386cb1ede35747bb42e59eee3e7c7b28357101501a61308b4d05e63c1417a804f05ce3db432a82090aca0adc12b8f5b00d2035c17288f117ee34e47ca42e58b9e439c6e3826b06363e541728f530b0e05543f88f8d07760b8c7c7431b88021924b6f835a80d30bcc78282571eb639b417a804f05ce3db415b806917ee3e520aac3b902a901a65fa8655041215940348f5305ca23c469c42e5a1ce371c13592db1f1a0ee42c28cc480d3173c01280450b0e01a43da87f10772254c1fb8f8c83b30c6c99d41d38d2629520e4c2e5023606a207cc5c7003e17f42b58a5b0bfa17cc0ec8a93002a004c2b5913b01f2171c37087830c76170c0e4854d0a4e1264383848324da4e940e181d30a66113436d41d99526004c00887650ebe075430e84ab090a141c253926d2692076436d45f3ac76171a2f6d13b0609145e6038c05238e323223ac58507de16ba1fdc55b22ba337c39f42ab8daa0aaa176c2d708620bb41fd849121290fee171804c85db0b5c026843108ea0fec17682e3092642521fdc3fb086201341719095090a424223ac2e321310fee85b804d05c641da176c2e31f350b5e2f98f111a4a0fb43278f3305ae3c6436782ed092612447838f3b248a11d479783fb0dfd11d62b28209077a30cc61a849d21ca21fc78a829b11e20c1c0ab94c31cba17b428b854485db17cc78882d71e321b3c3278f3321a6013479a82e31e5e30cc43f88f10da23cec24c865118b50b5e16b82ed09223cec38f8f2885af17cc7888d2521c6193c79985f31e220bb424984911e0e3cec07f85650ca6127423a887f11e2530c16b87a91e450bb632785f31e220bb4368c4970f563c1a176c2ed0931194636b91771e45193e2f98f11091a3c1c5a686fe8be701342f98f07092e3cec32782db1e51193e1718f2f0c9e125c79d85670926123479a8f330e3a194ca6188f111f621fc3ff8475000b001410e464f893a123479945f3809a159c3d58f3b05be23dc3fa87fb0ff21e6c46e88d50f763ccc2428f350e3a442c33f85410a76194432786d10be60b8c7978ce519ce43c430683d32cce39721e9c04707e20f4a3ddc56707191eae2bc89950dff055c72e46cf8caa197479d848b1e650136367842f009a1eac37f85670f76124c78347bb8f76124479d47bb91ee0e342428f32809b1eac02684910926013c24887bb02ae3be23ddc4911c821eda026c7ab0dfe1eec3e88403090a1ef40768e2300991f463d584850f761bfc3de81571dd51ef62b3874c8f771bfc3d584931a4e12147d287b71cee1eec8c28f948f77194c3fd88dd123a3e523d5c6cf08561bfc2178f350ace1eac24b90a904863bc44b5918505b61c7c3fd88dd2986123485147ab8d9e10ac7d5842f1e6a055c778840301da01ca37fc6ff0d9e10ac7fa842b085e098479a46ff8d9e10bc37f84910f56124c24287bb1a4a2d341f683f71cee3bac77c8ed901fe127469588f1222e3b3a3ddce8b1abe1ede076840300991eae24986cf085e1bfc0ab82611e911ea617391968ed303c46b946ff9e222d342498e5d02ae3c1a367c6ff1e6210c484e84931f3e1da47cf86ff1e6210c484e8ff10ace1b3c24890a10e9b0e3447b471b8c7a119a37fc6ff1f3e09847f8848d2136124c84e849721421c6c771824381da100c9668d770256090a38dc02920f244749a28c588dff1ea438d86ff213a060c3d590a10af226543a647ab805e1c7416f88f70fea1ff43fd879b0fb2237408f910b0cfe00240ab853b097e12dc77183d501da0ffc84746ff8306124424290a1213641e438f86ff14ea34947f847a99fe21da65a6874d82ae3b8a38dc1571dc603b4385ce6329251bfe07f8653222e23c443f847502ae127477183fb211d1b3e242909a871b1fec46e87fd05be194c1c68cfe8a47007c40440a38ace028a08cc7370231090e12185228d2f1d9450441bb8f0e06ea32dc7610cb519c63b08bb48cd707ac4ed4611803e5a7a185c38b0615181e8a38be08b7715b438541dd808207720bec20d02f916ae01c8b60846b083411a45779c422de22a1c01f228114d61cf94d4859343fc16444c7a1ea5b92073c24301cd0c8622d8056852f22dc1904245929e362211fc709289908a60fd82278a02546a0ddc70713bd06163bb8771183105ae5f98afd158a0e1451441638cd615dc790818d1f09040657f840102022bfc02b82850c0617f400f959906a2116c52c8d8482032bfc080805706be116c81b410188022bfa07dc287050a14dc142839d0aea119c06f8b8919560f1400a913b1a4a1244286895b291e196c50a40db9b2636da068c6970b761bc203bc0fb27460612036c18f2669013e0278401001f013c2b783c5002234949a08daf215e3c2c73d806d00ee003c1f88f9d27ee29742a1843b1f4654b47da400f809e4d0473d800f01a201145e38f5481a3013c9a08e7b1b5e3c2c03b8d251e9a42bc03487b50f6e43443fb8e330a6a51cc15b804f0ade0f1400a8d25001e256c5378f5504520c1c0e482b080ef003c06b846680db01b46928f4d009e36bc78580771c8e15bc9a08e7b001e29bc2e38f55261a501c50c809f15fd01de02793410a8639ea036c04f0ade003c036966b1f39) (ReplayFast.packedGroup 6 0xae41678f3e83ab13b447e41c7806e00ecb4a4117880e5b22054c4010b1901b613480f10515014e10082fc808b045c5264037808a014c01b80a903aa071c036849116ae322c6a18dd10636323a0eac1c7006e011417a81d5073e1d5c1d087650de6121424884a7181614340798995276a152c15a82f305e2014c01b8045073e0e74180820105a20a646f482ab1b850bce24981c685e3071c01b804505e2124437642f1838e0bd40ea8765090a143c2538c0a839f160c3fd88dd05a61b5438e867e838f01b417a8757038e14cca01406d806e01149a5405385ea349201bc2f51a4a011405482f1273201b46af8d41039e00dc24580531aaa31f46a541cf892e33d40ab8c8480db0bc417a857921fe0d5c17982f10922071c24b81cf03561d940ea848b094e0d5cb338757038e14cc17a8c7f00da328a1abc2f101520bd424b804503aa1d5c0e387650922122c29984a718161b2c18d81571a4d0c6e01483f50181024604884bb151d0bc60229333270503f602091ad0d32171a022c757038e01142999337051215bc17a81d50b864e945f74045a3ce4ce42b782f5015207543b28493092212141e284a700224d240228c77196a33bc66d8cd101fa194c2c583f105e1011699c933709260bd424884850ade0f14008876503aa129c9a4831b06ae02a402280d706c2344c1f887991a4255121b0d33905ea1244242856f078a055c18d435782ae347218dc04b193903f607e80ff198e4d9c66d42f1893a0bc217ac76507ee0754254840107460e7418d934b2076116c17a431b8802362a17ac45905150bceb338c7685e34c7c9a642e78b2659fa165c001232d0a7677983f5214d097618d8f971e12064c7d64155808a0fd43699545235e346a041c42f0a81000604181570001047e221915880030004692408d8512171c046400188ca2d34131808305ea0adc0008efb1da219540aa811f1d460d5c1658823103e221c47884851dda30cc3548edb06c23bda08fc263169a000412e811f1ded09760aa846505ea098c5a680011df619547688083056e121412e8eed1cbe38bc8ef86a8823f05541318b4d00023b44041846501fa0adc12e8e5f0056063408f87d5090a0fe443f8eed18663b6a0aac263169a000476882f51df6119404182b71de60644390815504ba397c173856108023bda0aac263169a3b4417a8efb08ca020c15b838f1d4500062328b4d01060bd417982b700023b4c2b281551d9a1c741308e531cea00ac5c3415584ae055214dc42f224105560008b4d090a3b2c23282f51da6195404182b71d36055476782f10d520c1c478887f0eba30cc2c38ec70f623a4a0aac001169a1214765857d05ea3b4c2b283ed08ca0adc1fc8ec7186630d424e887f1d260a6c4788307267e43bc3658cae800311945a6826301060bd417982b702aa0a74130871f0aca19541f684850e8239d40d8899f0d060b9c5c38a7711e2393472d800108561e6c72b840107ee43e472e932d1ca90e3e1ab838e853b05540418b4d04c60bd417982611cc206342428e610e823bd40d88723141905562328083056e0a740aa856505ce0984232899f169a095c72642e7805606345c3415585ea2d340418465056e0984730815507750a7617a8b4d05ce531c041846501fa0adc38f8eef0a8a0a7441187d90b52063426345a98106119407e8b4d05ea0adc08f802b098d151638f808308ca03f45a682f5056e0d5c1c18ea504ba3984015811f0faa21fc61983f71db911961738b4d04c6020c23281571d6511962d4846505ce0bd403f8b4d010601042be83c5090a0fdc2a28ead298e3aa407f9117093a31aa2f5d3830119119623285a981062d3417381571d4d11961738263169a11942a28261148915160ab808288cb0b9c5a6808308ca055c757446585ce0bd403f82630e82020c17987210322119453b438f871e0b2a2a0c5cd00fa44a49408ce2898f098473043bb84ae3a9218dc31b0322063479b431b9e56063c84142e5a5e62c32153c565054d08260fa81a882ab03f4015818d26ae4adc08f408384c62fdc03482f505e60b9c15b8f791f2e3ec413082571ece0d5c0418f091f2e013c0aa8fad0e8206c439096b082ab15840aa40839f2e3de47b38357009e15840418155890a3e9c9a386d321d5020e7cb8f791ece0d5c784804f1f5a1d040d88721032610b452584c71f4101a6179808304c20bd4027806905ce3c044cf82571dfd020e5a682f505e6013c03482e7010639a44cf82571ccd020e172820902aa020c13082f505e6013c034871f0aca179c15b899f05c634941f684010d0623c447988dd10fe1e7c12b8f5d1eca0ee461986d30b0a16a42a28f610bd612140d887412d623d8a172c15501060bd4179804f00d20b9c15b809d0e3e15941718d251ede0fb420083b9008e3ddc3d28585087646c487c8f5682ab098417a82f3009e01a438f856505ce0adc2a086551e0202742fb88d711ba19fc36586d31eee10041ad408384c20bd4179804f00d21c7c2b282b7010619544cf81550b9a095c77f842f0f4617da0aac2f505e6013c0348083133e095c7af408384ae0bcc173806904c23c047b8809d05ea013c2b2871f0b9a17dc5fb88d321ce437c1dd82b706563d5c4058dc704d6184c06282e502aa3d3cb3392db1cd23dbc0128585010633120aac06905e60b9c1308f01013a)) (q (ReplayFast.packedGroup 6 0x3e703800f006a0fbc72140359c0e003c9a083f11961003e0078cb12682002c6b3800f196200d40218d970b16390c2af80490036081442e881310aa0ee428e85b3060e098412b8df119e236b49ab85cf26aa01fc3f983550c9a0ad2024c00f25d232c2021c00f00a232c201ac0350a3e14741e88c750086390c2039112801f002c6b3815702ba01a46ec400b801e00a42b3804919e237348f38e430a3e146c28e879b10a621fc9e98e0705c6386c2e68411083210ac0058e3908e612147164049801e147c28e80491c0e011ca1287f50f3601be1f883d080930124721806b8c920542024c00f0a3e0aec3fa879b10a64f4c20a8e0705c6386a007ccb101e632c40078cf1005a159c9a084031c86201470d82e31c0e01240378d968093161428f851d0092086403583d6900b003c67887ef8a3e105443487eb8ffe5092007c2430806003c6f8802f0ace146c28c82d9043a1fd43fe887f114e554471684851c721c8c0c884fc8f53056c18283430f511fa6229805685230a4437c92c48fb70cbc6dc936e830301ec03e81808ed71c743b547d99dbe3bbc7768e731cb2020c765475b8eb647b4a4a47d584b258640d447d1924e511c65e47bd83da54423ddc00307c91ee63b892fc8f6f0dfc96945f9803e17e22cfd2830b3e0fea3dac4bf14e51eae56184b7157514de323846104b63a841438536806f00dc3db41d9806e0762046c03701190fee01b83fa8f5300dcb3d4279806e09e23d2c03710cd17e601b85f880b300dc02c47a3806e2f9a10bc037042d165601b859486d700dc1b5454d806e15323b2c037149d1d7e01b9642899b00dc26640cd806e0332235c03708d51d7601b96948b5700dc2d54757806e5a823aac03714291cfe01b94388dff00dcb1446ed806e3f22368c0372d55068601b81a08a4300dc29046cf806e59a2359c03721611a3601b95f48d0700dcb1a45db806e176a33ec0372c81198e01b92508cab00dcb134651806e567a327c03724f118ee01b95588c6300dc99e461d806e482a2fac0372675000e01b80028be700dc67445b1806e337a2d4c0371981160e01b8cb28acb00dc64b4557806e198a2a2c0371911150601b8d4e8a4f00dc6154517806e244a27cc0371081131e01b882a88df00dc3ed4465806e1d52206c0370a4d076e01b81da87ff015c13442359a7608d21fcd2d908f253921ddc28d0ce6046c0ad43a3806e50cc00e96ae8743079c926439f83da183405f8b71124d0e769458a0115390e3ea6d8b0d15fe13c45834361ac1a2bb21abc33f28f90c6e5348bb0860707dc28791c5250e1a340d842ff8d764b62122c4a909461214246824485eb30e4600420d8ae60834333887d0ab61cbc3998a8c85e7015c66742f196f62e645c8963d13990b362be90fe842b0004237821e82b70c0c00082fe820b04147ca91e7020a3e5478282f1059a3d0c15c8f97284a04147ca84010ff223543fe87c30fea214c15c8f97059a3d0c016856702b63e341718d7f1f1d056e0828f9508021fd443f879b02b63e4c549848500223e441f88c3302ba1e647b68f7d0d663d4a0adc1051f2a10043fc88d50ffa229c3fa879b05723e5c1668f43059e10c40518f8f042a10ec179862708ce14a417a804f0e3a4e3c27c815b1eb50bd6023848b1f220fc420642f38ff223543fa879b05723e5c1668f430ace17d429c83d2842b04147ca840105723e5c1668f430ace0b3c87c8461125a3d6a082c2cd1e860b3c15c8f9705e639b40828f9306363c14a1280a30fea08547c7879b05c60bd47c6862701024f4a18dc1051f260b347a182f31cda00a415c8f970ace376c3fa87f9042a1e6c46a90ff263a1524027871d21f63e3c17191592b523e32082c2cd1e860bcc73680290b420b3c08286270922013c1fa86d306360b846ed8f531f1a0854412846700e22c2a10ac7f70f3e1fd43cd82cd1e860bcc73682b91f2e159c1fb82151f19041616682f31cda3d0c248804f07ea1b4c08285b085eb0bcc73682cd1e860b8c0138f8c85e7168415c8f97080626542a48579009e0bcc7c683ef0da60bd42428f91001a1274602959117f90bd602782cf05723e5c7c987410e3a145c60c843108563c147c786f72296505498589810aad0bce16783fe859b349416684031cd90b3615c8f9700d20b32178d3411cd90b3e1678f9508020a241678f9502a2349417841518ade0542178c2b91e860b3c7ca80f31cda3e5c2b3828901ae3e341788bc71ea60fc4a0342f181e639b47c6804705723d0c7cb856701ae0fb488c42cf85e20bd47c680f31cda0fcc02382f3059e035c01282571eb61ee49b642f5a53a0bce06b82b91f2e3d0c0798e6d27720aec0148f8d0ffa0b8c3e18f8f27b20bc2034c069232d0b3e15c8f97059e3e3c21782f181e23c12167c2b91f2e03c478284311f260b8c2428f8d1f220ae47cb8491001a013a15cc2b91f2a098c7a196051cda0aec3fe87c30fea214c1328f05005a096c7ad85e70c8e0b3c7c982f1085a23046c880d708762efa178c2bb0fee1e7c3fa879b0ac63e3c1718f8d27a64f2401393b90c1a481c8af8630859f0aec3fb879f0fea1e6c873856307ea0b3c7c7890104d608547c692db09223d4c02786d301810b3e17184851f1a20f47c842b988020ae2166c15d1ef90ae69a08e6d02ba3df4155c0370c8203e460b4299859a) (ReplayFast.packedGroup 6 0x86c709815719522d3407680311ac2060c10288f6848701bc8f38243071a01bc00583c3111a21fcab381571a3d090e0378499048600dc64f42438016559c43f88f1006e002c0378023195a320488b8c9280df090c8f3802300160b8418984111c7a01bcab388890ffe46146f54411a3ce090c170841106250aae23483f50555104600595671102223c1e1c51d0a320f0a189c00b0ca6008c6548cad0da6559c43f88f10926316c65242e185c21e6c2468312880f147c28e95488627090c8f380230016147464f8e291c4a4d3c6fc82e30926382c10d8e1e85c3098412191e70fea123464f8e250576355a16ec42b0821086e215954c80df09846b040698436101c170800b1a4a1214246806919ee348c20988a90ffe55bc08240698016101c16e82e11a4a086c242848d00d211a420d831311ee1fd43cd82e31bfa147c28e82191c624d04652804700dd106e20380230016147438e8431082622a445287ff11ae23dc9c784fb1a7901a66a88e0f1a32104c03488f687871b4c1fa84c084370b7420382e10016086c70595671112220c3ff88a30826383c2498d251a3223dc6a8421b880e0b84005851d0a320b8c2e9821b0a661b6c20e83c3184e10c420d8dfd0016126420285e28837147428c85090a0e15721e1c6db083656444cb8217078638aa299c2e30a6618d69738751128514ce01181bb05c20b8c203800b0a3e14742998c1b189210c42f88501188a37f432485e3843238c2299cd250a3a115422b85330bc627bc50185f113fd178e28e85e3185a1c742808e1f1ab65584a1245e3813e2a1c2f88a828a6714140fb8d990e9e14ca10dc51f0a36147428c821b178a3144621845508ae314c4fd85f1013e315c0d98a7e84374f7417185e30436368c31a938f1cfa104a10dcd252ace129425181c30ea21b0c29984930e4233dc68a802d04361064686929b19f91c86ab388890ffe147c28d88f701fe35342408219190e4d046b04635a5e2387c6fc84930832347c2518d8702ae1b0c8dc8c9e8ba734942e945e38a3614646089591097e319a2e9c85d10b21ffc87294252ace355a2aecc5d150217c404f89fc89f713ec9ee81bb08f230b216ec00b080e0b8416e44fb8a36147428c8c2f184d0b7628f841510ca4394ab388690ffe13eca128d2505b913ee217851f082a2194452955f21ca559c70f848d1a46020c6f244198a3e14749e3405180fa147c28d842d2a9e0142203c0230016101c7018419195a08649a08e3c8433147428c83ef0431106601184071c06002c28f851d0a320fc402383d110b2224c26086d302ae38f42028d2c880f008c1718e17080e5194656440785c2008c20c83f51c7a15bc203441980fa008c005851f0a36147428c84fb0aba15bc71e86d3098222344498853119a106429c85ae89f7008c203c157227634b2170c4070046002c28e83f70802100c7018e3d195a158436988ed05c237541658d62880f0fb4005851d0a320fdc2008403055613ec36984c1111a22443cd88a318ea104c20344fb995212341c644138862557a155c51f0a3a104c42c84fb0556380227dc51d0a321b4c63a84c12aba37e2209c51d0a324394449956709821b4c7124407890a37f21c6c1571a510c4e6ad82dd890a355a155c3d1008e32a210cc6d31c3231d2028c51b0a3210b4aa940438a36146464c8ca5085a13ea01ac31325cd008e131803500ae099400580430aea4d841e2913b090a008c0288219190e055c67b42198ad2086415c874d1bc10866ab787f510fe559c0b4cd1f02ae327a028d571199a32dc66e88e7009315a41c6404384b6015c132800b00a215d41e2913b004601246619571199a010c66b4049809234f46a38d5b1aa255b488195a28093002c024800b0a3614640b4842d1bbe239c3908193040b1ff40d2c8a709f905a600581691bbe346447382dd032643320b4c51f0a3601f420988690f8a1ffcad188f70571014602b805080d31ffc45440518aea0f14009926d0c8e119c0d285808093383c6d38de50087010c4734035806a0144131828504b60a242ba83c5227603d40748011009212142a6806912ae46ec9be81b5291e01fc0b483492c92442436d83e92b6d05a628f851b0a3a1ea495889ab1176072c28a8eb108ae310a03fc28906a60d440ad8319146e1d543cb406985120c1416886f12a324dbc6e940498016099413180f50aea44ec0288281050a096c06b8519239601a418280492bee546c9b740698512179c3a5851f0a3a0cac155806908ae01fc53c8c4529c62f8a03fc575078a004414492a900e24df41a883e71b6d01a61958575078a004489d801f0512179c36d80690a9e174cadb83e900fe11e47e1407f8e96146c28c8c651512538c5f64069855615d4144851b0a3a14648dd93032b6e4b6c03487832c5a54c43838c5080d3007c1a983512932156c2f18c0a80a3002c132801f04c60a1412d828901ae14642eb85750b0200d417183c5227603e4009926d034a1c1c283962d0e7a2dfc024835322860d4431a94990ab501266cd8d45199637146e7807b0ad20b6c51740358a3e146422d84531641003e3c689868017003c0058e45007e013c01a8157196100d68fa800f8016391400781691961003e00783f71c0d003e2008e43001e359c1f680348087217cab64035aa8631d2007d5570017003c005929d1acd))) (q (q (ReplayFast.packedGroup 6 0x33e144858c816f13c459940038f16044c3248287024a18dc092828704c2096431e86490226000c3c586cb05121a4c2ab861d263a114422c85df071a0cac04c848b092e12442018d53016e56ac06786250b2d02de1a4916d282a0cac00f80b70036017c9e095ad07ad0a5e14b83c3178102de05b832b16de4a5c6b282a907af2f0414b96d9078700cc22f84e509e22f221c6c01f1ae61c2c01d848b0922547c189c0b302d656aa17bcab5161a0e1c576412988b24c72092c12508a2192437886f50d72467431e82650512007c01d848b09220efcac681292d1a5a240d0d16b19f10496324931d0de1044e32486990de20bdc09286490f161a6414196670686000c375961704b20c740ad811300761842089d4110f1654c41418289003e16a400d939d02260c0c0d0845117dd0bde09286990c920d0c17b815b2c2e126412c92df26c90bde3c582891ae64e7434c9531003e1bacb0b84990d6e00ec37b84df09050496324878b0d3254c413283472cce0d0c0018289003e026401c812b05d204946b995e12476052c9de875d03fe1a54b0b84590a5e137cb488a5713e904a637a825927c1016e3bd87bc80070a24189803900b611440018d73273a3f2c5db952f05ee04ba001c3130346067c001801f015e04a202dc6490f160a24189805b003e1bac37a82f7092a5a6c0d1819f2616000c36d844b08ca2dba02dc01f0d720dfc02d8d7286271e2c14486490c7a0fdc98e82590de21bacb0b964728260dfc22a801b1ae60a1c18992df0b52056a189c95f0f160a2438d83490626591a08fc5db023d0dfe3ac86bb0b290de69028f2f07e23972191c28706910c4e14186bd003e372c2da9307249e0fa400d86d085c33bf47a5842f1e8d05660ac932085bb14fc3df839285735ad415c8a1706fe2b6a15cc38506f10aae3498e6485231e1c9304279885a10c477242758a4e170a129c9cf04ea2d22121c6bb098d086e2578be880130024148421980121d0a10ac0090c510816004923283a3002468241bf801256720d2c0090ab10646004932682d300249484109801206fa083c0090f6503de00487d281db00244624031801222fa005d1692c5900260768009001600c42bc899502ae3252018c03101ee002a076c0090062002c0768d1501ef15e4037c3f721fd01a600f85aa80b7016c00d8039033e068c29040438bf21cbc2374023803e360c011854f0b1e4df4021872f0819008e6c1856d2a6e008c2ad40098012002c2bc90ff00610026201800b0012125c24581688013002444088550062002c2bc91e721fe26541f6806e8013147c28d851d2aa201a42398471001203dc29d864d07ae217442c87ad1126041c1f780ed0062479c69441078062002c28e8519098203b4683857923ce34a44ca86d91902343454582eb27820c1c9e58cfc81fb192c20640e592861d440d240518946094c25240438ae61ccc3218604806301440058579020e0fb424b80310a36349424593610922010c6948d611c4a03946f540438016125c1fa83ef19023254171804280a3002c2bc810707da147428c805109162a4c2488013002e03f434c86e70dc61b7434486930d66176c989958d0b72109453785bb0a7a0c8c595800b2d0e4c2c19782011b8903f60e8810680a3002c24b8031268203f424881091a5a385c0288e348213002c08383ed0922125c018851b1a4a42bc245825b0322042468c8ddf1aa2039470541918a36356c6918de501ca387a084c0511a020ae45bb8d1e81fb041c018800b0af20fb424b84910c92042407e820482131924537800b1a32383c6ef8d81005606442188109114222a43cd87c508324d646fa8da10b2209e42df42058fde33dc0288d5a834b1d3c1fc413b8a4e1712083c0ed001612440d8800b0af200c44ca813b07ee10040d284910916041c6408c95193e556c037410782ae002c2bc851b0a3a146468a8d291a46347c2038827020e21643268d07112622940ae84c109fa3434365871705d61a8a0d2c00b0922002c2bc8995034a00c209dc00b0af2265424883c50916005c09d81a5834a348c0c98104820f147c28d8107275e12044418d1510c60b8c68c842d2aa906960c78157194904ee00584910af2147c28d851d0a32297c5328a6114c618d41f082e31f85042628d851903261c8c27f40ed892e002a037cc75080e32a2018c00b0062125c65b40698cba041c9cd4031801615e44ca815718f1008e2ea846e801701a401880ed196e008c675800b00de33742428ce10436335c1718cd30432055c673934118f101be034803101da32dc005806f2aca32ea037cbf700de3492076c069004600c4675800b091a337432984932ace338443f871d11e219ec2028ce680df01a40188ce700160fdc20182ab18f100c61218485040a01bc011800b043200c40768d231a5a345410d82e31a3103b600583c3112a1ffc44688530076008cab480ed07ee0b8c1668d511ac60b746ad40ed80160f0c44788f326ba22543ff95690da60fd444988cd1a3608640118dfd1c0635ec6a68db318b608540848dc88063002c1218485040a0864369806f01da00c468a40ed84861214011800b05c604ec6528c99043632b2018c0230016146c28c8c951bfa380c5a680ed0e3a086c6a68df505be00c433f8183034a23e2102c06f23ce008c005851b0a3238f46948e310e3a) (ReplayFast.packedGroup 6 0x379c09e417995860ed4310415582ee38da074c1771c6e098c02b80e90ae2099401980f306420f0c0bb879726fa06d412d807f203240dc0aa85732b0a17542d894a128de048452b8b4b147e08cc36481cb07825a0c2a14155860a04ac81b901901ae51bc16a890904663afc8378f2120d605548044121a0ae0574766403380ae0a1402b81770aea0a049b191bb26fa388412d80f300fe0c8401987970242125cb1c848b23960adc17595750e1a02cc4108a4702ae0b3a090c5b10baa0fdc200805704b603cc1908bab06a20c740bc8b4b146e51a40ad83c1091a137c0598a47069500ce02b80f302ee15d4a4791bb0baa187416586cb05020fdc200936326fa38840da825b00fe0c840198d79068604840bc80b32b56295c1e0861082f302d4a504121aaea37dc0bc899b091a056a019c05701e605dc2ba948f2376175430e82cb0d960a041fb840126c60cac9be8e2104b61fa403f83210bce0d246db81bb062a456c1b88203006631ec4ad83b4806702d49118033052e3c5c090842d150a529461b94ab2da65b9a101d5ab058208045e0922314a506ee02b80f3064251a405583c109be0c4a0bbc17700ae06ec34f82aa837705dc1e083f708020cac02b832103660a14a2185fd0c06096c3f4807f0bce099400f95bf052a5664140813c82ef080c00f85fd0c060c8420083f70f4a06ec1318176852b12a420f872482ef0b440bb41bb8c0617f43d2848b0375080e00f83210bfa180c20083f7092e123437881bb842e40ea09ecb5d04365afc62f407f892601fa061c2b712cd01fe24880570642030c03f828504b6179c13182d1060a04f428a88bb14ae2b1a09ec11900ad031ea458603159e13343eb407f8186015c07983210aea0fdc249811909220f042428515237638849be93632d6e490427084d3152a0b2c06381c10396017c1429443018e06d419584e30bce01fc3d48349056608ac4ad86ab027a2dcc5c08a39057e2eb209ec919168e47da061c13d018612444fb413d89220c84061805703660a14229828126fa02d40f984e304c6462424989ab03520b44182817515864dbc4cc91d712322fe2061c05708a615d40d984932376030c248828500fd030e0d991bb0baa06d4140938d092607cc05a91e10656138c19085e70c3a0b2c14280c306865ba40d486cf02ea256c4cc86ab12322fe4b698b48818702d40f980c30691029e0e69538814b17d40ba846a81431b4c23a40818056063c16e4059806e599c762403782ae008e01b8f87004601647a084851a4a12441fb83eb009d016601b8023042612440dd40378046138c8f3840117ee15bc9a084910c923c0c5378f4108f639ac740804f1ea2194c2b48e330fea1ff43fc879b10a61f0c46a80371f1235fc7c082e31efe0fc43cc403780b21b2c16886be8047008c1318f8901023e1c2af80371e06599c7358025006e3c0c7c2843100463df40b187231776095c7ac408197ee008e01b8f031e823e140118f8901463e041718f7f0102189c3248f872cce009c735408180463e247a080371e063e1405080a31f020b8c7bf94250fea1e6c0528f872cce39ac9dc93d301ae0202052c0231f123d0401b8f031f0a02840518f8105c63dfc1dc94250fea43443cd8567040615bc5378a9326823d4400a8e6b027a162ca5180a5246a0f4a052c30721ce173c9aa87f106aa0a5432682b51ed5008e01b8f03014211ec7a08f850c8e096c7ac80a71f0e0b347c080a51c6615a402780230d1606d2166c57501f24d8a052c7fd0f861fd442984090149029e05093f100263d64b028e6b006e3c0c23d8f411f0a0aec3fa87fd0f36214c3e180a71f0202962168d91014a0202053d6051cd60b8c9f195a91efd028601b8f03014e3e2402b825b1eb201ec06b84031cd611ec7a0816301421f0c3fe82bb08023e1a053c4031cd63d042b3840107ee3e1c0538f7e840f058c0d88a1a806f479c01b82cd263a06ee1eb804e806f00dc7c091e71f0e3e1420183f71cd63dfc1798407009e1bc43698207269e126c1328f8908561c746c281bb1881101e1fb8f7f080639ac8f38f8709163e0c103883c85e7101c8f38f8707ee3dfc2018e6b04b23d64103883d269e3e0c24d917309163dac027899f1ef9081e8f38f870806081c7354037a3ce3e1c171808b1efe00dc8a584230a9210ec4ca8e6b040e4f4a01bc2e31efe479c7c38f8505e64c74667804f1f121c7401b84790de20fbc3698c190376302a179c2e31efe479c7c383ed080639ac02382f308762324103c85d0ffe0aec10342f3811600ec07886f702ea06cc1798f89003e0b8c8f38f871f0a456467c8549083e122c02786f10da61c7463184b12b2a31ba203c2651f110ef63398498840f09847a040378ce63e241038e6b006e1262103cf83009e081c7bf83f7059a16841eb42078ca616141de855f04b23d6410385cf0fda216c41e440583ea4b021f5c4031cd63dfc369856107c23e0a1ebc67305a20c141eb43e1907a43b423a43d78ce63e1c378935287870a1402b43a7a22a0fac2cc83a6871b007c34786a123a10aa619f8afc82e334942f640ab83e64a1c00f80ab02e206c2138c23b04e106061df8738819712ac0658466824b1b4c01782df11ee473c3fd853b11ba1aa2089c0df06a5001616d85690ca6316426288f111f621fc3ff800508ed029606b81810149)) (q (ReplayFast.packedGroup 6 0x497c89f82e50aa658fc945834d84fe2aaa1a5c9c100ce2c22193d53f15690c6e0ba84e32ac50c5633b85b685f320d44778269023637b48cd8001051a4e0210ac6730ee2168417c8214860b05cc14f891685f31a9437542f38c1e07a4a7d8ee7109a0fbc4d040fb85e6116457f80fb2c390bce81b80fb80a6044c20180fb0de2124424b825906be311c348919d05e632ac3c7903f18e614d4b4542f3963a57648bf40fb80a6311c02982f327fe1bc424b8491261632ac07d42f380a6044c1fb964b29a1077615b87271ae1044e02986f10af2125c2458699263a4d841e284910026005c08982f30f1e0772179c6f10d2646740ee8751163a008cb2a8eb107f2342405981571d7d077637986bb2ca9044e3788491092e4c7434c930d27fe5a1c07dc1dd143500d62ba8053006a0c8487f913b02264c3450d80fb0de24ffc62384912d0e077618d816281f700d4089878d0aea0c841e280150022349489d80532c0a077407d83472d0e1bac179865b1d1e2ada0eec32b006a044c3c6857506424c341e28017002a014c2f3864704b61bb4b23953126be025c1a485550bfa035c140822903ba120c1aa82f9179e300cb3196d3169d0be62ba803506420f1400b805302261e349af85cb00220bcc9868a1b21fe5814692913b215e27d41bc89f9031a43cc7b24113806a0c842ba830505f2191c1e2801102260d4c9be80df100604646db8444860b0be43238575006a0c841e280151a4a44ec14283b32d0e32ac06f89150eaa196c4ad8ab685f315d401a83210c8e44ec87f80532c7e0b248c68a1b299e008c791818d20b1044e2868921020332ac0894035830258142ba90ff22760f140088013002e00d4248848b02021d443a987330c864df42c084672b720fa414284a70f2e342434c86e514662c748bf4101806a15d41e280110a4a1b6c14480c9206e1a4c33e837f0aed00d60298101006a54c417a40358aea00d4029875105ea44ec378832b0f1e1e0c3a7810105c643fc1828485094e0be40e59226860b06c41fc9696820315d41e28011006a35f4323801700a60fa42a7937d0c7640da01ac64708ce15d41e2801700261b6c18287532b6e175c2138581006a0dcc08043058db6191c2338575078a005c0098d252276014c14283050de240da182c0530aea2eac4e495b70bae109c2c0935f0a0e450c8ea42f386fe1baa173c5f10f710b7e3e591ea819b033416ed3dd04d10b560df88b8859f2bb455a8b0d0d0e2c2a127c24f06e10b36a08861b0c3e563215fc6152ce10af61308e82852f07b414b42b38d7a0a7cacd945905020b9c8ce42ab92120cac3404045a76e0114a1142a38066349214bc775121e1ca214ac5a7024109b655a8b09161a286456e92fb03be09b213aca0b15fd09b63b885f10a15090e2d891ba848309b408442338862286a10bc567119507e618291d70de2205a09dc105291a0b4c15e8fc082330d3c1a8828501bd032e0d88e751435031e06581190a1a032c0d981f902760404063801f0bc2180c2fe873717a2302c048873f20ce0e148eb91db1829032e063801f0bc2085c39887370195085e39887372385031e32087350e62149c00f8737018d04ee39a873107da08cc10b856b0275085e30185fd04660fb400f873704821214b028d25092605c410b850d13ea111c49d42418c0617f400f87350e62143436d84490c9e302a119c01f0bc21cd439885270ad6007c39b93ab0999002e349800a840702fc09c81688303191c0194179892e008a028c3f70916124402840e5922a070c8e0801f0642039434d915d052105de5b4834d0045039600f850d0f0e0c840c040cf8a020392035cbd515fd014e324806b080215bc0bb80cf0f1a014cb43950904e9014e03584010ade4d840bb80cf0f1a4c341e28017002a0544b0d8a6f2a6a4c3c988849109161a64a8d91fd2db6070c1458327297a091ca3b832f00a5033e0bb84010ade0f1400b801308ce1b6c06781512c3656dca9a8179084d06ee3c1872a82f34b9c5f741778802171a07cc77b0eea31c2054c7b50f9e29ca035c40106b601ac37486e10dce05dc07c84010ade0f140098d2526c244ec8f385a10c9202a4b0d85c309f209a40bc9195084e1d9412395b902b6256c98681bb050a56dc50396448377256c0ad86cb051632ac55a84852a7e1f640258e491cc2393c4978e4a82f344f412a828104fe119c0bc850109aa09020bcd70108c105de200856f078a005c00881770b2235f49a482430b8905de2008a6d01f210042b783c5002e004c0bc835b0f0613e40bb872b0e0a109a0bcc0f90802033c914871a82ef1944adc95cd122a58ac230412d85be04b402c40f9880218fcb1884010c7e03e20aac283138d04f626c8d990ded02de2ee8b13016e2ce2090c04d214d045e182815b0d1a0c5c15a40e9a12642941f98eec816b02d42ec84ef09da301a05acbff157a304a055c2d905b6013a03fd2bb06a500ce01980e90546098c07483c30066015c0bb937d1c4206d412d80f300fe0c8405584010de215ccac28665016a02cc1da9575117637dc2478201224a072c3ed948c816b05ac09040ab80ae07cc05a8281239642ccafd90bb1b7208cc09e8117015504f624b86f081d30f0c019805702ee06d403f83210bce03a4b1c815504c609942b880f5027a57ec7969674827b4dbca2181790ec6) (q (ReplayFast.packedGroup 6 0x79425f83c3160d01d614281df0e0e0fac44e81e516fe01d40bf87e928050fae0ef81bb03ca2dfca01845302fe01d60b4807482ff2c841448b3b15ee1dfc0bf8e7f075a213443d816927d6102493a8281154d05a623c94ea801f4aa4271836309da05a400783af07d60dec0d343eb86c605a427184ed001e0dec1ebc4bf03c90dee383889c869b033c1da8af2801f26f404f89bd160a003c22a8b35069a497c57a434d80ce12fc5eb81e506560ccc8a28ad0801f26f45828067003e2c7c23080bf096a037459490c724be212c57a837b069a0794349800f29fe55aa1bdc37b15c6180493f416989da0c840ef845924be039422d8b3515ea2ca422789bd072a04e458f809f017e565c0c4816886430c8411e43c380ae20321b1c3af14460d8c0f283c3097e28621e1c45924be116c2278a25142e268c5c18a1c86c70ebc511893507862864af1836287870ebc5118693096a287c0298070876b12dc0f243af89c614a427994fd0e0e0ebc934903c875f18041d784bb0e0e28642588a1f08f213749f58453236d0ebe1d7805714310ebe2948bea86ff287c0678a2085832ce40678b30834f2c1cb4980cf1609068e6f193a92439067e59396b3143904f628b8709044a185c48241238d7a1a641a1930e821703c40858123050e4c22091c1a7024632ac9bf412382162d7c0cf81a3015e00e4231801f2186048c0ed410b84c2068c0cf81a701324c2c00184630216125c3ac876103661adc35e8697217a048c435827f2a66123409e80b70582197a091c01f0072048a085d1e7034e4c2c0018463092e5044375878f1272042c43543638a1a0c84934435b8e223f321abc28900650d560008c4683b3072c0ec41d3803e074a127c711049d03e63bf80f883771a4c0dd434d83d20d5a184c52906110c3eb70846680ef01e403b430b807627e217cc18306150b5e5d4840c85930a7c6b740938bb6024a107c20f0ebd09c616b8f38830b2c2413a89b514322bfc0c295a5153d09064c4891f11be02648b3925504d107961208271155607941b1427184fe09020f2c2c9144e09c45a281e5167a0be422c8b1925162d0217cc241061e2c2c05e8271168a09040f28b3d0c4e1dc41aa8b668593079459e95f1048109c60f28b3d24be090658c835b069a270c57d81e5167a09c417c8b41168a17c41208dff05910d6e13882f904822bec0f28b3d03d22d045a285f10efe4b2c1c38ac3089e2c944c292f7121223a44b88945166d0d360f28b3d08b6090217cc24103ca2cf422d81e5167a144451382f915f6090402b83852d322b0a17ccafb03ca2cf4288824104e22d0417c89c32dda565c164c44f16490906164834d03ca2cf41648511144e1e1c57d838506f62b0c5748709243e0904164c27115f6079459e8b4506b60b2496583871586143c0f28b3d02e607dc8d481ad2ac602bc2814365a4a652aa1a6cb1915f609c45a081e5167a14445139213109a1f3417c89c327de5ae217cc1e525522cf2164cb0b15f609c45a0877f03ca2cf45a2835b03d20ebc42588e5163217c4a55862f0c1a0b245928457138509c657d81e5167a09c45138511168a0a0c555828913860be41c38ac3259602f422c845527de2c94ada861306562424ae2924685f30a244e180bd03ca2cf42888b450eea07b41d7884d0f9a11641d08b0a84e32c640f28b3d08b22bec1388b250512270c0c196ed03ca2cf43c88b0b05062aac70487c710ea0f2470e8b2f12862cda138c1e508aa2cf2120c1e50a1a2cf20f2c2710a5207949678b45144e0904574834d06fe2d0417c8363850a270a17cc6fd02ca0e0c3b991651b561f848f580990bce2b0c1b28363115a22bc11d82f886ff0a1c1a6cafb04e214a40f292cf168a56ec513424184e214a40f292cf168a289c12095bb15f509061208aab04e214a40f292cf12da25a414289c305be0c3e1438b4084830794138827f05060d6a0f2c271144e14a41a6824115f607946ce82470ece24649258385158652e448441e584820dfc0f2828a848307944e1837f168209c4513827f1556260c58c41e5869a0ed41428afb04e2289c0f28ac323b62c620f2c28515f60dfc1388a2703ca14a41a683b50c0e12ec585884522ce0a0455583c305022aac424882d109a0ed41428afb072a08ec8d591d3297205841468ad7061e04dc12043c3a306114c59243b5850a0cac9b78909236652e436286c10d390d365748b1906fe2d041da8afb050a270c1388a2713060d321dac271144e0decaf98b1886ff09c4513828913860a1c57d878106fe2ba41bd816524062c621bfc28715f61e043008289138609c451395c30e121a7cabe8ac30a0e0e1459b8b1902ce480a138c1b3168a09c45a083b5050a09fc4e18aab03de0dfa1dac1b3168a2bec1da8ac3070e262c58c43b584e20ed41458afb03662d1458c8f1313164b2c1828908876b2bec0f88271168206cc5a2828115560dfe307894116310dce278947884e30a244e181ef03662d1458c8371115a459c1438afb06e60a0c789898b15564b2c1c380bd15862424acd829f044209c4ad643738a520cac58c828715f63c4c48c8b4509ca2cdc860903a86e31dcca53435b96822d1457d8a270712078c58c84f70be2494c91b42c98b4e035ca01807300ce144417284b5165e143c0678b372c7e17c42758ef30aea0b221aac7950b4e) (ReplayFast.packedGroup 6 0x5662071c3c701c62c8a07cc0751676039625e81e480eb0acc0e889c1162e0ae4154834b19562be40728a250a224c3489f8b432c1e03e43a7844f00ea2c8c5b68aa928322b9c70a93a91075039615c81d105520d2c6558af9072a27040f38b17040a027c19080e5089e2cd45968b2302ce080a15cc50f0a1a0ae2154c2a903a2599215cc20514490aa66558b1703a227041548a25040a027c72d82652a0649fc15c8ecc85530744655828b003e4c34b078ebf26fe0d4489f81b122da0c0c115875310d508165a1820505820aa459a42c183a2270458b809f15f24ec45a142a983a22c5c1028af913820aa45738d9d05150aa604f8990840b07f40e889c1231a09fc55480bd05524a341a28ac115aa497c5a1838b2a36138c280820502ce2cd2154c2a9158246340e882c11686143406f950285830aa4560958115aa09fc55482c1293e2cd2160c1e50ede1ab409b81d1138207840b386fb097e4eb4584844f16450aa615b81fd122a2b045a181e50fce12dc59a80cf1659074616782a903a2116c21c42a9967612f40f281d183a2116c16041d1967607442588b2d0d764c441548b4285830a1457c82c1158209bc3c6930d2b9a08a48fe8a2516862cd427192a285830b04167c28515f10b0634c81d100a61bc2154c2a90567003c58b42a9874a492c48c837d070e3fb456082b315cd09ce19583430d322b540ad86b524b107460e8832b08b62cec58b800f12310746195826f08ae2c8c58b81d1113e1e3498691fb045228945a187a1166909be58484bb167507460f4884f0762451c3ba8b3b2b9a2d0a0d6c1e309d24eea0cad16704de09ca0bdc6f103c905a62b390ac827f47bc8bf413189ee25ea084d4712d71038e205843c818f1cec063873c80f3078404f82e6801f003c0d98078818706248c6407989c601e4655800f00f2030c27884e3016e05d42658abf01c60cac19e95c903c9040e19e81e481c705d40fa81ad01c638ec085879313e6099482d40e382ea132c55f83811c76561c5724079818613c40bd801f001e138c0ca80b7137e05d40b481d102560aa416080792c260a9438995c080f3038c57b877503da240c424884d111620b403c40e3826204e417f8b2a80f321ec3e686990f162bdc1ca81ed12ca0b3c22885bd11561264a028b21176e591c1df831f08d22cac05f86a515a6102424f810901c610fc95f813f247249d42c483cb00f2040c032879c859f55fc5f742c18d321e2c19594a90c924692154c0c309e2065415483d7160d0aa600781d109c605ec06184f1032a02dc0b48af70eea26fc5bf8451164202fca5080990f7907460ca80c309e20b1c271800f02f602dc0b48af70eea26fca89884d0f9a21ec1418aa71c12214421692751642019c2288b0682d32bdc3ba89bf03da25944b089f3167605a455f82c72a2652ac42587470c12182c47289792b1618bc33a867917d64ae20b4cb3b13e626fc095816903ca1a640e88af703da54548ff9613065656f4a5441d19676183c55381d11b3a584a0e8cb3b0c1e2a9c4df89f3025605a40f2869903a2367457241d1937e2bdc59d87752a26211441a812b2942056c04c828d264606e498241698d962bdc0f68b7f23fe1d1c0b493132c260ef49384195818613ac0bd800f261a065403a834d15e901d60e8930d03ca01d415482c1137a033ca0642c183d217c498681e5097e0e7c8ff874712f20b3c2278ab885532cd406792ea80eb04ac03a9595166901d609580752b2a26f203ac1d1073e4c340f284bf00ea2c142278b1e83a34c349b7812b03ca0cfcaca8af4832b57fc00740c382f6003c27189c501864c340f28cab15fa0aa40ca92951685065698681e5097e0e7c586817f889e2c9a061c00f016e138c0bd817f018606260fa81751c76042c0d640c382fe05d42658ac503ea11fc71d9157035a4a1c13082590e9e22ec26e848f018505fe0bf8b4303122cfca4b84bb097a4ad458681e5069224920c4cb3f0256525c25e847903ca1a6424c417f938a406457e8b3f292e12ec23c92b50d762c34956943b073e2c9a0bdc17b016e0c6c007417b801e116c98681e502f612fc586417b801e138c275930d03ca116c0bd84bf160905ee0ba956280eb04acaca400f801e05ec03a845b02fe13ac27b818906fd05fe007817b00ea28a42768b39058208a41da4075801e05fc51484eb00ea28820bfc00f09ee13b459c8075801e05ec27180751956285c0bf819506720ccc5088123142506564d184c306fe0654512839f143a113c0c4419589860dfc22c8189896a28620bfc4c306fe268c0f2817f144a11642598a1882ff0cfc25f839f143203762278a1c80eb003c0bd84e309ee271404f8075195605ac57e84c3058227140bf8b27096a565c5868459168501d6007817b293e003c27b89c5013e05ec57e89c509860b042718075031203740b28aeb242a22ec0bf90f88313271405f8b2702ff113c25a8b0c81bb04e41ca81e1020e1f1c3ef819502ae037203ac1e114ae06246ce957312e22ab41468ad9255a4d6a007c4e3075e0d8c00794750e0e01d44df929f02fe2bdc1bd8e7f03120e1444e8d9d2ae62afc0f28aa7051a0a7c05e81d115a50dee57b8075137e027c94f95fd16764c8c90981b9109a1f943e681952d7204740338abf160e1a7c02b874082ff0d8c1d7800f09c651d403a870706f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2094194834881e3031414280f10692023436d80c917de05240d381f317160a0498340f181ea023408980f1018a0d0c029961717de069c91281d71d6212349b2815a83af072c0d784932a1d069e062832b050a0234079811300a62fbc538838f0d76126c14480752c2e010c0eb81db094612140d341db83961b6c221923f05521454b4b80b30be20a720ebc6bb09363ac45e681a78bf60a7406fc0df29ad044e06282850086014c04680f30226075c1a985eb091a069a0ebc113011a122c0d3d1091815044e69780c481bf01d42f889f312322bf2062c08d280603cc029808d050a044c37884910916125c34c8bef001e442419789dc811b014c06283d7011a1e340eb40c588b62bfc0ed828108b60a1422b94b703f614a414481e500ea2bb45808a9f034e1ddc0f480c5130a037c48a82e48453014c9ff41db8f1a023402981d785721bc205ac0530de502360fd808d2a3602d4074c053092201c205ac1fb011a546c24281fb011a546c3c686cb008603c422d828508ae03cc14495cd0452014c06b81d71a4a1244b249647056e02d407482750502116c1428289052503a638c837906ce1afc32980e9009a10bc1f7908c816b0a0422d828508ae0cac05a41d780a602343c68043050203c40fd845b08ae15143dd83e52c2e0f8c0088a3081af0f342688423133a133c0ed8019003a0b5a05ac28900ea2bbc5878aa105e62bfa046c28506a600041a88043050203c422d8457058209a487c808d05d22e849548493016a0db406b40b58512171c14a9692811b115c07882850502010c1a9800104d243e416082b706a202341758ba1255202d206bc0a9051230a45ef963f2cc6547474a40b588b602a414485c701e203cc06b849109160ae473a825d0e9e1364167804d03ae0db405a42cf85120fd413a42c1850a03c4b198352857312448fe408d88b60a14079804301190a5603a800f052a0792046c08d06a50ad62f88364834f2c0420581a685670b6ca7342a9967e12ec5864273a5361234758418b8b0e0fd40c5426f80f64acc6e3426d89ee0d92127cfef1fee10bc787424da6ca411415641638362032c50d815d02c509261248d488487291c17e42058eb21b1c9e68e2b049a0ad20eec24f0401065605e88ff0f7a065442241cd801e536a0cfc567285105460008352820319ac11c8b5d04360c245ac835901c1025e306809681bf18348b09220812f1ddc319404b8096121475e408181fe0202039c4f32191015e05e95b48087010c0a8864700ae172402b864702a21e1c37696872a81015e0a880df0f1a010c02b86470596007c2ba8ccf0b024c34b1891bb26fa090ca47913b263200d41e286ed0baa581c35d8011002a025c2ca8cab068e1184242872708da07341bb826d002a01cc0ee837906160c9c0258eea81bf037c24880430202054206fc04301be067c0a883530f2a0d3c323805700860b2c00f8575199e090c9f88581036a4df4a4784610eb240cc18c8011002a165422681cd063e120c4ad85c700e654641938eeb009639720cfc057007d054632380430302119a08cc3b303fd015e02b804386ae15d402183c5002e04640a8835705121b6c02982cd2b6e1bfc2c04151833e04641ab857505120f14008913b00860a14b33832b02a25a04a80937d23760fa42ea83f9239602cca6d8a6b0976575a0cfc11906ae15d414483c5002e004489d804305960a1412d8491090a1534a0886ff036a4df49b1819f069208141f483e708963ac40e581c3147e1ea2102c357051256e20cfc3570aea0a241e28011092204642a69411002e1bfc9be9363090a010c88483e92b7104661ab940300870a140fd80432a360d4c0fd80432a36010c49085e706560a241ab8285008601d4667828108ae5b5c01a800f04b604641a894a123762d2c52b41198b8e0eac1b0908080870a242ba850d0eaa0a241ab87510a1a46ec2ba83c500220a14b33828126fa115c1f384910a9a59242878501092600d424284e30656179c0ad8a3702321aec021807505260c2c31788e911d621ec438884f0866067c20583c91651010e03a8a9d141e5b5ca71400b8f06002ca5f94c10d72010c377400b803e178400541d1848e52f20d4c181094103f69168a1a81f3246451140f788ce1c6c07e40e383ea101408591a880eb01d459d80e501f22d0c0e889c100ea2cec0f78b1706e222cc45c90c7109e038c512809f01ee378c57c40f783a2270413f94ed1551038e07b8af903a2270403a8b3b03de03e45a18b1706e222cc863826f1c122aa400f81a9236a2b040958273166a0814071894f208654941ef8b6e84e71a64095815b0a123674152849923ce45f49b2426f81ee2be403a8b1701f22d0c59d809904de2cd428494a1236a2b02137c09901c606a603a826e81c703dc57c81d1138201d459d81ef01f22d0c58b83711172213c456887503522b04095950f040a44e40719524840b07444e08075167607bc07c8b43162e0dc4458882d165a04e4139820380a6311a0d4c0f925c62d0a07bc1d1138201d459d81ef01f22d0c58b83711166431c456887511721e3ca9981f52a2e31cc13f8ad515520e6425d8137017a03dc584945502c202640d781a90a12122459a84b11c3a2cb45919033287503e603a81d1040603e44688466840701d407c869303a2007c1018a5508cd080e3d185750bfa) (ReplayFast.packedGroup 6 0x278c4f281a300fe27ac5b1884d10f608f44f48e1d02a901fe19583a50d7a0d0c4e58385075221343f2863d00fe089438389d513d213b43db41a393c6269c3c889ed1bc613dc42681a30fca27a40d686bd0686272c3db89d50c7a44f20d6c9e913d6250c0d641db8122076a124c01700d607c65fd90e1180d02a604880a903b74a5458340a9812202a4583418ba26a2fea06dc1a7160102a622a81f1074a1b2ca5b8017134a2d8c42687cd01b60a0c05481ad03b6062c04f806a84874c340f241f183ca07c43c5958e83e30e9435e94b70d8e1d4400b8c0b08aa079489f89a516c621343e681ad096e090a0d6c4b713cd024629481ad04b6302c3638249035a096c0d98090835b09240d686492c1106b612e891909c609241d2826c812307c43c0825d0762213445a8919049214a46058091129606b42798bfe84db191ca81835284bb0e9419594b704b71924b394249961a14a41d28249296e3c4c17a4249874a1e2c35e824906562df4324937484932c3448c8f1309ce2ffc5868f130a524ad4a1b424398122ff40d38a608317062c07042338ac6157c7f3421f802e119a0d1c1e32762068c1c4842f106d087600b8460840b010c00b81810a6d075e0eb91288333599c74281991fce010c0ae8fd08333599c742819907ea014c05141998332124410f8199092e15e487f82051e1906660298fe9043a3f8c38e8199043e12642f387411fc2194cb338e8501461d1433d8c1911e223cc378879b0f3e20f468d8fdd1f6e16741398824843b124c10e4199acce3a142468198843f10041fb8fdd0146157cb338e85043a125c246874507c23f8210ed66703323a12102c0991fc606c41b482328147087c10e8099040a416402182cb0145087610e8f28843f087c082421d840a41640219087002e599c76782611fca159c014821f020a042c24b969b21120adc174821d092640b43fd908111ba1daa10fd66702ae3b3a102d66702ba3b3a100c181007d07ee32382a283e7124c082419982ae04120bdd1750237475c0bd40a39e52046c7f29087284a1fd43fc879b11aa028c0cc901d2cce0b8c87c8ecf20ee10ec24b804713ea0f441e99089093a14e448d907f090a42020ccd4250ff2235424b9089271e124c84040a3a84a1fe446a87fd0f861fd44298567005a41e402680a300fa17349ec8393082a0a6c2fb841703c2059c306819925ea435a0f5d36f065e467462a41dd83de4a9c89a41db8ef657a449480bd16a1075e9c588da8357168419586d90dea07920d4c71f0565031e3c380c6834f027c950418b817a02fc5a840ef8ac64dc202cc1a70302014c02180ef0602062c2ba910d0bfa0d7c56193c5122a070c0fe832516d2008c02c86d302ae3b020d3c647008606040d491bb002e03bc180805308ce14bc296850f22ae069a0d4c0170302333c02180ef00a646ec2338cab060206c40d3c1dd03f103be0c081a7003e010c17d86390c8a18040778630834f069c345872f0916005c00f84910aea4fc423384610026245468b81c1038a137493687570899069e00b85750086160412d91bb08ce11842aa968705f61a8c1148bca8317062c021813a8317125c0c5413b82760a6401182d905863efa0c5c0431e5904b6096802282d315a40b4417d803a004c1244135826604d43d341498e3e067a0a3d3b7000209a20a1d6f52911044e19586f126dd032621084230a925bba056c33923b5023636a81e480db0e2413640178226032400b8453011a0a140a3806d05022bf45778af72dae050a036c053002e01b4056814708a61bc419582812dae513a0a3c28900e9050e0f58940819301b400b805302261bc4a0896170191044e0f280ad00da005c1fb835700a6023436590711a5e03166db903a815b01b400b83f708a6014c0468289015a031452c81e500ea40dc1e083bf001e044c072833712c62c845698285083e1ab41a88b330816469c83089d115c9044e14484bd13e5037e36c8620818b0314056c06d002e014c04682890de25044b0b8075015a53442f880c9292d02b600b806d00a61bc4195961728220fdc04682890936549453895910396070c0a3814305ae57743c780ad01be138c0d785fa81eb4be4b3c40c9850a0322079cb5514fa460c2588c1a81e310bc77040c9835201fa049c11d143501b600b83f706ae01b424881d3250650f4062406d81e21b2c00b8453050a0d5c144828101920b2c03690f9003e024c2bc83f700a6023407983c10922122c34c83490626547c0be946881e30a14064808d09160f741a840c985020a140468093092e15e400b83f708a60a2406487970916198c35183c101e2095c078888501e60a14046903b221250f42cd89090eb2184412140f18502114c144808d050a1e5c331801f05f60314102943c819315e400b83f708a60d5c029808d01e60a24365919d078212442458699043e01b487c84d906250316046903a8127125c24891ca802f014c04686db1a4a03240628043050a044c078931d0dbe12442458579092e1a6434986e5078a00440098017059a187407a836b029206ac86e8d89265e024c140926706922b245574149811a1b6c16686e50c3a1a4c36f828501e6069c0e581d70292564429e8da90f62110c2708711016608048408ecd1fc6062c80641d7811a2fba0d3c285011a1b6c06480f506d63ac42a08093089a)) (q (ReplayFast.packedGroup 6 0x544349800b22f21c0c38282310536087a118c6932d0a002e02186470015089619c891884231f2c295420dade6068a102c00f081d069e0f081a683b30004ad341d38c8e4f820e1c5e709ad030e28280c2836b070c0ec41518302074a08ac0c71019044e2ba864726c5026e007845c80131ac4004407782a2450a02cc02b00ed01161cf809a807f1b1c022401b8302098c00d803f00b1031e10682e48037098c089801b05621544a3b86470086031c5b286f0818f031c0c09402818f044c00d82b128ee19b410680430cd24c3c5b486470086031c0da401b840a045400d81130c8e0ab411b823125324df2106c1fd05a1044e0c0864705ca0b2408981fd041a08b42ba948f0a620842106c2e505d20b2402193ff041a089438184aa844b0b94164811303fa191c1168224841b199c96b820d0a9e0892089c2e500860ba49ff82d10226199c48a92d685a3010c3ca9156822700fc02182e523ea0ba49ff864702260b4416995191d810bae1eb96928593010c16442e9808608a4606422d845a073a173c6210db21b5c85442e58c8e060410f41f38d7607ca157ccb9157d0ab615682af00364fa2161c9d9058504060268ef707e2425a00bc0170201007e00f847c85af005c19842d3802e0c9a07bc01701ed011600f8044830b005c0c242bf803e0afa053c01f014d0b3e00f8b6e859b005c1ff42c9802e14da161c01f0b3d091600f82448583005c1d142b9802e0bc20e3c017038d0aa600f83fa80ab005c02a42a7802e21aa151c01717490a6e00f8bb88533005c3354295802e2782149c01f2a3d0a2e00b830e8513007c9314285802e594a035c01700d50a0600b941684ef007c1644273802e0be2136c01f1c55097600b965884b7007ca224239802e08e2129c01f12f9092600f894e847b007c7e34225803e522a10bc01f2b1907fe00b86f683f3007c20f4127803e049a0f9c01f2845076e00b8f44839f005c1454021803e00820d6c0171375068e00b89ae8337005c4db418b802e26c20c4c0171345055600b89b2827f005c4dc413d802e26d2096c01713c5049600b89be823f005c4e24117802e118a06ac0171379030628481888173055c730403382ae392a017cf1f086253da006c00d1da2010c323857500663adc89d9190801b00bc729800d1d9a10c402980a30bce032c24b8ed30e821b4c38e8c41091a1bc476582cb0ca63a1462d87eb11f5003600682cb022d0036006862700a6005c74280d50926124423081051da602e447b89f50fea214c06040d589220fb476980b903e5003601780530146394c06a842f1d920b8c00640d580a6028c06a86d309223b4a06ac0d5005e3a147298053042e028a08cc2770639035602980d50596124490d80fb23ae30f206ac02f1ca6014c05184311a4a3b341fb800d8922121400640c1805e394c21d8443023100be0178053014603041f6931d1da61b4c0f240c180a6028c1308e850ac600bc0f286d31da6125c98e8491020a0fdc766848b26623b1c0078ecb0fea12743cd8b112266166c74940b99d0a014c09280a2801b3b2c763800d1da500be130802f020a005c05c810b2bc23b240218ed10d96125cb4d8ed309260adc1538ecc805f014c05180b900863b442af8e8526621fdc3cf80030d96005c23a8ec7005e0fb408f90ff08ce00ec2bc8071261635cc548402f80a6028c05c80431da2157c3658e8526621fdc3cf84751d8e00bc06085af1d260354abc8e9a823f000c00b83ed10e61244b17850f1ae65a0206ac053014602e40218ed10abe1b2c74293310fee1e7c23a8ec7000601d43fa90e70b0e168c749812525b61ec4769826b0d7a1b94480811e8173014c37880b904c23a1205cc053017227d41f68003002e1184233844b089226b48c6882510d502e675b86cb00a6028c24b810501aa00bc1698ecd27da02e47638ed10ae601ba08fc11f1d91046620a8ec8822f124c09f40db84d2025604a961481ab084c195849103f102e6051810505a600bca5987f70f3e159c0e78ed30af243fc20083f701463b1c36c8474815319240548459023102a6054800303ca036c01d82890172021c141811908a235cc06a8491050e098424981ff0be6045c1a9936f2cea04b45d94117ab86519c08b41198152143408c412994320794576948315b9046605481290d3e04642498bc2823302a406d869f05120a1c00183510232124c0ad8317038d04a60548507050e000c094813d02aa062c19d81e482ab2b0c25c8abe827b0a24143800302520a0c05484e3013204f4561815512321dec129415582aa2e0209ec2890132036c0948003050e02a4271813d03172bdc0aac4b903c904f648c8a23123257541c283a9109a1f948a9819b02ce2812094c0a909c601fc00182872976536a06dc513015306cc32389d9051204a41fb82610006036c054939d2afa1c2494187410f0a125c34f943d1276160c09d41298c8e4c743a040db8c8e04a43a040a980060a1c1364091a2ce47cc25b85b280ff0a1c5768091160e0e9400b81db134a02a4195845500fe04f412480db218e212c1d48b63171e0d0c0f240db81b6286209ec07f08aa0e9400b81db134a02a419581550d7a0d0c50c813d075221343e6818b01b601aa0c5d6b9031504f6323813d1135055632380a9074a5a641a9407f88aa0e9400b81db134a02a41958647134e) (q (ReplayFast.packedGroup 6 0xd241a9878b0c92591c34980490052000c32382690d060954009801900aa122c248820f057e0a4c8ca4055805e0d4c3c586490692506cb234049859600ba01fd5b5187500de5fd84bf184100ce0ab80330172396402488f6805f03ecb338029006e00bc1318006805f191c00180cb005e41b201bc15d0052191cb33800300a600dc3b0875127a20a1c36c81e50de21a640f54037800600a4b33864700a606ac9e8403580c200aa014c053006a00a422891f508aa0a1c01f80fb006e001c221805512462fba02ac4ad03ca36dc25c83348083073457f403f805200d4228828708aa03ec00794db00fe52dc623832c806b000c323803f000209a401f8003128e4f74a698993006a1924014805508a247d4221803f00821aec0018379068e1154195802729a1015601a8649007e0d1c0148455065611443238695071d010601a8283007e00043c580290c32000c32380db081900fe0148619006a1e2c22880030c8e0a0c1918c55012a3494134403780060fd41f882ed010500d60148443050e1154228946d06a1009e0078027050a027c07c4029800643e4ae9828700520004064803500261094387945d06a60d243c584f90caa591a01ac029000215ec8d6828706a60d243c59646805300a41418bd91a4a116401480c903b203ec211808f2a1643e4058837529de09f40f284bd013500a687c8003050e22ec1418649005234948cb80fb06aa15f40208459006a0a9417181f905020e4452b809f02c500a607d90f91176000c3238287232e0a94014905b14ae00d6323878514f500a600190f9232e0a9469284590c920d545a6828311760a1c01484910a0e00d2014c003054a349422c80410afa0d5400386472a060b8c0fc8a4702c6037c051402782aa2464092401789e60422001d6670c92000a002c5a90682160a001c003000a009c014803b050e0d44057801704b60b3c01b929506560fdc52c805f206e02ec054821b047203d478980a0802f009c0028029059e02bc01b8451252a0a1c085832b0132191c110805d00aa000c1a8835300ee0a0c1178db7091615e40d08d53071a1a3cb01835b002d00de01b874f050e0014001835106a600eca0d80270216056c18c929501ed00de01d8005004e4a5436d828700060d44a0d810b06a6056c14f83190c320f142a585490152103438a92b5181500a6143800302de042c1a883530542514c245815a804f0014143802700060d42013c0a900761da400282cb050e0b5c044828300520c1c013816b04ee295a013c3ed0c8e189c00680a303320aec119802710021fdc3cf85ad0afe456c1fb900a8053001414382d701520264001835106a651fc52b800d014601ac00783f5025100160018287005200ec0028037015e242401f903a806f03ec0148649000a0a1c12c80a9006a15e403780c5121100d60f2811b001e295c9b982e6805300ec3248005050e191c22a845901f6506c87f94b70a8e152415191590ed20f9c38c808d0201008e0b589a8800b0984323803500523f6482d9063000a056401140058926123424b906d20d2001483940358076001c054864703fe022c01b8493091a125c034941f02a609b407a4029800e098412c862729ba05e47e990530052063c01182d9033e052401a418fa0a6191c3138493092e054c83282db033d05e612c94dd000e0984323862701f610ac0bc8493092e3f540a98029149105e601b800682c7086c11c80f5131e2d72078c3f501e1044e725842f1d11032e271802f1e3e10b483140a1813202a4001805b28c21ef2041c64707e20b8c84b408189224c74090404b874e1ec201ac72320ca124482f402bacce001e0038ec3030207ec9f88265006a394400d802b1d7610b40258ebe80570804a798112800f00ac7288007057900ae0b180230132028475d842f01063b140658ebd010200aa065c08309163b12041c09901423aec0b1802301060032050c163000e3a0c17180531d723b040658207243612142488e911d7a02847624163800e3a0c1308e5100a6064c76040a18b36097a015c4911d7d001e0298ec10ace058c74c802b1ca200ec05084970af2506c011806f09160fb49988eb91d7a320c3fa83b90b0a127431590e70f3633141ea9133079e196432b8007103a36ea050c0a100a63b042b385e71d8a59bc36982b3001902860298ec10ace124476286d303520032015c0531d82058c74c8567005a50943fa87fd0ff21fdc42987c311aa1e7c0158ebf09223b140508ebb0da635fc23a83f71d7100ae2e78431123600ac0bc8ec480971244025416384b23944006818f1ca2124475f843102c5063e2b38ec501420b6c75d85cd085e075a050c2e31d7250943fb879f0ace0284762402b831e00ac9ac42079ca2064c0118207090a12446928ebd1d8a0fb41fb8db51d71081e72881930197394475f84310195064e2498ebf092e12347628ebd0da6194c49882571d31037e131817b01bd058e24b816282f7125c01b40df82f6179c0a980250b421bc42af81e50da6037ca90819304ae2eec80b417b8b4209c40bd820684e3599c0068263892600da103cf1d20ae10c410340f181e2396c72b842b1cbd03c613c80f1053904860268271024210b484f41bf961a28645008aec826b06fc08393cb026a201a02cc14d023a01640834237817e0752118c0bf27e90546035800c8017) (ReplayFast.packedGroup 6 0x138c0178069009f1b2c0c581ed074a0d9402785f1163900be0c581ed005e0ad45c840739572004c003807301032e6c00980070052062c5c1839f15860cac199822916d501ce1be80451561013e0c5804d07da249c1cf90cf12ea25dc0384045802607dc89f850f0e9e0112026c06b00d2062c0268a1114022ada026c04f009a2b0a038c0bf0c1a1dfc0f68395109a211442587cd10f6239489a844125ee018c2c285ef0bd24ae42d786f9118e00c43cd86af07a901ae00980071589013e25f8ab4809b4c340094045ab8246a2009c18b008a004c5624045801659d2009c013152e2afc0f780690c1e250455b4013acea002c0098abf158a13c455b401380d22afc8f588b9109e09fc559892726de2afc034827f156637ec8f588b9109e0114493832b13e23674026941900250136029919c808b2afc03491eb1172213c13f8ab3124e002c9b74043813e01ca01ac7070a0e045200dc6bb25b211e41fc801b217650ec2ef40338d7a02d2011c927109a21ec90385cd004a1f4402380bf04de188c24381331a7e011200dc47905fe072c26d400da31a07f4113951b0f2a003422780d700360d141a380430656001c0298491077e01c4a08828906b6342a00dc01b00a600341a281fd0f2a0fdc214930d0105006e0068cab089e0d141a380430d9607f43ca8053261a089c2488493090a0efc06b88ab2c5e5044b0b82890d6e179408c8403232e42bc1fb83ed0036066405191371935006e8cb8403000e006c011820b27ad008e508818d0065006e85782e1009e02ac0b48a11158a0e0c38f820b006900360fe802300a6089ca8d930d0102124416580e92c5e020c04280cd03fa0204986951b01d2020c16584910926014c03583470086001c00d800d009a0fd458685f100d1006e8fa801b211602ac17081571d19006e55a84b5157500360fe802323ea01aca8d8053001a089c98680430102124c2488485059603a4b1781c30106021406687d90036044c07f80eb0065021602182dd0ce1020e3b493930296071a035c06b068e0204041930d2591020e195819b1596079c09b815f04fe1f7485f8aa081030d14114407f8c1a2c3a01ac1051f4e46f47bc401b9c9239c42178e78800f006c34f869324be4dbc00d869324be1a7c1a98035000e05ec00dd6850c06060402181710035015e0ba850503ee06bcaca810d0eb6049c02b4077849657aa03ac529002901be034860d0ee2055450b8aef017e078404f93968007000c1164069800601d2030c0030309017e001827480bb000c15c405780060a9a02ac00313e501260018294807f000c342403b8006073a01cc003147500de0018b74805f000c5ce402d80062e8a014c003175d008e001821c8043000c5cc401d80062e9a002c03b00090056001821e800b001424880050a264e4cad0801505ca2904001828a800b000c00a82e500161d044ec92832a061a6c3458053003a0d4c1a7827f0f12560c1d982a900420b0c01180050d1a112c1604023800635d460583db022d00861a78353076609fc0da822f0aca00849439390803b000c0d9801505ca1d04a8182590016098404c802300320074043808b0b82148c90092a502762b0c3308075156e28440c58ab1157e260ca418a2d152d008e0d99390802b0994286800b04c25a14b4c927f0052005401c92a52b96008c0e2891480535a14286927f2d321444005826127264e4407392a5010a572c011c0032d0a0a44382869b0a1a4a0c4ec96990f0e002c8c6813b054e08d4a1e87aa803f288c48c8a16802702cc0114003805e004c00086490656191c00f8347007e115422c82830d2a01240018a9f16022bb458686130eea0652001c013005e007c323803f08b2192422a96670d9600dc00082b70052000c313869928261c641b3810106f200b45ee80ee8093004c00f803f08b2192409e84b50d3255ac0d6403f803e00fc31e84510c8e19240098695050600bc1a382990f1600dc1958029009255ac3759497277e1a9435b86b90eea3c4c1df960307622a9c590835b108a184c0c88ae48093007c34c8012807f00bc009801f2cce0d1c01b864906562fbc0e680552ad5007e009802f0006191c143828306a2007c3c8803f0d8e36dc5d092b52d3a051cb4c863d0ec900fe00f845905d5007e81d802f050e0d44a0180130006191c6db969d028e1b1c1df83c1047a094400f4037805e004c0018647006e00fc17a8d85050e0efc1a886c71b6e5a7411e814704a20f0400f403f802600dc324803f08a224fcb2a403f8c8e19240098695050600bc1a38aef006e012419586db007e24ac12e403f807e2d4c02b8c22807f02fc0ee803e806f01240098649005e0cac323845508b200dc1a38aef0d2a01740f8812c80bb004c32484b50d3255ac588403788b2004c024819b08aa00bc1958647050e2bbc01b89292d324e82024c06b08b20a1c577828300d6114401780130c920cac0148b15206e451c3c588450d320efc8b3956b0dd603cc11d81d280270a1c141802f06920d4c35e878b00261db432496470d96599c02480290006191c24b848b215e4424920805d07da116424882170afe534400781211936093a02ec02f06920d4c3c586492c8e1a4c24591090ce6599c248807f00aa2bbcb2a84b5283e2e4c6168c2514361dd413940558922192401480030c8e03c40404013805e)))) (q (q (ReplayFast.packedGroup 6 0x28645c180dc8017211c4778845072a1bec01687ae800f0a7c38081cb06dd000e01b8005000e004c0058011206e2c6c001922d29b2286c00f96212496534403a84e3003602da00fd3df29a100460058007002600dc0f4801106560cfc10181e4802301a400791871172213ca5680368017001c009803703d200140348055162a2cfc092800f140200ec1b28a232c2605cc182824706de52a4569828d23fe249c09b87492649001e01b81e9000a01a415b83390006003c0038055167e0b1c1b24007844a00da001c037000a2c6c58a94d70976012ca68804100060042002c00705ca0014009800b006e06cc19c801f206e06ecb4b401f806e0ce4034877f001e007c0ce80ad013e0492005c1b3000a004c00381db0016079481e9037097a047401a800f024a2ccc04f8167032e1f8c13f90c724b6005a002c02704ce002c0f284bd000e288c0028007024a2c5404f800f004e076c172806904fe005400b80bd01c21f1c3e4916722c6462c11d82cd000200c4572816514ce08640a7814d0055009e0d98037000e01a400581e5206e0cfc0078027005612f40928a23295e027c02d884d03721f940234027800e002c81b81b306a2003c01b800b03ca0cfc003803b097a009ca428709053e242a02ec27f002d015e3e5801680a31b4c49e404f80e23a52026c5f103c601b2025c4f101f901161308257021e340a00bc03b002e2a9c02295f1141d011600b8aa7008a00dc00681a303c2060c0038aad00d22a84106823115460f5c2278a9e808b068c0348017154e001c5568a011541005e072803b008a57240608016808b002c5568069141e13d492b88af10da2a841069314802f00ec55280690efa068c0f3800b155a1bec98084e7116222bc4169163008a283c0b38aa1041a065c0ab8016808b002c556878f034601a40f3953318e6004ca8b832b153204dc55089410be20dcc3a49489058a0c4201fc3d7027900661f680148023100401b803f05562464022801100320f7c0f980e4808b14a4271800f206e00ec821830d059e05f456681b0807f00ec01b93b71b6e5084824832b07be246416784e3014e528403b83532262094c186803e800700ec0018593008a53a46db822b07f9011698b80e48007000c1ec80e50d760912001c0e50d76000c3d88244800706cc2cd8479007609ec29482e5006e36dc001822b016e2464195804b01a2311ca43866f13a60d6a014c7710be213dc014404382820514167950e802f07bc00b403f9d5600ea01cc60d21ad00de03480370086011457b800715fa00e401f804f15ea2bbc2f88181009a015c01d404f95de011457b803f0072001c57e8043030200dc03485f1096e2bcc287844f00a22bc485586d30c590136365835326de143c836403f808a2bdc0038afd007e010a022c4bd006d010e57684bf006f011400a815503ce01a4577800f008a2bdc8c388ad112e010c57e85f1229a050c2b086730b4200dc56d86fd06e625744a0860b0c1201e450b81e5129a25441f692b90ca6509c0958c4715ea056cb0b83430a1205d49b284dc808b01a40218afd02aa00dc56d8aef00f2090c50b40438016079201bc03b1b3a2bd40f2815500d20114578803715ee001c9868afd142e1bec11b8aee806f01a40228af102aa02fc3be8037142e010c577403780d205540228af10c1a079c0f2823f006d01160aa81e703ca01a4577800f008a2bdc8c388b311ca013450b823f15fa17c44c4914d02862a742d086732c2e5062026c15503ce01a40079187115e458c0b38111008f055c533404582aa01a4577800f03ce0794003930d15fa285c14287710be20e745218bf3048e048ca628409086e21bc90e403f889e01bc5784039801e2bba01bcafd12822bba018cfd7076e1c240e082ee805f040c0094029826223a4486920e804b495c45788ef22c622b441a84f50dfa0e0c3f08ded23b2466c1dd8012804301a43bb81e10cee00841c58093257900861c5897b0be22434396401d80d22a6c9458ade802701a455b806b003a2acc0c5801304fe2a5caf8928b1421007601280210efe062c00e83a50026001c0b59512804b008400e818b00522b0c0178a1b17060092017c84d00d600bc01493e7158621ec422818b0042007402681ed072a0e94500897512ee00c45c8805d017e565c65e8063078e016425b8b9314b20f049e6812f02ed00c6009844f009900be0148ac3074a004c003801d031600845198b83004a0e245624025803a0134012801280530e940098007003a05ac42687cd031600740268013000e00bc51e8b9b034e00a2017c04d0026212c4728021003a00bc50d8b85004900be009878d0d96211c477884d10862114010877f03160e54500897512ee00bc5ca86fb09de0a5c96884c9223e08543298cff1d2a23d4478402f8042062c500804d03da0e5400980cf089e2e4c5c88139017e565c0278187020d00b636680308053113c5cf4025889e28d2010c01d0316004c003802900720e246f1884d0262008200ec04d0026113c0098007003a02045cf401d957200bc561877500e6060c02683ed031607b405f801d1bfe565ca8985f1109a212c3e6887b11ca44d49108cbd012e009402383930b0a1efc3cd85d0803b00840398775031607b41d2802f158600fc1d6884d1086011401b922b003a004c06784b7005900be03980132616) (ReplayFast.packedGroup 5 0x54024801b0be200845898b0f00261bec0b3860d017e0694ac08aca80372c6c59c8b27013e02fc21a4015800a000c00681e5000e143c0008501089e00442718069002a047c58d8b39164e027c43b8b96802b0014001800d03ca001c28780010a02113c00881df00d21ddc1f6801503362c4c58792f726d602fc37d81670c1a237c13f81a50122005a00ac0690eee006c00f80151279007e034801901a9006e034813f0033569402e40158df61ddc30687a10c5a075444c86cd037a03b2008c069143628a45108a1d00a218b2005c241002d001e65580028003000c00a800d000200141eb827f00c100060008007003204f2003c00300020014034827f002e183c003800b09762cfa005c0bd00d20e843e688e90976262458a40078002076c0028069160e2c344a08afe8003000c0028069001a079400381e707ae2c3413f918d0186031c00b8b0515fe017c4c4824109d61bec470800111de0c540094007801a00fa001c00300164c34008803703d2001403480072422213400d8a29003e2c6a00dc03703d200440038023143625644aa8069242221343f2884500760e5400d9153004e00a403180d900b256c48ec8b131b3a2b7a014c03703d200440118069242221343e68003226a113c5874027800e47d40a8401b806e07a40058011000e008c50d80030d9613bc58980cf1622006c25a8afe803707a4011895500d2113c03f801a804701a400782b4800f00ec005803703d20014034816b14ae091c00380230712286c50985f1066604dc8ff94ad130a1d244248a1d105a17fc0e84023801600140b58a570076091c0038011000600dc0348a2916364ab404f839f17ae2c9c033844f1619007e007897a803701a4014895907da07a4908844f009e2c3a008c005002206240348037023e01340cd401180164c34001400b801600fc0058005023e00dc0f2833f000607a4034819b130a113c09f400b8016000c2878069000600dc0f2800b002200148fc874f089e00ec135941900362c6c5c18b26803700dc03494af1096239442388ef109a21ec3e68845067e07a400d800f170617c43bc8ae0803720d403480370efe25644aa8b0f2c422b7c05f860d240e44d401c92f72b2e064403e85cd0b4a008c353922f24d5004600581e500d200dc25f8005161a000c0fb94af109623940f4877f00be2bfc99492f7001e005c580836501a6598417b84b7171658cc1248b02801701a40f284bf000a002c0df8afe8017001401b800303ca01a40058b1b170605fa005c037000607940088069295e212c472877f1402006c587860d0072002c58984b7019e2c4200dc44f0005004603484bf1436)) (q (ReplayFast.packedGroup 4 0x2941c0828f258e028c595824d205e400c2f485ef04464ae2007c003001a001c5118011000a0794007801904fe04940348771002e006c09583412bca01540218751251e205200dc4b7260e2caa00cc1f5024a01a43b881db05ca05cc13f8d5900aa2c5400b8013055e00bc994925d0482238c04c821304ae20a40e4828d2b59003e0038005000600440068a2303ca04940ed82e500d2003c0db827f001701140058b14801f07d409280690ee2076c0958055001e09fc8f09285002d003e58a800f00aa04ac56980690ee22b948b880190b6e19cc0ad828d280220bc472932900b9006635680690ee2241c0c8860f00b900460028003000e0b9459f800d1452006400e811f00d247ac4569167117225bc4b981db00362bac1cb8011002e183c05e8cfb1292462c48887c100f6019409a401d80d2047c4b7897300362bac58d805d02c247ac45988e5115a459c3be8cfb23164ca404c823b06ba0824134803d0139006e16f805c803300140078b1a801b00140068007023e01a459f800304fe005c4c18b1a802b0d1c101401184fe000a006c00703b6000c034800d162a066c4aa895924ae009413f80570039003603487710be2000c00381db003201a4092827f131a005a003c00100060014034800d03ca1ddc00384e30a1e1404227801103be) (q (ReplayFast.packedGroup 3 0x1402e81db00d2183c4a08acb00d2076c3078941143601a4ae480c103362b7c1028b1323d602f40b682d4801703940004009800203940018015000609fc00b800100d200443b8800d000e076c0028009031224cc49b821109c62f4c0594009800609fcae480e3001201a4008800703b6000400b860f12825342004c0530f1e1aec37580090cce597a004c78f00a61aec3758173256207d413f95ad092a1f52000c06900221dc4006800703b60b940008003000a049451181f5001e54cc3c7827f2b92014ca8b8013002e0cac569839b0c1e04dc004800b00d2005c3078ad300261b2c4b089650ee20b941f68ae522e2) (ReplayFast.packedGroup 0 0x18001000a03943c783450065001600580090002004400680070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32723 : (runProg 6 (evenMask 217) (s32723,get4 s32723 0) p32723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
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
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h44 h76 h84 h86 h88 h94 h98 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,Z7299,(R u1 Z3 1)⟩,⟨Z811,Z4892,Z811,Z811⟩,⟨(R u104 (R u98 Z1856 98) 104),(R Z5757 u102 102),(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,⟨(R u86 Z2794 86),Z6591,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3699,(R Z7727 u94 94),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5179,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2116 106),Z5959,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2989 u42 42),Z6751,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z421 1),Z3861,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1338,(R (R Z5269 u20 20) u84 84),Z1338,Z1338⟩,⟨(R u106 Z2375 106),Z6111,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3140 63),Z6888,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,(R Z4434 u102 102),Z669,Z669⟩,⟨Z1507,Z5538,Z1507,Z1507⟩,⟨(R u49 Z2595 49),Z6263,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3274 63),Z7110,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3557,Z7465,(R (R u65 Z34 65) u97 97)⟩,⟨Z917,(R (R Z5068 u20 20) u84 84),Z917,Z917⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z5794 u102 102),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2850 127),Z6660,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3742,Z7816,(R Z268 u22 22)⟩,⟨Z1264,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1264,Z1264⟩,⟨Z2235,Z6008,Z2235,Z2235⟩,⟨(R u106 Z3011 106),Z6789,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z491,Z3978,Z491,Z491⟩,⟨Z1388,(R (R Z5288 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6148,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,Z6978,Z3196,Z3196⟩⟩,⟨⟨Z706,Z4726,Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5573,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6319,Z2647,Z2647⟩,⟨Z3321,Z7150,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3602,Z7611,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1045 u22 22),Z5124,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2002 u40 40),(R Z5816 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2898 88),Z6706,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3771,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1293,(R (R Z5232 u20 20) u84 84),Z1293,Z1293⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6040,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R u127 Z3057 127),Z6826,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4174,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1421,(R (R Z5310 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u49 Z2518 49),Z6182,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3228 u94 94),Z7041,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4781 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5659,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R Z2695 u84 84),Z6447,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3375,(R Z7216 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7664,Z141⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5151,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5861,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6730,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3827,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1310,(R (R Z5250 u20 20) u84 84),Z1310,Z1310⟩,⟨Z2347,Z6087,Z2347,Z2347⟩,⟨Z3106,Z6859,Z3106,Z3106⟩⟩,⟨⟨Z618,(R (R Z4237 u20 20) u84 84),Z618,Z618⟩,⟨Z1466,Z5504,Z1466,Z1466⟩,⟨(R u49 Z2543 49),Z6223,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z7076,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5724 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6511 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R Z7242 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7339,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4899,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5762,Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6600,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3706,(R Z7731 u94 94),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5183,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2169 106),Z5964,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z2994 106),Z6756,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z429,Z3874,Z429,Z429⟩,⟨Z1343,(R (R Z5274 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u106 Z2381 106),Z6120,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3154 127),Z6899,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z681,Z4502,Z681,Z681⟩,⟨Z1516,(R Z5542 u102 102),Z1516,Z1516⟩,⟨(R u49 Z2606 49),Z6272,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3294 127),Z7116,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R Z7580 u94 94),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R (R Z5072 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1923 u97 97),(R Z5804 u102 102),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2860,Z6667,Z2860,Z2860⟩⟩,⟨⟨(R Z273 u22 22),Z3749,Z7850,(R Z273 u22 22)⟩,⟨Z1273,(R (R Z5219 u20 20) u84 84),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6019,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3023 63),Z6809,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4006,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1393,(R (R Z5298 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2454,Z6159,Z2454,Z2454⟩,⟨Z3200,(R Z6989 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z718 u94 94),(R Z4759 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1627 u24 24),Z5580,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2668,Z6336,Z2668,Z2668⟩,⟨Z3326,Z7162,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z7627,(R u1 Z104 1)⟩,⟨(R u86 Z1052 86),Z5136,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 Z2009 104),Z5827,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6713,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1297,(R (R Z5237 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2318,Z6052,Z2318,Z2318⟩,⟨Z3068,(R Z6831 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4202 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5427,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),(R Z6192 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),Z7050,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4815,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1770,Z5701,Z1770,Z1770⟩,⟨(R Z2699 u84 84),Z6459,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3393,Z7223,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3670,Z7676,(R Z164 u20 20)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5156,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6735,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3831,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1317,(R (R Z5256 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2352,Z6092,Z2352,Z2352⟩,⟨Z3115,Z6870,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4245 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1491,Z5519,Z1491,Z1491⟩,⟨(R u49 Z2550 49),Z6232,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z7081,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4863,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1815 u97 97),Z5739,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2755,(R Z6522 u94 94),Z2755,Z2755⟩,⟨Z3460,(R Z7247 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,Z7422,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5059 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,Z5779,Z1892,Z1892⟩,⟨(R u63 Z2824 63),Z6616,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3727,Z7784,(R u65 Z237 65)⟩,⟨Z1239,Z5189,Z1239,Z1239⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5984,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3002,Z6767,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1364,Z1364⟩,⟨Z2390,(R Z6128 u94 94),Z2390,Z2390⟩,⟨(R u127 Z3165 127),Z6914,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z690,Z4538,Z690,Z690⟩,⟨(R Z1526 u22 22),(R Z5551 u102 102),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2623 113),Z6286,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3298 127),(R Z7122 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7587 u94 94),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z5105,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1944,(R Z5808 u102 102),Z1944,Z1944⟩,⟨(R (R Z2883 u24 24) u40 40),Z6691,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z3760,Z284,Z284⟩,⟨Z1285,(R (R Z5223 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6027,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3031 63),Z6815,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,⟨Z1398,(R (R Z5302 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u104 Z2500 104),Z6165,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3211,Z7013,Z3211,Z3211⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4770 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5599 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2672 u20 20),Z6402,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3341,Z7170,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7634 u94 94),(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),Z5140,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 Z2062 104),Z5853,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2917 49),Z6719,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3800,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1301,(R (R Z5242 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2330,Z6066,Z2330,Z2330⟩,⟨(R u44 Z3083 44),(R Z6837 u94 94),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z4211 u20 20) u84 84),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5465,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),Z6203,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),Z7056,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4827,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,Z5713,Z1787,Z1787⟩,⟨(R u49 Z2719 49),Z6482,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3403,(R Z7227 u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3677,Z7685,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),(R Z5161 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2104 u42 42),Z5872,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2961,Z6740,Z2961,Z2961⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3842,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1324,(R (R Z5260 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2362,Z6099,Z2362,Z2362⟩,⟨(R Z3121 u108 108),Z6878,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4250 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),(R Z5523 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2571 113),Z6244,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3266 63),Z7099,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4871 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z1827 44),Z5746,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2767,(R Z6531 u94 94),Z2767,Z2767⟩,⟨Z3465,Z7269,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R Z7435 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5063 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1897,Z5788,Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6624,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3735,Z7795,Z247⟩,⟨Z1254,(R (R Z5209 u20 20) u84 84),Z1254,Z1254⟩,⟨(R (R u106 Z2185 106) u108 108),Z5999,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z3007 106),Z6781,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1371,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6139,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,Z6968,Z3182,Z3182⟩⟩,⟨⟨Z694,Z4582,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5556 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6292,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R Z7127 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7604,(R u65 Z66 65)⟩,⟨Z969,Z5111,Z969,Z969⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5812 u102 102),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u88 Z2889 88),Z6699,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z295 u102 102),Z3764,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1289,(R (R Z5227 u20 20) u84 84),Z1289,Z1289⟩,⟨(R u44 Z2259 44),Z6032,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3049 127),Z6820,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4138,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1406 12),(R (R Z5306 u20 20) u84 84),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2514 49),Z6170,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,Z7034,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4776 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5619 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,Z6436,Z2684,Z2684⟩,⟨Z3353,Z7189,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R Z7640 u94 94),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5146,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2073 104),Z5857,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2929 49),Z6725,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨Z1305,(R (R Z5246 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2342,Z6072,Z2342,Z2342⟩,⟨(R u44 Z3091 44),Z6853,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R (R Z4219 u20 20) u84 84) u102 102),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1455,Z5484,Z1455,Z1455⟩,⟨(R u113 Z2538 113),Z6212,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),Z7070,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4854,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,(R Z5720 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2733 113),Z6491,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3418,Z7236,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3684,(R Z7709 u94 94),(R u1 Z199 1)⟩,⟨(R u88 Z1159 88),Z5166,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),Z5955,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2983,Z6746,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1334,(R (R Z5265 u20 20) u84 84),Z1334,Z1334⟩,⟨(R Z2369 u42 42),Z6104,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3125 63),Z6882,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4406,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,Z5532,Z1501,Z1501⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6252 u94 94),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u63 Z3270 63),Z7105,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4877,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u98 Z1847 98),Z5752,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2781,Z6579,Z2781,Z2781⟩,⟨Z3491,Z7289,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R Z7321 u94 94),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4893,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u98 Z1857 98) 104),(R Z5758 u102 102),(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R u86 Z2797 86),Z6595,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,(R Z7728 u94 94),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5180,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2135 u97 97),Z5960,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2990 u42 42),Z6752,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z423 1),Z3866,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1339 u94 94),(R (R Z5271 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2377,Z6112,Z2377,Z2377⟩,⟨(R u127 Z3151 127),Z6889,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨Z1510,Z5539,Z1510,Z1510⟩,⟨(R u49 Z2596 49),Z6264,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3291 127),Z7112,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z7467,Z35⟩,⟨Z935,(R (R Z5069 u20 20) u84 84),Z935,Z935⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5795 u102 102),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2852 127),Z6662,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,Z3745,Z7837,Z269⟩,⟨Z1265,(R (R Z5214 u20 20) u84 84),Z1265,Z1265⟩,⟨(R Z2236 u108 108),Z6014,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3013,Z6791,Z3013,Z3013⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z3982 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1389,(R (R Z5289 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6155,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z6979,Z3197,Z3197⟩⟩,⟨⟨Z708,(R (R Z4751 u20 20) u84 84),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5574,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2653,Z6327,Z2653,Z2653⟩,⟨Z3322,Z7151,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7619,Z88⟩,⟨(R Z1046 u22 22),Z5127,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2004 104),Z5823,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2899 104),Z6707,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3773,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1294,(R (R Z5233 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2295,Z6043,Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6827,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4178,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1424,(R (R Z5311 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u49 Z2522 49),Z6186,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3229 u94 94),(R Z7042 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4782 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5661,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R Z2696 u84 84),(R Z6450 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3378,Z7218,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3665,Z7665,(R u12 Z146 12)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z5152,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5862,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2943 113),Z6731,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3828,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1311,(R (R Z5253 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2348,Z6088,Z2348,Z2348⟩,⟨Z3108,Z6860,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4238 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1470,Z5509,Z1470,Z1470⟩,⟨(R u49 Z2545 49),Z6227,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),Z7078,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4859 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u97 97),Z5726,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2745 113),(R Z6512 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3455,(R Z7244 u94 94),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R Z7344 u94 94),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4900,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1873,Z5775,Z1873,Z1873⟩,⟨(R u63 Z2811 63),Z6607,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z7732 u94 94),(R u65 Z227 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5185,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5966,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u106 Z2997 106),Z6761,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z5275 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2384,Z6122,Z2384,Z2384⟩,⟨(R u127 Z3162 127),Z6900,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z686,(R Z4518 u102 102),Z686,Z686⟩,⟨Z1519,Z5545,Z1519,Z1519⟩,⟨(R u49 Z2610 49),Z6278,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),Z7117,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7584 u94 94),(R u1 Z40 1)⟩,⟨Z960,Z5102,Z960,Z960⟩,⟨Z1932,(R Z5805 u102 102),Z1932,Z1932⟩,⟨Z2870,Z6668,Z2870,Z2870⟩⟩,⟨⟨Z275,Z3756,Z7851,Z275⟩,⟨Z1280,(R (R Z5220 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6810,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4014 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1394,(R (R Z5299 u20 20) u84 84),Z1394,Z1394⟩,⟨(R Z2478 u40 40),Z6160,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3201,(R Z6990 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z719,Z4765,Z719,Z719⟩,⟨(R Z1628 u24 24),Z5581,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2669 u20 20),Z6344,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3327,Z7167,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z113,Z3617,Z7629,Z113⟩,⟨(R u86 Z1053 86),Z5137,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 Z2010 104),Z5828,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6714,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3795,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1298,Z1298⟩,⟨Z2319,Z6055,Z2319,Z2319⟩,⟨Z3071,(R Z6833 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4206 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1442 u84 84),Z5462,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2527 113),Z6198,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),Z7051,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4816,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z5704,Z1783,Z1783⟩,⟨Z2700,Z6460,Z2700,Z2700⟩,⟨Z3395,Z7224,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3671,Z7682,(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R Z5157 u102 102),Z1129,Z1129⟩,⟨Z2096,Z5868,Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6736,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3832,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1318,(R (R Z5257 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2356,Z6095,Z2356,Z2356⟩,⟨(R Z3118 u108 108),Z6871,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4246 u20 20) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1492,Z5520,Z1492,Z1492⟩,⟨(R u113 Z2568 113),Z6234,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3262 127),Z7095,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4866,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1817 u97 97),Z5742,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2756,(R Z6523 u94 94),Z2756,Z2756⟩,⟨Z3462,Z7262,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7423 u94 94),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5060 u20 20) u84 84),Z864,Z864⟩,⟨Z1893,Z5782,Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6619,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3729,Z7785,(R u65 Z238 65)⟩,⟨Z1247,Z5190,Z1247,Z1247⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z5987 u94 94),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u106 Z3003 106),(R Z6768 u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R (R (R Z5280 u20 20) u84 84) u102 102),Z1366,Z1366⟩,⟨(R u106 Z2393 106),Z6134,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3166 127),(R Z6921 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4542,Z691,Z691⟩,⟨Z1553,(R Z5553 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2624 113),Z6288,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3299 127),(R Z7124 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,Z7599,(R u65 Z63 65)⟩,⟨(R Z965 u84 84),(R Z5106 u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z5809 u102 102),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6692,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z285 86),Z3761,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1286,(R (R Z5224 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u44 Z2250 44),Z6028,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u63 Z3035 63),Z6816,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4121 u20 20) u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1400 12),(R (R Z5303 u20 20) u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2503 u108 108),Z6166,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3214,Z7024,Z3214,Z3214⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4773 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1649 88),Z5602,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2673 u20 20),Z6415,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3345,Z7171,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R Z7635 u94 94),(R u65 Z118 65)⟩,⟨Z1064,Z5142,Z1064,Z1064⟩,⟨(R u104 Z2063 104),Z5854,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2920 49),(R Z6720 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3810,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1302,(R (R Z5243 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2331,Z6067,Z2331,Z2331⟩,⟨(R u44 Z3085 44),(R Z6838 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z4215 u20 20) u84 84),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5473 u102 102),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),Z6204,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),(R Z7057 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4830,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z6483,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3408,Z7230,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3679,Z7687,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R Z5162 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),Z5890,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2965,Z6742,Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3843,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1328,(R (R Z5262 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2363,Z6100,Z2363,Z2363⟩,⟨(R Z3122 u108 108),Z6879,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4251 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),Z5528,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),Z6246,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),Z7101,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4872 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,Z5747,Z1828,Z1828⟩,⟨(R Z2775 u22 22),(R Z6532 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3467,Z7271,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R Z7436 u94 94),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R (R (R Z5064 u20 20) u84 84) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1911,(R Z5790 u102 102),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6627,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z249,Z3738,Z7805,Z249⟩,⟨Z1259,(R (R Z5210 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2189,Z6000,Z2189,Z2189⟩,⟨(R u106 Z3008 106),(R Z6782 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1375,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6140,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3190,Z6970,Z3190,Z3190⟩⟩,⟨⟨Z695,Z4638,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5558 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6303,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,Z7142,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3595,Z7606,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1023,Z5112,Z1023,Z1023⟩,⟨Z1977,(R Z5813 u102 102),Z1977,Z1977⟩,⟨(R u88 Z2892 88),Z6700,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z300,Z3765,Z300,Z300⟩,⟨Z1290,(R (R Z5229 u20 20) u84 84),Z1290,Z1290⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6035,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u127 Z3050 127),Z6821,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4146,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1407,(R (R Z5307 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u49 Z2515 49),Z6172,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3225 u94 94),Z7035,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4778 u20 20) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5640,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2687,Z6444,Z2687,Z2687⟩,⟨Z3357,(R Z7191 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z7641 u94 94),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5147,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2074 104),Z5858,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2930 49),Z6727,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z364,Z3817,Z364,Z364⟩,⟨Z1306,(R (R Z5247 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2343,Z6078,Z2343,Z2343⟩,⟨Z3093,Z6854,Z3093,Z3093⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R (R Z4222 u20 20) u84 84),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1456,Z5486,Z1456,Z1456⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6219,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3254 127),(R Z7071 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4855,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1797,(R Z5721 u102 102),Z1797,Z1797⟩,⟨(R u113 Z2738 113),Z6492,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3420,Z7237,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3686,(R Z7711 u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),Z5169,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),Z5956,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),Z6747,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3849,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1335 u94 94),(R (R Z5266 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2370 u42 42),Z6106,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3127 63),Z6883,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4410,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,(R Z5533 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2576 113),Z6259,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3271 63),Z7106,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4889,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u98 Z1848 98),(R Z5753 u102 102),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u86 Z2783 86),Z6580,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3493,Z7290,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,Z7331,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4894,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u98 Z1860 98),(R Z5759 u102 102),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2800 u102 102),Z6596,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,(R Z7729 u94 94),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5181,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 (R u98 Z2167 98) 106),Z5962,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R Z2991 u42 42),(R Z6753 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z3868,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1340 u94 94),(R (R Z5272 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2378,Z6117,Z2378,Z2378⟩,⟨(R u127 Z3152 127),(R Z6890 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z676,Z4458,Z676,Z676⟩,⟨Z1512,Z5540,Z1512,Z1512⟩,⟨(R u49 Z2597 49),Z6270,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),Z7114,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,(R Z7567 u94 94),(R u1 Z36 1)⟩,⟨Z936,(R (R Z5070 u20 20) u84 84),Z936,Z936⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z5802 u102 102),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2855,Z6663,Z2855,Z2855⟩⟩,⟨⟨(R Z270 u22 22),Z3746,Z7840,(R Z270 u22 22)⟩,⟨Z1267,(R (R Z5217 u20 20) u84 84),Z1267,Z1267⟩,⟨(R Z2237 u108 108),Z6015,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,Z6792,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z495 106),Z3998,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1390,(R (R Z5290 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6156,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,Z6980,Z3198,Z3198⟩⟩,⟨⟨Z712,Z4757,Z712,Z712⟩,⟨Z1606,Z5577,Z1606,Z1606⟩,⟨Z2658,Z6328,Z2658,Z2658⟩,⟨Z3324,Z7160,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7620,(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),Z5128,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2006 104),Z5825,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2900 88),Z6711,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,(R (R Z5234 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2300,Z6044,Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6828,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4194 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,(R (R Z5312 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u49 Z2524 49),Z6187,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),Z7044,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4783 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5662,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2697 u84 84),(R Z6451 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3380,Z7219,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3666,Z7666,(R u12 Z152 12)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5153,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 Z2081 104),Z5863,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2946 113),Z6732,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3829,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1312,(R (R Z5254 u20 20) u84 84),Z1312,Z1312⟩,⟨Z2350,Z6089,Z2350,Z2350⟩,⟨Z3110,Z6861,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4239 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z5510,Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z6228,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),Z7079,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4860,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u97 97),Z5730,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2750,(R Z6519 u94 94),Z2750,Z2750⟩,⟨Z3456,(R Z7245 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R Z7349 u94 94),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4902,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1874,Z5777,Z1874,Z1874⟩,⟨(R u63 Z2814 63),Z6608,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,Z7770,(R u65 Z232 65)⟩,⟨Z1235,Z5186,Z1235,Z1235⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5968,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z2998,Z6762,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R (R Z5276 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u106 Z2386 106),Z6123,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3163 127),(R Z6906 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,Z4522,Z688,Z688⟩,⟨(R Z1522 u22 22),Z5547,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2621 113),Z6280,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3296 127),(R Z7119 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7585 u94 94),(R u1 Z41 1)⟩,⟨Z961,Z5103,Z961,Z961⟩,⟨Z1933,(R Z5806 u102 102),Z1933,Z1933⟩,⟨(R Z2880 u40 40),Z6671,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u86 Z276 86),Z3758,Z7852,(R u86 Z276 86)⟩,⟨Z1282,(R (R Z5221 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u44 Z2247 44),Z6023,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3025 63),Z6812,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4018,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1395,(R (R Z5300 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u104 Z2494 104),Z6163,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3203,(R Z6991 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R Z720 u94 94),Z4766,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1629,Z5583,Z1629,Z1629⟩,⟨(R Z2670 u20 20),Z6347,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3328,Z7168,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7631,(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z5138,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,Z5831,Z2029,Z2029⟩,⟨Z2912,Z6716,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3797,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1299,(R (R Z5239 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2326,(R Z6059 u94 94),Z2326,Z2326⟩,⟨Z3073,(R Z6835 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4209 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1443 u76 76),Z5463,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2529 113),Z6199,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),Z7052,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4817 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1785,Z5707,Z1785,Z1785⟩,⟨(R u49 Z2706 49),Z6470,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3397,Z7225,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3672,Z7683,(R Z189 u76 76)⟩,⟨Z1141,(R Z5159 u102 102),Z1141,Z1141⟩,⟨Z2099,Z5869,Z2099,Z2099⟩,⟨(R u113 Z2956 113),(R Z6737 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3837,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1322,(R (R Z5258 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2357,Z6096,Z2357,Z2357⟩,⟨Z3119,Z6872,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4247 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,Z5521,Z1493,Z1493⟩,⟨(R u113 Z2569 113),Z6236,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),(R Z7096 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4867,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,Z5743,Z1818,Z1818⟩,⟨Z2761,(R Z6528 u94 94),Z2761,Z2761⟩,⟨Z3463,Z7264,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7426,(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5061 u20 20) u84 84),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1894,Z5784,Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z6620,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3732,Z7791,(R u65 Z239 65)⟩,⟨Z1248,Z5192,Z1248,Z1248⟩,⟨(R u106 Z2181 106),Z5995,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3004,Z6778,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R (R Z5281 u20 20) u84 84) u102 102),Z1369,Z1369⟩,⟨(R Z2398 u102 102),Z6135,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3175,Z6929,Z3175,Z3175⟩⟩,⟨⟨Z692,Z4551,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5554 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6290,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3300 127),(R Z7125 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7601,(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z5107,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z5810 u102 102),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6695,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z287 86),Z3762,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1287,(R (R Z5225 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6030,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u63 Z3037 63),Z6817,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4122 u20 20) u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1401,(R (R Z5304 u20 20) u84 84),Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z6167,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3217,Z7031,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4774 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1650 88),Z5606,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2678,Z6416,Z2678,Z2678⟩,⟨Z3351,Z7172,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z7637 u94 94),(R u65 Z126 65)⟩,⟨Z1075,Z5143,Z1075,Z1075⟩,⟨(R u104 Z2064 104),Z5855,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2921 49),Z6722,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3813,Z349,Z349⟩,⟨Z1303,(R (R Z5244 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2338,Z6068,Z2338,Z2338⟩,⟨Z3086,Z6848,Z3086,Z3086⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4217 u20 20) u84 84) u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1447,(R Z5475 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6210,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),Z7067,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4839,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,Z5716,Z1789,Z1789⟩,⟨(R u113 Z2731 113),Z6487,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3412,Z7234,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3680,(R Z7701 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R Z5163 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),Z5891,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2972,Z6744,Z2972,Z2972⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3845,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1329,(R (R Z5263 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2364,Z6102,Z2364,Z2364⟩,⟨(R Z3123 u108 108),Z6880,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4385 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),Z5529,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6248,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u63 Z3268 63),Z7103,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4874 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z1838 44),Z5748,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2776 u22 22),Z6571,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3488,Z7287,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3543,(R Z7441 u94 94),(R u65 Z28 65)⟩,⟨(R Z889 u22 22),(R (R Z5065 u20 20) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1912,(R Z5791 u102 102),Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6628,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z256,Z3739,Z7812,Z256⟩,⟨Z1260,(R (R Z5211 u20 20) u84 84),Z1260,Z1260⟩,⟨(R u44 Z2191 44),Z6006,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3009,Z6784,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z471 12),Z3886,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1376,(R (R Z5286 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6146,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R Z6971 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z697,Z4714,Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5563,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6316,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,Z7144,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z7608,(R u65 Z69 65)⟩,⟨Z1037,Z5114,Z1037,Z1037⟩,⟨(R Z1999 u40 40),(R Z5814 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6703,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R (R Z5230 u20 20) u84 84),Z1291,Z1291⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6036,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u127 Z3051 127),Z6823,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4154 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u12 Z1410 12),(R (R Z5308 u20 20) u84 84),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2516 49),Z6175,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R Z3226 u94 94),Z7038,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4779 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5653,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2690,Z6445,Z2690,Z2690⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z7642 u94 94),(R u65 Z130 65)⟩,⟨(R u86 Z1108 86),(R Z5148 u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5859,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6728,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3823,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1307,(R (R Z5248 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2344,Z6079,Z2344,Z2344⟩,⟨Z3099,Z6855,Z3099,Z3099⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4230 u20 20) u84 84),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1464,Z5495,Z1464,Z1464⟩,⟨Z2541,Z6220,Z2541,Z2541⟩,⟨(R u127 Z3255 127),Z7073,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,Z4856,Z758,Z758⟩,⟨Z1799,(R Z5722 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R Z6500 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3436,(R Z7239 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3688,(R Z7719 u94 94),(R u1 Z201 1)⟩,⟨Z1181,Z5170,Z1181,Z1181⟩,⟨(R u106 Z2113 106),Z5957,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2987,Z6748,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1336 u94 94),(R (R Z5267 u20 20) u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2371 u42 42),Z6107,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3128 63),Z6884,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4422,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,Z5534,Z1504,Z1504⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6260,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨(R u63 Z3272 63),(R Z7107 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4890,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1850 104),(R Z5755 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u86 Z2788 86),Z6587,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3495,Z7291,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z7332 u94 94),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4897,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1863 104),(R Z5760 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2806,Z6599,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),Z3704,(R Z7730 u94 94),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5182,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2168 106),Z5963,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2992,Z6755,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),Z3873,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5273 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u106 Z2380 106),Z6119,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3153 127),Z6898,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z680,Z4498,Z680,Z680⟩,⟨Z1513,Z5541,Z1513,Z1513⟩,⟨(R u49 Z2598 49),Z6271,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3293 127),Z7115,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,Z7577,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z5071 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5803 u102 102),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2859,Z6664,Z2859,Z2859⟩⟩,⟨⟨(R Z272 u22 22),Z3747,Z7849,(R Z272 u22 22)⟩,⟨Z1268,(R (R Z5218 u20 20) u84 84),Z1268,Z1268⟩,⟨(R Z2238 u108 108),Z6016,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3019 63),(R Z6807 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z502,Z4002,Z502,Z502⟩,⟨Z1392,(R (R Z5291 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6158,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,Z6981,Z3199,Z3199⟩⟩,⟨⟨Z715,Z4758,Z715,Z715⟩,⟨Z1622,Z5578,Z1622,Z1622⟩,⟨Z2664,Z6335,Z2664,Z2664⟩,⟨Z3325,Z7161,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7622,(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),Z5134,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 Z2007 104),Z5826,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6712,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1296,(R (R Z5236 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2304,Z6050,Z2304,Z2304⟩,⟨(R u127 Z3063 127),(R Z6830 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4198 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1433,Z5420,Z1433,Z1433⟩,⟨(R u113 Z2525 113),(R Z6191 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),Z7045,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4803,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R Z5679 u102 102),Z1765,Z1765⟩,⟨(R Z2698 u84 84),Z6458,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3392,Z7221,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3668,Z7674,(R u12 Z159 12)⟩,⟨(R u86 Z1121 86),Z5155,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5864,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6733,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3830,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1316,(R (R Z5255 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2351,Z6091,Z2351,Z2351⟩,⟨Z3112,Z6862,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4242 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,(R Z5512 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2548 49),Z6231,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3260 127),Z7080,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4862,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1814 u97 97),Z5738,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2753,(R Z6520 u94 94),Z2753,Z2753⟩,⟨Z3458,(R Z7246 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,Z7415,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5058 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1875,Z5778,Z1875,Z1875⟩,⟨(R u63 Z2815 63),Z6615,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,Z7773,(R u65 Z233 65)⟩,⟨Z1236,Z5188,Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z5982,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3001 106),Z6763,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R (R Z5277 u20 20) u84 84) u102 102),Z1362,Z1362⟩,⟨(R u106 Z2387 106),Z6124,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3164 127),Z6913,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,Z4534,Z689,Z689⟩,⟨(R Z1525 u22 22),Z5550,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2622 113),Z6282,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3297 127),(R Z7120 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R Z7586 u94 94),(R u1 Z43 1)⟩,⟨Z963,Z5104,Z963,Z963⟩,⟨Z1934,(R Z5807 u102 102),Z1934,Z1934⟩,⟨(R (R Z2882 u24 24) u40 40),Z6672,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z281 86),Z3759,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1283,(R (R Z5222 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u44 Z2248 44),Z6024,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3030 63),Z6814,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4030,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1397 12),(R (R Z5301 u20 20) u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u104 Z2495 104),Z6164,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3208,Z7006,Z3208,Z3208⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4769 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1630 u24 24),Z5585,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u20 20),Z6348,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3335,Z7169,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7632,(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),(R Z5139 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 Z2061 104),Z5834,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2914 49),Z6718,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R (R Z5241 u20 20) u84 84),Z1300,Z1300⟩,⟨Z2329,(R Z6060 u94 94),Z2329,Z2329⟩,⟨Z3082,(R Z6836 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4210 u20 20) u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5464 u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),Z6200,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),Z7055,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4822,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,(R Z5708 u102 102),Z1786,Z1786⟩,⟨(R u49 Z2707 49),Z6479,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3399,Z7226,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3675,Z7684,(R Z190 u84 84)⟩,⟨Z1142,(R Z5160 u102 102),Z1142,Z1142⟩,⟨Z2102,Z5871,Z2102,Z2102⟩,⟨(R u113 Z2958 113),Z6739,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3840,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1323,(R (R (R Z5259 u20 20) u84 84) u102 102),Z1323,Z1323⟩,⟨Z2358,Z6098,Z2358,Z2358⟩,⟨(R Z3120 u108 108),Z6873,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4249 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),Z5522,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6242,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u63 Z3265 63),Z7098,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4870 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z1826 44),Z5745,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2764,(R Z6530 u94 94),Z2764,Z2764⟩,⟨Z3464,Z7268,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,Z7433,(R u65 Z22 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5062 u20 20) u84 84),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1896,Z5785,Z1896,Z1896⟩,⟨(R u127 Z2837 127),Z6623,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3733,Z7794,Z244⟩,⟨Z1251,(R (R Z5208 u20 20) u84 84),Z1251,Z1251⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5996,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u106 Z3005 106),Z6780,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R (R Z5282 u20 20) u84 84) u102 102),Z1370,Z1370⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨Z3177,(R Z6960 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z693,Z4574,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5555 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6291,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3316,(R Z7126 u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3591,Z7602,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z967 u84 84),Z5110,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1948 u40 40),(R Z5811 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2886,Z6696,Z2886,Z2886⟩⟩,⟨⟨(R u86 Z290 86),Z3763,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1288,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1288,Z1288⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6031,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3045 127),(R Z6818 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4123 u20 20) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1404 12),(R (R Z5305 u20 20) u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2511 49),Z6168,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3220,Z7032,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4775 u20 20) u84 84) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1655 u94 94),Z5607,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2681,Z6428,Z2681,Z2681⟩,⟨Z3352,(R Z7177 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R Z7639 u94 94),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z5144,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2065 104),Z5856,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2926 49),Z6723,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z353,Z3814,Z353,Z353⟩,⟨Z1304,(R (R Z5245 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2341,Z6071,Z2341,Z2341⟩,⟨(R u44 Z3087 44),Z6850,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R (R Z4218 u20 20) u84 84) u102 102),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1452,(R Z5477 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2536 113),Z6211,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),Z7069,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4851,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,(R Z5719 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6490,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3417,Z7235,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z194,Z3682,(R Z7702 u94 94),Z194⟩,⟨(R u88 Z1156 88),(R Z5164 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),Z5954,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,Z6745,Z2978,Z2978⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨Z1330,(R (R Z5264 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2368,Z6103,Z2368,Z2368⟩,⟨Z3124,Z6881,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),(R Z4387 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,Z5531,Z1499,Z1499⟩,⟨(R u113 Z2574 113),(R Z6250 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3269 63),Z7104,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4875 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5749,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R Z2778 u22 22),Z6572,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3489,Z7288,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,Z7453,(R u65 Z29 65)⟩,⟨(R Z914 u84 84),(R (R Z5067 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1917,(R Z5792 u102 102),Z1917,Z1917⟩,⟨(R u127 Z2849 127),Z6659,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z262,Z3741,Z7815,Z262⟩,⟨Z1262,(R (R Z5212 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2215,Z6007,Z2215,Z2215⟩,⟨(R u106 Z3010 106),Z6785,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z3939 u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1382,(R (R Z5287 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6147,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,Z6974,Z3195,Z3195⟩⟩,⟨⟨Z702,Z4722,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5565,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6317,Z2645,Z2645⟩,⟨Z3320,Z7149,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3598,Z7609,(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1044 u22 22),Z5116,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2001 u40 40),(R Z5815 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2897 104),Z6704,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R (R Z5231 u20 20) u84 84),Z1292,Z1292⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6038,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u127 Z3056 127),Z6825,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4158,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u12 Z1413 12),(R (R Z5309 u20 20) u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2517 49),Z6176,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3227 u94 94),Z7040,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4780 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5654 u102 102),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2694,Z6446,Z2694,Z2694⟩,⟨Z3372,Z7215,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3661,Z7663,Z139⟩,⟨(R u86 Z1112 86),Z5149,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5860,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2935,Z6729,Z2935,Z2935⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3826,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1308,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1308,Z1308⟩,⟨Z2345,Z6080,Z2345,Z2345⟩,⟨Z3101,Z6857,Z3101,Z3101⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z4234 u20 20) u84 84),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1465,Z5497,Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z6222,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z7074,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4857,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1800,(R Z5723 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2743 113),(R Z6503 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,(R Z7240 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3697,(R Z7720 u94 94),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5178,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2115 106),Z5958,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2988 u42 42),Z6749,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1337 u94 94),(R (R (R Z5268 u20 20) u84 84) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2372,Z6108,Z2372,Z2372⟩,⟨(R u63 Z3137 63),Z6886,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4426,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,Z5537,Z1506,Z1506⟩,⟨Z2594,Z6262,Z2594,Z2594⟩,⟨(R u63 Z3273 63),Z7109,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4891,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1851 104),(R Z5756 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u86 Z2792 86),Z6588,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3496,Z7292,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32723 ok32723)
