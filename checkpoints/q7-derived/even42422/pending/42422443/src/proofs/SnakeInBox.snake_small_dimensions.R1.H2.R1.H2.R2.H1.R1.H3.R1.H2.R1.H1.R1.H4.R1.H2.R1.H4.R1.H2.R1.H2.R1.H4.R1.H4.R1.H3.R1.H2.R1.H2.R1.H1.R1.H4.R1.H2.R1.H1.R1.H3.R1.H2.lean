import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s17116 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 860280998456541222) (lf 90117) (lf 90117)) (lf 59927477723173) (lf 1990885) (lf 3342685)) (node (node (lf 11611119757) (lf 108858899685446) (lf 11611119757) (lf 11611119757)) (lf 68723839311931) (lf 17248952529) (lf 131952938975276)) (node (node (lf 3959660571) (lf 9002839845076273135624) (lf 3959660571) (lf 3959660571)) (lf 14027415693) (lf 16980599019) (lf 8265123235300205346880)) (node (node (lf 1843361) (lf 7674737337554715590692) (lf 1843361) (lf 1843361)) (lf 15101272279) (lf 17248952545) (lf 860278797688422412))) (node (node (node (lf 106501) (lf 860285396771553322) (lf 106501) (lf 106501)) (lf 855780147877691534) (lf 7986798631) (lf 3285391)) (node (node (lf 10134659219) (lf 972891881539829840) (lf 10134659219) (lf 10134659219)) (lf 1135012671898730668) (lf 2007157) (lf 138550143057966)) (node (node (lf 51129237020685) (lf 6272631652368769122316) (lf 51129237020685) (lf 51129237020685)) (lf 113813078204559) (lf 139105067245789) (lf 123159932829786)) (node (node (lf 1324114369164140550) (lf 7969822193439333613606) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 9224371956933029675162) (lf 3326229) (lf 1004423672578670604))) (node (node (node (lf 11208351879) (lf 972882534818578482) (lf 11208351879) (lf 11208351879)) (lf 102266796662930) (lf 136355549855972) (lf 3473789)) (node (node (lf 10537312389) (lf 118760074477656) (lf 10537312389) (lf 10537312389)) (lf 9445602264933595545760) (lf 8121147495) (lf 123157785346106)) (node (node (lf 8117414157133615939732) (lf 7305757406889440149516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1522279352254513235) (lf 909407) (lf 666607518017028104)) (node (node (lf 101166211170440) (lf 891813888537444408) (lf 101166211170440) (lf 101166211170440)) (lf 15101304989) (lf 3309875) (lf 1004417076045676564))) (node (node (node (lf 11476787339) (lf 105015977803836) (lf 11476787339) (lf 11476787339)) (lf 2039993) (lf 7584211047) (lf 119857237147676)) (node (node (lf 14564139159) (lf 6789140484234552836104) (lf 14564139159) (lf 14564139159)) (lf 729169) (lf 13872528070710259286072) (lf 131956428636256)) (node (node (lf 1564823) (lf 6936741473815424745508) (lf 1564823) (lf 1564823)) (lf 135804250415315) (lf 2105473) (lf 1004418174752014344)) (node (lf 1053944578930204810) (lf 106390194929471083827036192) (lf 3457353) (lf 909832139095752740)))) (node (node (node (node (lf 1161938600137375748) (lf 891817740720455718) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 95119232770189) (lf 133056612319460) (lf 3440993)) (node (node (lf 13892706443) (lf 1099000917913403462) (lf 13892706443) (lf 13892706443)) (lf 68723839311901) (lf 7852679219) (lf 8855301941074556616748)) (node (node (lf 10537361555) (lf 7674737322161552801800) (lf 10537361555) (lf 10537361555)) (lf 13960298636) (lf 16846315707) (lf 117661569302606)) (node (node (lf 160535408902181) (lf 9002902910864219226148) (lf 160535408902181) (lf 160535408902181)) (lf 1794139) (lf 3187075) (lf 846753702135431180))) (node (node (node (lf 9463472261) (lf 909832139498405930) (lf 9463472261) (lf 9463472261)) (lf 8781505959233624260750) (lf 1892551) (lf 3309941)) (node (node (lf 12013723795) (lf 114356457824336) (lf 12013723795) (lf 12013723795)) (lf 1564735) (lf 1675407238955417700) (lf 8265006131814288850990)) (node (node (lf 103914386186389) (lf 7969732107153134878732) (lf 103914386186389) (lf 103914386186389)) (lf 8781650092566125265038) (lf 141304224719037) (lf 136354475212896)) (node (node (lf 12282290311) (lf 7674674290458467172394) (lf 12282290311) (lf 12282290311)) (lf 68725987057755) (lf 3178789) (lf 1098983321835044876))) (node (node (node (lf 13356032135) (lf 909828286174543928) (lf 13356032135) (lf 13356032135)) (lf 1089973376620322962) (lf 7181262891) (lf 3506559)) (node (node (lf 1237127) (lf 120953527591004) (lf 1237127) (lf 1237127)) (lf 1630279) (lf 16712130791) (lf 117660629778496)) (node (node (lf 778273) (lf 891789699281633292) (lf 778273) (lf 778273)) (lf 133605361377491) (lf 2105583) (lf 860278797419986952)) (node (node (lf 102816082665643) (lf 936849884811231288) (lf 102816082665643) (lf 102816082665643)) (lf 1826911) (lf 3350935) (lf 990873288258060308))) (node (node (node (lf 13624500363) (lf 909835982755938374) (lf 13624500363) (lf 13624500363)) (lf 94905178124558541550600218) (lf 16175194319) (lf 9298167905236374257692)) (node (node (lf 12416360585) (lf 7969732104954111623176) (lf 12416360585) (lf 12416360585)) (lf 1486246157188972619) (lf 16712130745) (lf 8265069186607118663734)) (node (node (lf 8191210140627507527822) (lf 7969795170742057713700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 135804116164807) (lf 8658034801) (lf 990866691188293640)) (node (lf 4094009387) (lf 141302345441489) (lf 3342667) (lf 945860936114782244)))) (node (node (node (node (lf 1138823) (lf 945847187588923430) (lf 1138823) (lf 1138823)) (lf 95119165653132) (lf 7315693605) (lf 3539297)) (node (node (lf 927837190347636870) (lf 972888576562495562) (lf 927837190347636870) (lf 927837190347636870)) (lf 103916399599773) (lf 16443662547) (lf 123156845821996)) (node (node (lf 12550627475) (lf 936823496532164616) (lf 12550627475) (lf 12550627475)) (lf 1695823) (lf 2072701) (lf 8043744299713359953998)) (node (node (lf 11611185285) (lf 8117504231320823922724) (lf 11611185285) (lf 11611185285)) (lf 138003542139091) (lf 3326211) (lf 909804096918732812))) (node (node (node (lf 11074183301) (lf 105014769844266) (lf 11074183301) (lf 11074183301)) (lf 925743) (lf 15503777959) (lf 3424633)) (node (node (lf 14161436819) (lf 972892974609006674) (lf 14161436819) (lf 14161436819)) (lf 1564859) (lf 1135043461982863588) (lf 8855446057362144362542)) (node (node (lf 121506840682645) (lf 6789167508031340363788) (lf 121506840682645) (lf 121506840682645)) (lf 794705) (lf 1153060609606975676) (lf 8855419057754612645974)) (node (node (lf 1368229) (lf 7674692304856976687146) (lf 1368229) (lf 1368229)) (lf 1567320846489067610) (lf 3309861) (lf 860278798225293332))) (node (node (node (lf 1138699) (lf 105015709368376) (lf 1138699) (lf 1138699)) (lf 9076653869361651826838) (lf 16846250155) (lf 102265050841116)) (node (node (lf 12282159239) (lf 134148204101727) (lf 12282159239) (lf 12282159239)) (lf 118211393151111) (lf 16577880247) (lf 138551351017536)) (node (node (lf 1319055) (lf 972854492574449676) (lf 1319055) (lf 1319055)) (lf 133055538446547) (lf 2056431) (lf 860290892048072712)) (node (node (lf 129205167038635) (lf 936852083834486844) (lf 129205167038635) (lf 129205167038635)) (lf 778319) (lf 3178821) (lf 860280998322323492))) (node (node (node (lf 3020136461) (lf 945864779774967878) (lf 3020136461) (lf 3020136461)) (lf 138001394393259) (lf 16040911055) (lf 8855220876281263800364)) (node (node (lf 14564139169) (lf 6936723444023752441864) (lf 14564139169) (lf 14564139169)) (lf 12175328519692063694858) (lf 16712114361) (lf 9298167921729048674362)) (node (node (lf 6509830173) (lf 8117396144929766834212) (lf 6509830173) (lf 6509830173)) (lf 9076798002144061571222) (lf 8657838145) (lf 1098983321566609416)) (node (lf 59927477723179) (lf 9445746397716005126304) (lf 3227987) (lf 1004421475165995044)))) (node (node (node (node (lf 1409359877) (lf 990883183862710310) (lf 1409359877) (lf 1409359877)) (lf 3154468903) (lf 2007269) (lf 3244397)) (node (node (lf 1204243) (lf 122609103372362) (lf 1204243) (lf 1204243)) (lf 139101174472877) (lf 16846315731) (lf 105564793733166)) (node (node (lf 14698373275) (lf 9002983960264349253640) (lf 14698373275) (lf 14698373275)) (lf 114912858300559) (lf 68726792364093) (lf 8855446074954330406990)) (node (node (lf 56628540203047) (lf 972867686713983012) (lf 56628540203047) (lf 56628540203047)) (lf 120410684874907) (lf 3326221) (lf 945832893937762316))) (node (node (node (lf 9597689991) (lf 891810589130145842) (lf 9597689991) (lf 9597689991)) (lf 1378164161762451474) (lf 16712081637) (lf 3187075)) (node (node (lf 1243008891726479364) (lf 115455969452114) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 4362575929) (lf 138554908754148) (lf 123157516910646)) (node (node (lf 121508719730837) (lf 7305739392490930634764) (lf 121508719730837) (lf 121508719730837)) (lf 16174948559) (lf 1153060609204125884) (lf 115461539487826)) (node (node (lf 12416491657) (lf 7969840214434912895026) (lf 12416491657) (lf 12416491657)) (lf 16980353243) (lf 3309867) (lf 860290892853379092))) (node (node (node (lf 9597722763) (lf 936852082962071612) (lf 9597722763) (lf 9597722763)) (lf 1515703) (lf 13429734148749317144620) (lf 138548935098396)) (node (node (lf 12416376981) (lf 7969624018563054534664) (lf 12416376981) (lf 12416376981)) (lf 126458200121478) (lf 9150697582724241866934) (lf 1966192)) (node (node (lf 1269903) (lf 7969732111551181389844) (lf 1269903) (lf 1269903)) (lf 1089990970954113170) (lf 2023615) (lf 909801897895477256)) (node (node (lf 129205167022219) (lf 7969930297422576746566) (lf 129205167022219) (lf 129205167022219)) (lf 1827023) (lf 3342661) (lf 860290893927120932))) (node (node (node (lf 11610988683) (lf 1004421477447696454) (lf 11610988683) (lf 11610988683)) (lf 9224227824150619963546) (lf 1974385) (lf 105564659515436)) (node (node (lf 972878685320429716) (lf 7305739390291907379208) (lf 972878685320429716) (lf 972878685320429716)) (lf 15772377291) (lf 9445854497302812229816) (lf 117660629778496)) (node (node (lf 1319069) (lf 7748479277853414228004) (lf 1319069) (lf 1319069)) (lf 6510288983) (lf 17249050817) (lf 666609717040283660)) (node (lf 7315234853) (lf 942181) (lf 3490139) (lf 90167202013220))))) (node (node (node (node (node (lf 155653) (lf 860285396503117862) (lf 155653) (lf 155653)) (lf 59926403915789) (lf 1925351) (lf 3318163)) (node (node (lf 774704907278172292) (lf 122608834936902) (lf 774704907278172292) (lf 774704907278172292)) (lf 68723570860061) (lf 140753663541456) (lf 138550008840236)) (node (node (lf 6107144219) (lf 7674692286165279014920) (lf 6107144219) (lf 6107144219)) (lf 14832722061) (lf 16980599003) (lf 8855446067257749012544)) (node (node (lf 15101075617) (lf 7969885242734605287460) (lf 15101075617) (lf 15101075617)) (lf 16711885015) (lf 17248952513) (lf 747674510333100044))) (node (node (node (lf 2483200005) (lf 860288695306485802) (lf 2483200005) (lf 2483200005)) (lf 1071961176664260774) (lf 6912794663) (lf 3457393)) (node (node (lf 10403094675) (lf 972891875097378896) (lf 10403094675) (lf 10403094675)) (lf 1135012671898730652) (lf 68727597867109) (lf 7084369475098456277038)) (node (node (lf 85837127663781805736280084) (lf 6936714439023520940044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8781650092566125297862) (lf 139105067245757) (lf 131956025983066)) (node (node (lf 12282355879) (lf 7674692302657953431590) (lf 12282355879) (lf 12282355879)) (lf 9224371956933029609626) (lf 3375389) (lf 105012756578316))) (node (node (node (lf 13355835527) (lf 860290895269298232) (lf 13355835527) (lf 13355835527)) (lf 133053390700723) (lf 1925227) (lf 3506557)) (node (node (lf 85771907383428) (lf 118754504335448) (lf 85771907383428) (lf 85771907383428)) (lf 1153027620231151776) (lf 8121147447) (lf 138550948364346)) (node (node (lf 8117414157133615939724) (lf 7674692288364302270476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1522266157846519826) (lf 115457138689183988937637950) (lf 860277697908342792)) (node (node (lf 1400875) (lf 9002902921859335503928) (lf 1400875) (lf 1400875)) (lf 139103322218653) (lf 3359035) (lf 945837291984273428))) (node (node (node (lf 13624270987) (lf 1098983325056270396) (lf 13624270987) (lf 13624270987)) (lf 1531963) (lf 7449731119) (lf 123155772080156)) (node (node (lf 10805747849) (lf 6936714436824497684488) (lf 10805747849) (lf 10805747849)) (lf 663561) (lf 16712130805) (lf 138553498501216)) (node (node (lf 1826967) (lf 7674611236765148987428) (lf 1826967) (lf 1826967)) (lf 119311441748119) (lf 8658067577) (lf 972882532000006152)) (node (lf 1053944579064422538) (lf 123709890961617) (lf 3162443) (lf 909817291058266148)))) (node (node (node (node (lf 1106053) (lf 936853736994242598) (lf 1106053) (lf 1106053)) (lf 103915460059277) (lf 1876069) (lf 3473761)) (node (node (lf 11745222791) (lf 936859779543466058) (lf 11745222791) (lf 11745222791)) (lf 68723570745373) (lf 7718199347) (lf 9150449846254446313516)) (node (node (lf 10537361547) (lf 7969885227341442498568) (lf 10537361547) (lf 10537361547)) (lf 120960239353996) (lf 16846250203) (lf 119860592590926)) (node (node (lf 1315106069726666756) (lf 8117477209723059650596) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 51133398278219) (lf 3219847) (lf 891817738975625228))) (node (node (node (lf 10000343173) (lf 945860936517435434) (lf 10000343173) (lf 10000343173)) (lf 4362461229) (lf 1892519) (lf 3342709)) (node (node (lf 14161207443) (lf 1098992666073096272) (lf 14161207443) (lf 14161207443)) (lf 532543) (lf 1675407239156768868) (lf 8855301942174068244526)) (node (node (lf 121506572230805) (lf 738667311950757900) (lf 121506572230805) (lf 121506572230805)) (lf 8781650092016033906830) (lf 141304224522429) (lf 138553498501216)) (node (node (lf 1035927981531652230) (lf 7969822195638356869162) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 53332555816989) (lf 3195173) (lf 1098955282677751820))) (node (node (node (lf 7305658333200028598407) (lf 1004417078461595704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 31339772796967) (lf 16040943819) (lf 94568469331996)) (node (node (lf 1499287) (lf 122610311331932) (lf 1499287) (lf 1499287)) (lf 5839118407) (lf 16712130775) (lf 123158187999296)) (node (node (lf 778267) (lf 7748569336651822268428) (lf 778267) (lf 778267)) (lf 120410953375891) (lf 2105567) (lf 747672311309844488)) (node (node (lf 96218878664843) (lf 972878681830260792) (lf 96218878664843) (lf 96218878664843)) (lf 794719) (lf 3506497) (lf 81371108990996))) (node (node (node (lf 7453250302387237781643) (lf 936857586962661446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 103916399648939) (lf 16175194287) (lf 95669054717996)) (node (node (lf 14563844233) (lf 8117306057544056471560) (lf 14563844233) (lf 14563844233)) (lf 1486237360290619402) (lf 17249018101) (lf 105565599039546)) (node (node (lf 1318945) (lf 6936804524210208047140) (lf 1318945) (lf 1318945)) (lf 118211661586583) (lf 8658034785) (lf 1004423672310235144)) (node (lf 3020251149) (lf 123709622460577) (lf 3440975) (lf 945846088077295652)))) (node (node (node (node (lf 1204359) (lf 972882534013272102) (lf 1204359) (lf 1204359)) (lf 103365704237196) (lf 958565) (lf 3162467)) (node (node (lf 106505) (lf 990902975072010314) (lf 106505) (lf 106505)) (lf 139100906021037) (lf 16443662515) (lf 9298167914032467279916)) (node (node (lf 14698111123) (lf 7969939270536971042824) (lf 14698111123) (lf 14698111123)) (lf 100949364644900102929432590) (lf 68727732084845) (lf 8265105228598277226574)) (node (node (lf 15369347237) (lf 936838889694953508) (lf 15369347237) (lf 15369347237)) (lf 121510733439131) (lf 3178765) (lf 1004413776973873164))) (node (node (node (lf 738671712145571973) (lf 93465736896554) (lf 738671712145571973) (lf 738671712145571973)) (lf 532525) (lf 16712081639) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 990907379560972370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564855) (lf 1135043461982863588) (lf 102266795671606)) (node (node (lf 103914654638221) (lf 6936741460621285212172) (lf 103914654638221) (lf 103914654638221)) (lf 925777) (lf 9445872513900345000124) (lf 8855446079352376918102)) (node (node (lf 12416508041) (lf 846770195682263082) (lf 12416508041) (lf 12416508041)) (lf 1567305453124927516) (lf 3326245) (lf 747678908379611156))) (node (node (node (lf 2885787659) (lf 1098983324787834936) (lf 2885787659) (lf 2885787659)) (lf 1515577) (lf 15772246187) (lf 105563585773596)) (node (node (lf 14429642887) (lf 6051162634893771505672) (lf 14429642887) (lf 14429642887)) (lf 126458200178887) (lf 16577781975) (lf 123159127523406)) (node (node (lf 1564833) (lf 1098955282677858316) (lf 1564833) (lf 1564833)) (lf 119861130453138) (lf 2056415) (lf 891817738707189768)) (node (node (lf 129204227498123) (lf 7969939299124273365052) (lf 129204227498123) (lf 129204227498123)) (lf 1843423) (lf 3227973) (lf 1004396186398179364))) (node (node (node (lf 9887652997285959254020) (lf 1004418178912763974) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 7010609527555859234970) (lf 16040911023) (lf 9150368781461153497132)) (node (node (lf 14564139145) (lf 6789167505832317108232) (lf 14564139145) (lf 14564139145)) (lf 14698537163) (lf 17249018073) (lf 113262583201856)) (node (node (lf 532513) (lf 7305757420083579682852) (lf 532513) (lf 532513)) (lf 9076798002144061472918) (lf 17249050873) (lf 1098953083654496264)) (node (lf 59926403964941) (lf 9445746397715736690848) (lf 3277139) (lf 990882084351082532)))) (node (node (node (node (lf 2483101701) (lf 105014501408806) (lf 2483101701) (lf 2483101701)) (lf 96218744414351) (lf 1876133) (lf 3260781)) (node (node (lf 3422724115) (lf 1098989367538212938) (lf 3422724115) (lf 3422724115)) (lf 139101174472861) (lf 16846315699) (lf 1425454)) (node (node (lf 8043618171440365453450) (lf 6051198665889813790732) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 131405666967751) (lf 114852675792889672658419804) (lf 119861129461846)) (node (node (lf 56628003266567) (lf 9002983975657512042532) (lf 56628003266567) (lf 56628003266567)) (lf 138003407855771) (lf 3178773) (lf 972882532268441612))) (node (node (node (lf 10134560903) (lf 936846585403932722) (lf 10134560903) (lf 10134560903)) (lf 1378164162030886930) (lf 1974501) (lf 3219847)) (node (node (lf 151734014066692) (lf 1098993765584724050) (lf 151734014066692) (lf 151734014066692)) (lf 96718788228421268288241696) (lf 138555110105316) (lf 138550679928886)) (node (node (lf 121508719730829) (lf 7674674273965792755724) (lf 121508719730829) (lf 121508719730829)) (lf 132506252353743) (lf 1056863) (lf 118760074371160)) (node (node (lf 1515685) (lf 7305757431078695960632) (lf 1515685) (lf 1515685)) (lf 14832853149) (lf 3326251) (lf 891794096455729172))) (node (node (node (lf 10403029131) (lf 945860937725395004) (lf 10403029131) (lf 10403029131)) (lf 16711622839) (lf 13429788193594314407980) (lf 8264979100320919928860)) (node (node (lf 14563860629) (lf 630578721870413832) (lf 14563860629) (lf 14563860629)) (lf 663623) (lf 2039929) (lf 2031736)) (node (node (lf 1564827) (lf 738671709997269012) (lf 1564827) (lf 1564827)) (lf 1761367) (lf 1958111) (lf 936853734980976648)) (node (node (lf 837765199746654346) (lf 936857581392625734) (lf 837765199746654346) (lf 837765199746654346)) (lf 106389051217826615441096736) (lf 3162439) (lf 891817740586237988))) (node (node (node (lf 95118293049477) (lf 990900776048754758) (lf 95118293049477) (lf 95118293049477)) (lf 9224227823600260169882) (lf 7584194641) (lf 1409068)) (node (node (lf 972878684649324680) (lf 7674674271766769500168) (lf 972878684649324680) (lf 972878684649324680)) (lf 129207314800843) (lf 8389615675) (lf 123158187999296)) (node (node (lf 12953329821) (lf 7969840206738331500580) (lf 12953329821) (lf 12953329821)) (lf 8120901719) (lf 17249018097) (lf 860277698176778252)) (node (lf 4094009357) (lf 1594336947366314084) (lf 3178845) (lf 122606553235492))))) (node (node (node (node (node (lf 155655) (lf 860288695038050342) (lf 155655) (lf 155655)) (lf 59927477723149) (lf 1990887) (lf 3375457)) (node (node (lf 5301985295) (lf 1098987173548294214) (lf 5301985295) (lf 5301985295)) (lf 35738221912093) (lf 1990771) (lf 105564659515436)) (node (node (lf 6107127827) (lf 7969840191345168711688) (lf 6107127827) (lf 6107127827)) (lf 14832771213) (lf 16980598971) (lf 9150593972437638709312)) (node (node (lf 1351717) (lf 8117459195324550135844) (lf 1351717) (lf 1351717)) (lf 16711950553) (lf 17248821441) (lf 860280996711710732))) (node (node (node (lf 172037) (lf 860290894329774122) (lf 172037) (lf 172037)) (lf 1071961176664260750) (lf 1958119) (lf 3482023)) (node (node (lf 12013707411) (lf 990906273606893648) (lf 12013707411) (lf 12013707411)) (lf 9298023808194401632412) (lf 1675407239156768882) (lf 8855256906177794457646)) (node (node (lf 85837127663781805736280076) (lf 7305649320498383061004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8191291231262545068174) (lf 139105067049149) (lf 138553095848026)) (node (node (lf 11745419399) (lf 7969840207837843128358) (lf 11745419399) (lf 11745419399)) (lf 9224371956382669815962) (lf 3391773) (lf 76973062479884))) (node (node (node (lf 11208417415) (lf 1004411580903374904) (lf 11208417415) (lf 11208417415)) (lf 133053122240658) (lf 7315742795) (lf 3359103)) (node (node (lf 5838921751) (lf 1098997069152944216) (lf 5838921751) (lf 5838921751)) (lf 1153027620231119008) (lf 7986667575) (lf 113262583201856)) (node (node (lf 8117414155484147122316) (lf 846753703007846412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1522279352254488594) (lf 2105595) (lf 738665112055087112)) (node (node (lf 10994736874783114616842) (lf 7969903268128231079992) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 16980353181) (lf 3440955) (lf 972882532805312532))) (node (node (node (lf 11476885643) (lf 1098981670956818492) (lf 11476885643) (lf 11476885643)) (lf 33539064487979) (lf 16175194347) (lf 136349911810076)) (node (node (lf 12416458901) (lf 7305649318299359805448) (lf 12416458901) (lf 12416458901)) (lf 729097) (lf 136905775554777) (lf 138554572243056)) (node (node (lf 1564815) (lf 7969759141945038684196) (lf 1564815) (lf 1564815)) (lf 135804250415303) (lf 8658067569) (lf 972852292678778888)) (node (lf 1417261) (lf 141302345474265) (lf 3244363) (lf 1004413778584485924)))) (node (node (node (node (lf 1138821) (lf 936839988334166054) (lf 1138821) (lf 1138821)) (lf 103915460010125) (lf 7852630117) (lf 3490145)) (node (node (lf 13892706439) (lf 945866978798223434) (lf 13892706439) (lf 13892706439)) (lf 106115557187757) (lf 16577896691) (lf 9298023798844391161900)) (node (node (lf 12550643867) (lf 891787500258377736) (lf 12550643867) (lf 12550643867)) (lf 14765605004) (lf 16846250171) (lf 123159127523406)) (node (node (lf 160535408844804) (lf 909817291930681380) (lf 160535408844804) (lf 160535408844804)) (lf 104576584825608357357961242) (lf 3285391) (lf 891789698409218060))) (node (node (node (lf 10000375941) (lf 972882534281707562) (lf 10000375941) (lf 10000375941)) (lf 385069) (lf 16040911047) (lf 3252619)) (node (node (lf 12013756563) (lf 1099000918584492112) (lf 12013756563) (lf 12013756563)) (lf 516155) (lf 139104933028083) (lf 123156980039726)) (node (node (lf 88521223348365) (lf 9002749775282748817420) (lf 88521223348365) (lf 88521223348365)) (lf 1712209) (lf 139104664395965) (lf 138555109113976)) (node (node (lf 12416508069) (lf 8117396148228301717546) (lf 12416508069) (lf 12416508069)) (lf 68725718605853) (lf 3227941) (lf 860277698713649172))) (node (node (node (lf 1122439) (lf 972882535221231672) (lf 1122439) (lf 1122439)) (lf 7010591510958326464662) (lf 16040943787) (lf 95667980976156)) (node (node (lf 1761431) (lf 1098999263142862940) (lf 1761431) (lf 1761431)) (lf 12027736550504854511622) (lf 16712130743) (lf 131954281152576)) (node (node (lf 1319067) (lf 936825695555420172) (lf 1319067) (lf 1319067)) (lf 133605092909203) (lf 2105535) (lf 860288693024784392)) (node (node (lf 129204361732267) (lf 7969885255928744820796) (lf 129204361732267) (lf 129204361732267)) (lf 778331) (lf 3522881) (lf 1098959680724262932))) (node (node (node (lf 1155085) (lf 936857580520210502) (lf 1155085) (lf 1155085)) (lf 138001394393267) (lf 16040943823) (lf 7084333445201925619756)) (node (node (lf 14564139157) (lf 738665112927502344) (lf 14564139157) (lf 14564139157)) (lf 1486246156383641610) (lf 141303956283609) (lf 8265006138411358617658)) (node (node (lf 270365) (lf 7305739405685070168100) (lf 270365) (lf 270365)) (lf 9076798002144061571270) (lf 8658034753) (lf 105012488142856)) (node (lf 7315234859) (lf 9445746397716005191888) (lf 3162451) (lf 972882533879054372)))) (node (node (node (node (lf 1204363) (lf 972868785353195558) (lf 1204363) (lf 1204363)) (lf 103365704188044) (lf 7852564517) (lf 3342691)) (node (node (lf 663565) (lf 1004423676739420234) (lf 663565) (lf 663565)) (lf 139100906021021) (lf 16577880275) (lf 100067235512366)) (node (node (lf 12550627467) (lf 8117540244724680163336) (lf 12550627467) (lf 12550627467)) (lf 114912858300615) (lf 68727329366109) (lf 8855401038958056620110)) (node (node (lf 125355869642884) (lf 9002947946860493013028) (lf 125355869642884) (lf 125355869642884)) (lf 138003542139083) (lf 3260685) (lf 936825694683004940))) (node (node (node (lf 2617319431) (lf 1098983323848310826) (lf 2617319431) (lf 2617319431)) (lf 925741) (lf 1974503) (lf 3473785)) (node (node (lf 1220629) (lf 990907373118521426) (lf 1220629) (lf 1220629)) (lf 1564847) (lf 138555110105330) (lf 105565330604086)) (node (node (lf 103914386137229) (lf 7674611223571009454092) (lf 103914386137229) (lf 103914386137229)) (lf 7584096337) (lf 1153060609606779068) (lf 8855446081551400173658)) (node (node (lf 1515687) (lf 936842188229836842) (lf 1515687) (lf 1515687)) (lf 15101305051) (lf 3211559) (lf 860280997248581652))) (node (node (node (lf 5033271307) (lf 891816086688284732) (lf 5033271307) (lf 5033271307)) (lf 66524816023607) (lf 1126030764498567338) (lf 1277980)) (node (node (lf 14429905047) (lf 6789032397843495747592) (lf 14429905047) (lf 14429905047)) (lf 117661570228358) (lf 16577781943) (lf 1785946)) (node (node (lf 1826977) (lf 6936714443421567451156) (lf 1826977) (lf 1826977)) (lf 133055269986450) (lf 2056383) (lf 891787499385962504)) (node (node (lf 102816082649227) (lf 945859283089244220) (lf 102816082649227) (lf 102816082649227)) (lf 1827035) (lf 3260741) (lf 860285396368900132))) (node (node (node (lf 95118293049483) (lf 972886383981690950) (lf 95118293049483) (lf 95118293049483)) (lf 9224227824150620029098) (lf 16040714415) (lf 9297942734051098345516)) (node (node (lf 828750302433935496) (lf 6936741458422261956616) (lf 828750302433935496) (lf 828750302433935496)) (lf 15772278987) (lf 17249018041) (lf 7896134310629814681664)) (node (node (lf 794657) (lf 7453331372673524531236) (lf 794657) (lf 794657)) (lf 9076798001593970114710) (lf 17249050865) (lf 1099000913752653832)) (node (lf 4094009381) (lf 843877) (lf 3342675) (lf 1004423674189283364)))) (node (node (node (node (lf 73733) (lf 91266713640998) (lf 73733) (lf 73733)) (lf 131403384971431) (lf 16443547813) (lf 3309933)) (node (node (lf 5570207763) (lf 945870277333106768) (lf 5570207763) (lf 5570207763)) (lf 139100905906333) (lf 16309182643) (lf 123156980039726)) (node (node (lf 1286173) (lf 7674512144379207122956) (lf 1286173) (lf 1286173)) (lf 114912858267791) (lf 114852675792889672658288700) (lf 123159664394326)) (node (node (lf 56628540137479) (lf 990882085223497764) (lf 56628540137479) (lf 56628540137479)) (lf 138003407790235) (lf 3277077) (lf 972854491702034444))) (node (node (node (lf 11208302727) (lf 1004417078058942514) (lf 11208302727) (lf 11208302727)) (lf 102816619585683) (lf 2040037) (lf 3391869)) (node (node (lf 1243008891726479364) (lf 990910678095855704) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 869299194305118368) (lf 2023543) (lf 105565599039546)) (node (node (lf 6936696433977169445004) (lf 7969822179145682452492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16175079633) (lf 1007711) (lf 860264503768612872)) (node (node (lf 1351817) (lf 7674692312553558081592) (lf 1351817) (lf 1351817)) (lf 139103053766813) (lf 3162419) (lf 909808494965243924))) (node (node (node (lf 11476770955) (lf 972882535489667132) (lf 11476770955) (lf 11476770955)) (lf 1581241) (lf 13429788191944845590572) (lf 105563585773596)) (node (node (lf 12416376969) (lf 6051198663690790535176) (lf 12416376969) (lf 12416376969)) (lf 729159) (lf 66528305946681) (lf 2064508)) (node (node (lf 1826971) (lf 7674692292762348781588) (lf 1826971) (lf 1826971)) (lf 103367511432038939215052822) (lf 1958079) (lf 936823495659749384)) (node (node (lf 1053944579064430763) (lf 972886378411655238) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106390194929471084095537184) (lf 3211591) (lf 891802892548751396))) (node (node (node (lf 10537246853) (lf 1004423676470984774) (lf 10537246853) (lf 10537246853)) (lf 1548349) (lf 13577380161132323242064) (lf 119858310889516)) (node (node (lf 972878685320429704) (lf 7969822176946659196936) (lf 972878685320429704) (lf 972878685320429704)) (lf 1053962173398212746) (lf 8255135803) (lf 136352327729216)) (node (node (lf 15100813469) (lf 8117414159328276348964) (lf 15100813469) (lf 15100813469)) (lf 8120967257) (lf 17249018081) (lf 738667311078342668)) (node (lf 7315365933) (lf 1892581) (lf 3244381) (lf 1098983323445657636))))) (node (node (node (node (node (lf 155659) (lf 860290894061338662) (lf 155659) (lf 155659)) (lf 103915460059301) (lf 1990891) (lf 3408225)) (node (node (lf 11745222795) (lf 1098987168514957382) (lf 11745222795) (lf 11745222795)) (lf 68723839311917) (lf 7852679251) (lf 8265006130714777223212)) (node (node (lf 6107389979) (lf 846751503984590856) (lf 6107389979) (lf 6107389979)) (lf 14765654218) (lf 16846315739) (lf 9298167925027583557696)) (node (node (lf 160531650748420) (lf 891802893421166628) (lf 160531650748420) (lf 160531650748420)) (lf 136354476007638) (lf 3162371) (lf 860288693293219852))) (node (node (node (lf 303109) (lf 891806191083634730) (lf 303109) (lf 303109)) (lf 1071961176664227982) (lf 2023655) (lf 3277173)) (node (node (lf 14161191059) (lf 1004423677142073424) (lf 14161191059) (lf 14161191059)) (lf 1135012671898615964) (lf 1675405039932162148) (lf 105564793733166)) (node (node (lf 86322065875085) (lf 7674584201973245181964) (lf 86322065875085) (lf 86322065875085)) (lf 8781650092566125297806) (lf 141304224719069) (lf 131956428636256)) (node (node (lf 15503581351) (lf 846767996659007526) (lf 15503581351) (lf 15503581351)) (lf 1810525) (lf 3490077) (lf 122604942622732))) (node (node (node (lf 13355901063) (lf 909832140437930040) (lf 13355901063) (lf 13355901063)) (lf 133053390676114) (lf 7315742763) (lf 3383707)) (node (node (lf 1237139) (lf 1098997064119607384) (lf 1237139) (lf 1237139)) (lf 21744091140) (lf 16712130803) (lf 1572928)) (node (node (lf 8117414157133615890572) (lf 7969885229540465754124) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12470512453668972421138) (lf 2105591) (lf 1004392885984198664)) (node (node (lf 10994736881380184383498) (lf 7969930289725995352120) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1135030266232520860) (lf 3522875) (lf 972858889748545556))) (node (node (node (lf 13624369291) (lf 909835989198389318) (lf 13624369291) (lf 13624369291)) (lf 94905178124558541550665754) (lf 16175194343) (lf 138548935098396)) (node (node (lf 14563942549) (lf 7674584199774221926408) (lf 14563942549) (lf 14563942549)) (lf 1477229061658427400) (lf 16712130777) (lf 8855301946572114755638)) (node (node (lf 1826959) (lf 765702103854563364) (lf 1826959) (lf 1826959)) (lf 119311441649815) (lf 8658067553) (lf 1004421473286946824)) (node (lf 3020251173) (lf 141302345474209) (lf 3260747) (lf 936838888822538276)))) (node (node (node (node (lf 1204357) (lf 1004417077253636134) (lf 1204357) (lf 1204357)) (lf 103365704237220) (lf 893029) (lf 3514795)) (node (node (lf 13892968591) (lf 972888583004946506) (lf 13892968591) (lf 13892968591)) (lf 106115557187741) (lf 16846332147) (lf 8265069181109560524844)) (node (node (lf 14698127515) (lf 7969930263337716285448) (lf 14698127515) (lf 14698127515)) (lf 14765654156) (lf 16846119099) (lf 131955220676686)) (node (node (lf 1315106069726666756) (lf 9002920925262728740900) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 121510733439179) (lf 3318163) (lf 1004411577950584844))) (node (node (node (lf 11074117765) (lf 990896932791222314) (lf 11074117765) (lf 11074117765)) (lf 532527) (lf 16577781959) (lf 3375481)) (node (node (lf 14161240211) (lf 972892981051457618) (lf 14161240211) (lf 14161240211)) (lf 1581247) (lf 139104933028069) (lf 136351119769646)) (node (node (lf 103914654638229) (lf 7674593209172499939340) (lf 103914654638229) (lf 103914654638229)) (lf 663631) (lf 1153060609606975708) (lf 8265123247394833252438)) (node (node (lf 11208532105) (lf 9002839863767970807850) (lf 11208532105) (lf 11208532105)) (lf 68725987057693) (lf 3260709) (lf 738671709124853780))) (node (node (node (lf 1122437) (lf 1004421476508172344) (lf 1122437) (lf 1122437)) (lf 9076653869361651925142) (lf 16846250187) (lf 100066027552796)) (node (node (lf 14429642899) (lf 134153237332076) (lf 14429642899) (lf 14429642899)) (lf 127008023109831) (lf 16577880279) (lf 136352327729216)) (node (node (lf 1319063) (lf 9002947933666353479692) (lf 1319063) (lf 1319063)) (lf 133605361344659) (lf 2056439) (lf 1004403881100640264)) (node (node (lf 102815948431499) (lf 891816087560699964) (lf 102815948431499) (lf 102815948431499)) (lf 778327) (lf 3547567) (lf 860278799299035172))) (node (node (node (lf 1946263557) (lf 1004417079401119814) (lf 1946263557) (lf 1946263557)) (lf 103916399583387) (lf 16040943791) (lf 8264925065921484406828)) (node (node (lf 14563942537) (lf 9002749773083725561864) (lf 14563942537) (lf 14563942537)) (lf 1486246157188947978) (lf 16712114393) (lf 8265123232001670463546)) (node (node (lf 4362346525) (lf 7969822192339821985828) (lf 4362346525) (lf 4362346525)) (lf 8191327264458147414166) (lf 8657969249) (lf 74774039224328)) (node (lf 59926403964965) (lf 9445746397716005191840) (lf 3195219) (lf 972867685841567780)))) (node (node (node (node (lf 80273610948740) (lf 990896932522786854) (lf 80273610948740) (lf 80273610948740)) (lf 1433647) (lf 827429) (lf 3178861)) (node (node (lf 663561) (lf 111057922941002) (lf 663561) (lf 663561)) (lf 106115557073053) (lf 16577880243) (lf 102266258800686)) (node (node (lf 14698111115) (lf 972852293551194120) (lf 14698111115) (lf 14698111115)) (lf 131405666967755) (lf 68727329366077) (lf 8265123242996786741326)) (node (node (lf 1368103) (lf 945846088949710884) (lf 1368103) (lf 1368103)) (lf 138003407855819) (lf 3293453) (lf 945860934504169484))) (node (node (node (lf 4765048839) (lf 1098971775352168490) (lf 4765048839) (lf 4765048839)) (lf 925761) (lf 2040039) (lf 3539321)) (node (node (lf 1243008891726479364) (lf 115461539594322) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1581121) (lf 136355885498596) (lf 1490998)) (node (node (lf 121506572181645) (lf 765688909715030028) (lf 121506572181645) (lf 121506572181645)) (lf 15101206735) (lf 1139548161054572732) (lf 9150593986731289870426)) (node (node (lf 1368201) (lf 7674692309255023198258) (lf 1368201) (lf 1368201)) (lf 139103322218715) (lf 3162411) (lf 860288693830090772))) (node (node (node (lf 5033517067) (lf 909830485197799484) (lf 5033517067) (lf 5033517067)) (lf 12953526455) (lf 68727060930661) (lf 123155772080156)) (node (node (lf 10134659209) (lf 6936606350433440595976) (lf 10134659209) (lf 10134659209)) (lf 126457663250566) (lf 16577650871) (lf 1835104)) (node (node (lf 1269911) (lf 7674584206371291693076) (lf 1269911) (lf 1269911)) (lf 133055538421906) (lf 2023663) (lf 1004411577682149384)) (node (node (lf 129205167055019) (lf 972880880853516348) (lf 129205167055019) (lf 129205167055019)) (lf 1827031) (lf 3293509) (lf 860288694903832612))) (node (node (node (lf 10537246859) (lf 972886377539240006) (lf 10537246859) (lf 10537246859)) (lf 9224227824150620029082) (lf 8855513644349823500462) (lf 100067101294636)) (node (node (lf 972865490509791368) (lf 6936804508817045258248) (lf 972865490509791368) (lf 972865490509791368)) (lf 13893197963) (lf 16711884985) (lf 8265069192104676802624)) (node (node (lf 6510092321) (lf 7674692301558441803812) (lf 6510092321) (lf 6510092321)) (lf 1777753) (lf 17249050849) (lf 860268902083624972)) (node (lf 3020201997) (lf 876645) (lf 3424599) (lf 105014367191076)))) (node (node (node (node (lf 2483134469) (lf 1098983323579875366) (lf 2483134469) (lf 2483134469)) (lf 131403384971407) (lf 7449927719) (lf 3342701)) (node (node (lf 5570453523) (lf 1004418179583852624) (lf 5570453523) (lf 5570453523)) (lf 864795044787617948) (lf 9224480056519836713138) (lf 131953073193006)) (node (node (lf 33537050976269) (lf 666609717912698892) (lf 33537050976269) (lf 33537050976269)) (lf 131405532717255) (lf 114852675792889672121417788) (lf 136353804124246)) (node (node (lf 1324114368627269638) (lf 1098968476817391652) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 9224371956933029675210) (lf 3293461) (lf 990868890211549196))) (node (node (node (lf 13355786375) (lf 1004418177570586674) (lf 13355786375) (lf 13355786375)) (lf 133603213598867) (lf 2040049) (lf 3416479)) (node (node (lf 10537312403) (lf 990910671653404760) (lf 10537312403) (lf 10537312403)) (lf 1153027620231151800) (lf 8121147507) (lf 1523770)) (node (node (lf 8117288054694580748428) (lf 828739304498331660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 131956429430990) (lf 974943) (lf 630578720997998600)) (node (node (lf 1515657) (lf 7969840217733447778360) (lf 1515657) (lf 1515657)) (lf 16980386013) (lf 3195187) (lf 936830092729516052))) (node (node (node (lf 13624254603) (lf 972880879981101116) (lf 13624254603) (lf 13624254603)) (lf 16711688377) (lf 13429788193594314358828) (lf 8265006121918684200988)) (node (node (lf 14563860617) (lf 7674512142180183867400) (lf 14563860617) (lf 14563860617)) (lf 581641) (lf 13872528070710259515480) (lf 123159664394326)) (node (node (lf 1237135) (lf 846758101054357524) (lf 1237135) (lf 1237135)) (lf 119311441748167) (lf 9445859000902036996286) (lf 945830694914506760)) (node (node (lf 1053937981860438154) (lf 1098992666073202768) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 106390194929471084095471648) (lf 3227975) (lf 1004411579561197604))) (node (node (node (lf 11610988677) (lf 108864469827654) (lf 11610988677) (lf 11610988677)) (lf 35738222026781) (lf 16175194321) (lf 123156845821996)) (node (node (lf 972878685320413320) (lf 828737105475076104) (lf 972878685320413320) (lf 972878685320413320)) (lf 14832771275) (lf 16980599027) (lf 138551351017536)) (node (node (lf 1581217) (lf 846766897147379748) (lf 1581217) (lf 1581217)) (lf 136904298930391) (lf 17249018049) (lf 1004392886252634124)) (node (lf 7315234829) (lf 1925349) (lf 3277149) (lf 1098968476817285156))))))
set_option maxRecDepth 524288 in
private def p17116 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc40ca45798b9618341f045678a1a09e21efc3af0ace0f7a161c579058518ee16181c90a8a152413c81591509182e27d82688bbb0f5c2ee45c98b0227821c6c5c9071917862f0860a8c4b030405f80168bef18ec312435d8bee0d72561c381149d2b065558224957f0884113846f03c12af60af80f495770cf451f4ab98b0613f255bc50f074913f60bf84fc849f032c12746cf845e1b3a55ac585030613f2559c509022208fc13d4a858392089253dc2fd061113f612e82c4820f041c27e826894a306041f84a43877e0fc24f0c17d13c128e61018a2514761172519ca51024928b62358224945311d41124a198b1a1752507c15f01f927861e083f0807700e401d81688c2311ac11145c78b8e18424efc0b1093a091a324c00b0026030a323c51d081a147a322c02d145918fe1598a848c7b0ad453d4639881a28ca319c415144118b62068a388c4f14045214275856a09d2312c44913bd183e2c184828c07054c50745f9804628622e7c02914510f7e1e583de85570aac4f042bb85560aea2e6c5cf0b99171e2e785c68b4f183c2d345c98c1e17e2004c5c9001116ce2e485b28b3317242cc45978c06165a311c6250c45178631285e08bef18cc2fb46218c7e18f22c8c6470b21170e32385c28c27188431345ff8c4217fa2fec62d0bf9179631685e487f718e41fd45878c72161a2f6c6390bd9150e32485428b2319142a143fb8c260fea004c5910011161e2c38008831f10340c74267855a099a134c2ad04d10e361e6838c86bb0f3c1ae431387a20c4a1eec3cb07b90f6e1e583da955305dc5544a8f8aa22a3a539c3d714e52a1e1588a86866b05d419a4a59893a2962512c411144928de01f8a36941b0ad45064223856a088a114c2b504510cae1ec832a873f0f541cf432587b20c92191c3d906450ca61ec832884a30acc128427b856209ea139c2b104e50dd61eb837486e70f5c1b9437187ae0dc2126c2b30499093e159824e86db0f5c1b6436f87ae0dba15fc2af057d0b0615782c0857b0abc15e43ef87a60fba4fbc46913ed0e961ea83a487430f541d043a387aa0e8a1f6c3d307d90fc61e983f094bb05ec52e4a238566288a558c4190965167e301859f01752abe086813c858705fc1614aad94ca18a2555c08b010e005a554c3cb0ae20f72553c10102450f861e583e0954b0f5c1e9838688cf119c232840895470acc065824c9543137c54fc6090c6318cc3184a9d8a8e153c2974a9b821601d409e4a9988a6102213bc2b104ed18560a6815701e916ee223805307f6071430a85c90b752a5e0aa816301e92a565458a9382f2055c0a04a91814e0d5a547c5490a692a361ea83d706a109d60e48274951705e407a4a89814e0d52543c50504ed290e2ba8a42950b032c1284a8388520b5a13cc2b104f12a06158850504f129fe086814294fb114c03481e0844f0ad41134937883a0652499c937126607b44a2493783fa07a449b49f383f627ca53dc22314f311cc2378408838f014c0e345b783e616da53bca050b2529d604a809711a915962b2851c94e703341b84a71804229aa537c14d02ae03da536c20d14c529ae20782c68b6f103c22380530042071c2db82c68baf180c2eb4a69829a055c07e4a67883a12ca50bca1701752996301859e94c700bc0ca4a618a5a12d22d0c5c90b41297e2bc853494bb0a6c2bc82c2866b0f2c2b7833507bd17ce20685f294b716f42cd44f5949a15cc2af44e989d213d42af49df80ae07122dec6390b7903fe207841313bd03ee07d814f01fd2966058835894af0d2c3854a5587ae034c529c017021205a2528c6070b4b18fc2d24a4f819a03f2526c50109fe1022162c2af0589292e28183bd0a6929262e5860d8c1e1832523c02d0142005a522c2b10a1a290e232855e948312740588244828f123420484c9096d05160a2814d028d28d61fd8a3508b928fe2358482831f08040c74a3d8aea14ba51dc6190b5928e628a845c946f0ff416b4a358c2e18e43094a338a2a12a2512c01f144928c62228458945f05fc07c4a2d8106049c09681689457174c30cc62d0c3128a60998082944f08644d54a218a2e12a22dbca210b6d163e2d8858f0bae0b1a512c203031d288e26b80d5049d287e02d8a1e8bc7178c510c6390ba1287e02c8a1d81c6035c0b44a1b882600941634a19882a063a50bc5af0b3b18842ce4a1589c613ac2af4a13867228462348482941f05440a782270aae0942506c46b044d234e46981f903ee236a469c8d303fe23b2505c05d01050fce1e983f288bf110422dc4e709e6157a1fbc45f07ee116a504c0d902d1281e222845c8143028c0508168940707b45014225856a089229cc3d908ea0caa29bc5370a8a14e2193c3d9064d18ee31d85b68bb718e42f145898b12176a502c6390b6d280e0008a01888e07122f9c51708b9177606681688b1b16342f9458b8b1617724ffc45d13fb178c31dc6390c2d16d631d85b484430ad411049fb814e030a069c0cf01a6005a4fcc0c9018e005a161c2af058527de1ea833905e60c9a25dc0a5048912d625d8401096927d60fc81f703ce24da494c99903fe24a2496c99f03fe24b24f9c1ff03d626ca4f8c0a513df124c12249ed829e055c0a149eb82f2032c07e49e98a9a1514086827693cf15342a589e5808201140b449e3805a030a4f0c1770575) (q (ReplayFast.packedGroup 6 0x1a543a486988eef0ef42aa854d056a1ddc3da8a6d0a62210c3dc46c390161b0c0dd87b68d870ac415982410486100420382b5002a078c04c87a310ce1e5c12483bd0aaa153415a881714da14c4361885b1056210e10c85170d41205e0dd87868d8715542a685310c5206ec4214629804a0ac41578517102e1b0c368862904fe281a3d1c7a30376221442848b384121ec2442c3bd05620acc15a82af0486101c20087db14da20c4430821910ff0ae434c479788260ac4159840f0f02233a2c7c4171016163c3bb82490f2e207e013881e8b1f163c43f4639888e1162319c2c7145611622c7c63310ce009c2c7818b03ca079c3d888348c670ac41598633090a090a319c02704920ac4157818d103e16bc30984a90a2222dc319863910b622cc09d82a290ff0ac41598243080e1f6c3da802703ce21ae2c7818a903f207c0c6486785620acc3c0481f813a285a40bc4871441202e15882b315d11f6e15882b5158d18b6223862c8f1706243b8ca3b08b11cf600e80210e791aae11682330d551d46457809d01750ef61de81b702c2054c0da80f5077a06dc0d887510fb6105458b876d8b1e06323adc16102a603f23a9c519102d1d461de82b3056a10ac0d58013001606dc0d8881f162e1f6c20b875b0eda1d4c3b88751018604d40c6873d03ee2c523b6c3bd0856207c16f82e510d621d444284ef0832110425b833d10151d6e1de81b7103e1d6c3b882df11091d6e3ed8417077a06c40db8b170856207c20c876d0402062c2d686190f161d4c16e82db0ec61d6c277844108f20cf422c880b088610223c5c3bd036206dc58b87db082e1db4100818b0b5a186420c842b103e0b7c172886b10ea13bc220878b08f20c0422c844510cd1db61de81b7103e1db416f887e90d70b7c171886a8fb70ef40d881b7103e1f6c16f8742962f009c00e8742962b16b430c841905ba1d8c2778441096a11e428883f70ed92c4e27784408f170b7c049878a8cd719ac117867890370ac415982b503ba206c0ed46a7846e08c43534b0f871e0d42563c05d03c52ab615882b514cb114c03481e2940f299405e481f85660ad4218c431009206aa40dc403002206aa40bc411031628ec503480b82c2156424884ef06ea0e1a403c03f05b120162d8859700e51f3e24884b084930ac415980b1093a09223d8c2b1056a2c3a3a4c2550cb302ec55684a6877b19641de87cf037a00743a446598cb21ec234fc6cd045e1a7a3d8c3bd0f9e06f43d8880182c2054c07a47818926090a32cc81b0f02202c40f82b10aaa15341578801100e14c428b86d10cb2200e13f86c29003202c40f878105660ac45748803055e0a8c14f81e5100a2004288840d088e117430d8613091212a23c0c80b05660ac45748803077a1f3c01885550a9a0ad41578781032a0ffc0ee881b10022c4c09c852f05411e0640d82b305622ba4401880b100a20041de87cf0326079408e881f088e2c4c53681390f02205c029862d158e01ca589c81f0aaa0ac42a688070a62145c13286c2900b207c1de87cf0aaa15341578207103614c440385170da20ae40dd88049027014c039480b877a1f3c0b0815310160984409480b877a1f3c018841d032a12d440581bd0e91202e1de87cf1016024c3c0480b8aaa15341068535060a025c40541c784ca111c0e34813837a13bc07e47b1877a06ec3e743bd877a06fc3a4801b082e06342d88a650f620b9440947b181da1ec2328c6530ca20a0432c4b0f80ba076a2e0c0230b810ef620b8027031a16c453283bd0f631ec458780ba9623106425b43bd830a0ef407581c0901310a416c43bd900a15342ac8813077a207c27c84dd0db50ef60b0815301fa01340278809083212dc20283bc901305840a980fd009a013c20c8437077b204c0b0855502b6156417082dd1016202416c82d706e20c5424880a7152212e406183bd0745170650b818c8b3f08e42cf85c0961f0ac4159809901360904401459189222a42156c2ad09f61642575c15102b22baa586c40505ae0d361a68374892f126c24b451f89f6147a0e5c0171556072a0d3c225044e07340d384089617060406683ef0a8e0dca584c15707492c1e031805906110af60bf82bc948706042bb8a4284cf040427d8266960b05f41f749e78a92279c1134b0382ea0cc41f04a4795fe005a519c05d148d0eb61d6872a87bb05c408183ab14660f72494c92903f207dc4a84b0181aa0dd257fc0af015605a257ec2b1021a05a257dc10d04f12be62a2848295030a545404af7878a14d2543c10d150d2bd624984b695e70bf41864af18052020a570c47515c12bbe22881e095db02041488a7e95d7020409e4ae9814a0902573c0cd06e52b96555822695c3023c11345eb85e62b821aec35d0bd52b8e089816895c315142a483a302b20c9a56ec257058a151c2a48adc95bf00b404141cb8396089256dc1a3044608842ab8ada95bb068c1138adb82be09422dcca650b712b66218804905b118ee146863a9453023c51445998b32176256bc581090524de1588936807700ac01d801695ab032c07c4ad387fe101c25b4ad18836298a567c94303fe2742566c575147d2a162a88a848c1704043054acb8212042c00b460b8506182a540c10d15012b262a3854f0a692b1e2cc861e958b133c2af49378a1209dc24bc4970abd183601889368b97) (ReplayFast.packedGroup 6 0x11c6212844088db11c423645798af21a024eec57908d61a024dac9f914a5260e0d2804a8d570f1c1864579930615e2301c49d0811095e12b8add0346180a339c491096d0aee1178672818b031415d468d845a1a62343c10f027d13160488168862710ec4ee42cb80c2077a062c1f90625021604280c505950c4e4da81e713250b2e16584c5062507ae4fa81ea8ceb19d4117868c8cdf1a1c117866e8d13258c55f435d876a0fb2189c35d06250aae1d78289055519c6355866d0ce21a224edc8e902d124464ed8910969b02b40b44b4b88460b325a4c0d504a12d1e013818c93bb260c366c9dd0d9a08d44ee49db85be276a0cfc423033d27762bc8680921b277448b82dd1219277616f82e513b92d1616b808b044124861d283c68d5708d435541eb924207aa554c1d5054126560ff8986924f264c0ff8926930315ac52c492b877214ba0f5c96703d624aa4b1c087155124860ff81ed12410aee4c981ed12c506660cc82ba89c326044734199833213824c1c54909f923a60ac8b4504410d9e023836705b11b3611986cc91c323bc04b89948bc31784470457191d20b9416e88e482ef05dc2b848e991d20b7c4c1498185be26024b6c0491505178616f896c87c317841f04b4584de019455f4b4384de07825a0c17714b12aa602e8220949305dc1be85708af308dc33c42ab9552292415545718ae215e4155493f91fe024c49f4b3f802a020a336c231046e19b252cc37d14b20f8259ec1a310c52cee26184e096730f8c19f4b37807e2a0a4bec30512f919c6117867086370c6c5904923924607f40fd892a9247248c0ff897e8f1710443c547db89161f6a0d3ca79034d2be62a88af88b7707cc2dd4b1d804606320f8c021058d071e0f881c6875b0eac1d649e78116279a500c1f314012c2e2c182c481a3034458e48638196218a1a6c4cf06990f7e1c08b0a84cf0a0c133417182e20f7a561c18115850aae2b882aa87e30cdc1f84b3585420a9c086827a9403014c5004b33957e076a598c0310272030a597c0a101852cb621284270abd2cae20d81c09653017402c8224964f155c2a8849f08cd242e17182db12152c960ab814f027d2c3600980cf16191c66198832f06661c62591c44b05f92c8621682d6963f010c0b44b1d8352094237bc32f0ded1ba619786e888db11b420443f1876a0bcc0a6c5eb07e205340a883a30b0b15441934183830616141f74b1b80ba078258cc5490aa214ba571c3d515c5219e2bf8866858305ec1604b1782e2048a330c489047102e63308662800b001405c4533852a14ca58ac0a501852c1609a8ade945701740ef462d8c5a28ac5384b01802a030a2ccc2c70b3201ca563c01f03152a7e2498a5b814a091a52cca9f09c1292e2f18a6a800311142f8858d0bca1754177800114d528ee10688ce946b04ec2984a21888a0e2c174462d83e618b21acc40706b11e5e3cb85d8942f084c3064a0787aa0f644ffc06908a60bf2467c41d14c522de1eb83d514b122161eb83d5014e0d4a1e1c57707862c12330c6670752198243fc4450c67103c31945c9867a1722433c17f04be0b12431c25904a108ee04d84890176296c11d419f806e067a42dc2030bf1214e2cb85b10315038607880e102d10bb602a844505d9210e26b8b00906b015422289ff05d91f6e04f823b0fb6062a415ca19058d16ae2da85aa8ef70ac415781390ef5205e248838f15211ff60138417058d1fa607b81bf01f11f6e2de85a8817b02f43b6c417004e1db23dcc419092213bc25b4629849618a2115c6c70d3608ac33d45c58c6217123dbc20b0f610d1604f83448313105c0c447b583de1eb620b802710d51ea62d9818a8ef714b4151434589160d12375c44708b918de27784b48b9b0ef415882b50dd506662e68636817b163c3ea877b0f5206643d687d9077a0ac415a80bd0fa21bae13287b4817b1f6404d80bc83330ac43d487d90b1e1f543bd86eb0fae06643e88265077a0ad43dac2190d2d066601687d90f621f6c0f287f708860ffc203840f0f6a06643fe84f1096d1ed62a6848909161ff43f480a7152212e452580c283330ef42aa854d05660ad425085170a621a8451a81990d7502f63d881e50fb61fdc221840f01791ea62c7877b05620abc3d4829f026a1ed43d647a98dd61f5c3a187ad004a1dec3d487b68e8703b43f680e905ca1d0a3dac7b50c3a0ac415787b70f620a843e885110fee103c22381ed08b91ede30e82b1055e079410587f70fa2103c22380810546144422e47b5804a1ea62eb8a6b0fed1e8e20980250f46176416347a381361e5e2d080ba8f0b029c4f1477785620acc15786b30d6a09fc327459f813600942cf46eb8faa0ef412582b30d6d18a610c86948b1f163c3148776817b009415882af058e17642e985a10c3202f422e828905061baa3bbc2b10566090412180150562101c15a81e30fa21b0e1de8219056a1a6a314c3bd05620acc15a88670482090c00a84070802078c31487a9106a29b443182190d8606ec42946c3856a0abc43f462985620acc12082430802101c15a801503c6121404c87a310ce202c3cb83bd0d861ddc3148a6d0f6a1e12314c80b10ce1e8c15982b10486100420382b5048200540f186c30eee121404c8797049215542a685310f6e20ac31488248f6f0ef43dac219004a0acc15a82af0e93))) (q (q (ReplayFast.packedGroup 6 0xf341e783cb065a22ec5b4872f07ca2dac199873096d70f341e783d114221c425b4c3d1079e0f2c1da82f30e252d9e1e683cb0e412d9623483330e6922ee45d8b63879a0f2c523c3810e4128661e883cd0e1522ee1e883cb076a0bcc36948b1884e133c20447cd8aea120a224c5e705e317fc1d9405787a20f3402b844905e11f1e07587ca8bf317e43a247c38b66289239cc3d1079a22ea0c7c18f0f9917e63d780eb0fdd173e1e683cb0f85102e1e683cf090e0d0202fc05f002d063e20d840b05c60b8416d8b630e721d9443b87ef166e009c3f588b1058e00fc2e885d90bb616cc5a7818f1122217c19085cf0f8e00ac05382f7002d173e39d83c910b617e43ce81e50052017c2e78a468e73106c20083fd0e721d143aa80270fd61d7c1af82d900260d523f5c3cd079e286239cc41b0e721fac3ee4a19890e286453547eb804e1fac3c68ae384061eb23f5c3cd079629ac2e885d50bb617fc5a78869060621ec3e1c51507611ce620d83fd166e201c1af8b650fd6009c1fe880706be00fc1b38a6b0ba217642ed85b3169e223419087390f32216c07587c28e731ce41e683cb0052017c00b838101de2b8c3904b6588160f341e78487068216342ea82c71436009c07587ae96c7106c20583fd079a0f3c44087f90ede230c403802706be22e424382c7143328641a04b6180b2017c1934b4f87a20f3422282e89177015417547cd969e1f3401282e305c20b6c3b988c7110e10a4403835f11762d742c685d5058e105c5afc1bd0ffd2d761e683cf013a0d0a5acc0a7002d2d3e5a78b5896b7122c1a34b59812e1dca5a7c2e101d6231a11cc48b04710b0e1e282c2969b06f420d85cb037603ea219c439086610224f2c9e503552bce269837295df09c45774aa9892e090a24ac499092a157a4f6c4cf0abe12641ba49c3950610a456e80491419260e247848d0abd213e20e84b88a1f15ec51f435184ee02cc287850906a12136427884d02d1132626484c70811240612d863e88eb04fc217c06d01790dae1b5804705b10d3e1a783a4878710142008440878310bc2af410f956a043c2e4869e836724044e1417d88060ffc220410f821e02fc0608aab021e06cc06d838102fa0f4c0858983043f2b641138475169d06ce0be83c113c2087c08780c1017e06cc5a683d303060fbc1e1854915562bcc07e89ed01fa032434d81cb15512bce11380d9034a042a4f0c57d070a0fba10fcb4d043e084410f85c9032611040d884050c79042e06080bf056a2aac085421f843e0e144f04a6f8836172a085c169021618924f0c10f018202fc1168ac0843f043c06080bf078205f41f785491581043e4f0817d07822d3409f81b314de2c9407a8385021e08b40ac8221035a0842087c9e108ea05f41e08b4d027e042c0878b25028a2bcc10f49e182fa0f045a6813f036605641138b25036a03d20d9c2b502fa0f4c0d980d713c2042c043816893c305f41e081b301d60fbc2a480c1017e0c2e00b8aab007a089a0d9cb4d078205f409f8159021e042c0d989e107de0cdc1c2830b16b22bcc1124b5996460c32185c10d02b22d64116822483672d340be83c1027e0564085810f021a2c942a48227044a0c2c0d980f8861715241c083e916b22b640e6832905fa0c2a5acca7d0619260e026898295e707345794b57819603d25aac41908822d4e2028b1096a310142204b4d8b92020455a86cc9697101456e4b4985b2010c19342c3853a14da14cc29905852d0621a843b14992c860c08385162f15f41f9481f882e207a589c6d9161b08dc363465f961605445064425884a2c4a13fc27f0cbd1c1e2b58706950f133c586434d89ae2d22067c0cf069929d614a8a8694bf00fc59049d9858e26c61d889278bfa174a1a2c001068924963098487095123d61c380cd06e91a6e4fc80fc893b0b7c49240b1893a02c2335c411031919a649381f9129a07dc493416f82de276232dc66b01e9182e57f83528207040c1d58b16850323d417189b084ff09fc14082890cb509fe378827f0cd1171e053849e82e305c42e3860a89fb1a6c2a484fd0d8d1a6e117869a93bf055c0af806b13f124ee53a893b012623ea0d0c9df108500de01b81a08e0f15b438346a5870203e2351c6a3046e1a921f0c3e1002d1b8634e82310dc1290e0528625018502c6058835692030b7c48046e7948612d234ac22f04aa1a52351c6a30dcd1ac626186b094b30cc437b49d9898609540cc4703806e2d2a351c2310d451b3e14c8a5e8d4f05d435346b18ada2d02353c56b06622962352c22f0d491a7e353869e8d5f06041f946a98d6208dc35446ad8d5e0df4356822f0df51abe36786ae8d631c0c11786b08d5308c4354490f888a1e2a383c5630e0d0f862ae855b01522d32173c3e105cd197e32f86ed05061c1a0ccc56d0331242e485890f05be27625a7c42d05a51be610882150522078a1bdc6f906f61bf2533c49314cd276e02d805902d1087e2ae855b043a087c4ed4add80860b5a226c44d03bd0c4e0328168845b0c4c235854909fa15e411682330d3108b61168578957f00440458abe923f07e40fb891e94a700bc50549f383da2582499c9f3126527d62a885490a61277619e83f28cd727d407d45798af227743354579957215e2345c3c516310aee15d868a86270c4c23849f5819a0e1a340c44d1455) (ReplayFast.packedGroup 6 0xac415782a30a221bac02a861680e707cc1de88130b2601565028219140100d620782b1056a2994447803510ba02dc039811d020a1e6c10280550b3102de01080270f3622cc3f64073806a217415a82b114ca223c00488c5081e0ef40b0816502a6056c05b819b0f3601cc3f681bb109a092c3bb407380aa08142228a25147216a42d885db0b2e0bbc0398389050616443ed88ae833700d442e82b505622994447844511661ec43f681e50ea622f43c5847b060a228205bc03510ba0ad41588a65111e1f1404d80b7020b01b445980bc816f1e6c1028055023e02da01ac2b50562299400488c50f6e00d4082852d061900d600488c5056a0ac4532888f0f6e1e6c01a87c502a6056c157811d027e14b40cd81e50541066e04d8055004202de03985950b3a02da082c2b1055e0a8a01ac88f001223142aa815b0ef60e8c45e8591115e0e2c1a24009881e0ac415a819b105a2994447844503ba1e6c0108a7100aa17442ec85d50bb6168430982ef05da0c4400487c5088a0ef401a884104921d4201ac5bd0912026c1fd8587033a1982004c3bd0e760aa4405884109120fec2118421083e21d459b8763006a002404f8105094e12a42b185130a2a0e342a141dd8f6222cc0f287ad0fd9066e23981dd033622ba239c7c5097229c42518473108112e63e2858f0f462102251c09b04cb00943cb41dd8f6a1fb413281dd0f3509960538249108218b42db88bd04ca2cc442e41dd8f6a1fb420d840f077a128c30b861d140a175c10c8a03058d066e3da87ed08e62104244840f077a027c0ee819b058e29c43cd82191406281430b84a28337111c20783bd0ba2174c50283fb0c32128c3cd80531402066c01085868947111c0f685f314da2172239c447081e0ef440582490b1e1f14457802100a629c404e84870ba2161c50283fb033628020eec3ff08361fb43d682b1056a07940f781dd1059118e1eb8ac488af160419e8482887b121c04e8658884b00ac5ac44058946115c28d42bf8b060afa200c3fd080a12e2189c1db00c20c4a058c0b1108508e604f823887e710dc21e840887e30c5459b43ed88221dc451243c980562cbc0958a1c810b118c042435389de0e1a18fc31f0fea06f41a9876a864b0f5c1ec818e863f105c01383c9063e0f4c1ec832506020cfc44a8479119611141f3c4590f52187a1e4c7a1003e0c7c20b886a86bb13bc47a435387ae0f6416f818f10f90c961ec88a705b60b8c43e8b370ed50c7e0fc88ca85f70974517414f856a11cc2af414d865a053c0a68b210dcd063e21482d2822f045c1f6405f8052017a0a7c3e5029a1064196818f029e0bec0a685eb0a4e12e20a7cb67031e15dc18f84db05f6053c0a6431f831e0bec0a6832d063e2c842bb814f829e12c218fc18f0a9a15242a2814d079a0f241e58a150e6d0bee0c782fb0aee15f41ae42fb85f60534248818f0a8e0f341e783cb0e5e29cc0c7814d09da0f0c276857509690bee0a68491031e15242a2832d05e60b3e1918353064d063e0a6832d031e0fc41678401091e124424682fb064a2d9c1f3835306e20c9c234842485f7063c1e683cb05e61c82167c3f1065a1c34167814f08da0bcc5b142cf829e0cb41f8870d079211b4167831f0a16102417d832702ca0fcc2af470d831e2d9a1f8c731031f063c1e683cf07e21c6a0c7c38107e21c340a683cd07921c8c23483bf031e106421f84b08e1b0cb45284585883212e2238c429100d0fce2a7836906a50d7625a814c831f260c248848d02c20dc20a7c419029b0cb40a6814f031e0d740c783f30b020f44199870e859f1014167831e87e7063c1f8814e87db044c00b418f831e0f9218fc46d06460ca417d815f15e610220c7c14d031e0b8416d8876831f053c17982e1065a0fb4168831f06d2053c1a5814d031e0b8c3b283f3064e022400b802906110fce2a4846908e206fc27c43ed829e053417983f30852201c1f643f3879e0f2c196870c87db0b841718764863f0f3c1e5831f0dbd0f9e0ab815f0b0a0e9218fc14f029a0cb41f383ed0aae154418f8b0906e10fb6196814f07e6057c1f643f3865a05341f3814f06e2153c1a983ed85e60c9a1a9c15906420e920a7c14d079a0f3c1e5832d06a6053c39783f307da0dc42a3833309061cd21f9c14f156d0fb61e683cb079e033439743e786de0db40af85570651053e1e783cd0e360f9c0a6832d06a60dc40a783f30b022c5c1b6818f16d628621f3c32d029a0f441e685470aae0fcc0a883e7064e1c2a1f3c4d3099e063c3998a1886a72d9c0a683cd065a0d4c5b283ec86a72d9c0a6832d0d5e2d9c5b4818f07920cb42a4854d0afa0f9c2c08a1915fe0ca41a98b6b859e11025b4c14d079a0cb40a883f316cb16043914ab7879a0f2c1e88b650e2d1cce17a8408864b0c8c192855702be0dd2386c32308d20ccc399411982322ada1f2c3cb07a21b4a0a6c14d079a0f2c390814d07a20f2c386832d031e0f945b48b6308d205341e583330e4d2da60a68731879e0f2c38e414d870205341da83cd079e1c6a0a6c3810e620f94196814d07021c261e883cf0e112d8e191832706be0b3c0ac88bb8a160e92391c3330e45142e283850b08110f961e883cf11760f94179870891770f941e583d105e60e0436943e587ca2d8c398c3cd079e0f2c196872f06661cc42c08a5087cb)) (q (ReplayFast.packedGroup 6 0x2cf42fb86ba89ab12f44c041cd9492094c12a86bb167a2b6c26884d5039a10ec2044577846e10fc37243ef95320c221dbc577076e0fba3a7c36907220e4c0b4804706351d1e2bb83bf07dd1a960c080cd0d491c7e022804102cd1b1627b8645824e059a313c06502cd05ee0bd810d051e04f2246c26101f503ce25880f3091a123c23f848102d103ce5a884b0808f03cc02343c181e60f02305c0f30d8910b6079842c89cb03cc27245af81e62aa22cfc0f30ec50e36079838c884303cc210439781e60e5a251c0f30945144e079851284bb03cc12e445b81e6116a070c0f301c10c4e0798312829f03cc0a743c981e60f222cac0f30c15157e07989ec821703cc085455b81e6276a24ac0f30929154e07989828a9703cc4f244f781e62cba27ac0f3143913a60798b2c892f03cc24b44db81e62bf2253c0f31465117e0798afe807703cc01d443d81e624da1ecc0f30c890f5e079862687a703cc274437981e613d21a9c0f314290c960798a44863f03cc50f42c581e6117a14dc0f31411028607980a082d303cc2af416781e605a20aac0f3008e0b5a079c76d01e605541ec8b3705b60c943ef40f381e605540b381bd0a960a6c3d381f90efd0a6e0aa8167037a07dc0ff87fa82cf0a6c079c1670f820b140aa80f30ef622b4209802510962a9426d843d113e22dc41e87810b3e06dc125880e82cf059c162429b85360c7c1a9837905fe22621bcc1550f5a0de40de855286f3152c16283d906a60de453885d30c32103c14d831f08b211e459c437985360c7c17f879286a7152c0aa87ad06a606f43bf43538f5a00840aa83d307b20cfc23c887f0f290b1616283250eda1fc2192c1bd02a90b1616e815507b22cdc437854b0f1e220c538815507b22cdc2ec85b3144a06f43ef416781d605520b1c3790e3d05561e983d702aa0d4c3ab4155858a094c0b1815501fa0c943ba816707a60f5c27b88850ec20e1c24384db0b290c963ab855b058a059c00d825307a60f5c1c384db152e0c944428797082a06342d78613094e121c16f88728ab71dec3ab44f7858a094c54b416782ce1d1c19282df0fbd0b163ab84f70589152e14d8305063d0b163a7832505be21120b3c1bb0ab6059c0b1854b02aa06c4162822701fa2a9421f869e8eaf0c943b3875710f113de1e983d709ee0e1a3abc32505ca1d5a3cbc77505be22223cac1bd0ff51dde0de80f48ecf0b7416f876686b30d6417e4553888a111c3f28a070fa509961328a1a87ab075c14f429b85360f4c1ea86d70daa0eac32a43a9883629b214dc3a90eee154c11986c705361b721d4c3d30dae0f541d486d48f1710fc19f4595882616523c0c485090e1224546883e8ef713bc552477787aa1b543bb86dd0aa60a7433d477787a60ea436b477189e212d22a9c5530ee21ddc1d486dc8eef0f5436a477187a61b5a2a9c3a70aa6152c29a476b83fe11f2364c503125511d619d85811421056e0ad815308e903de4fc80f6808f011c58f46c5807604fa35ac06908a6077a046c08d002d1a660258016810b1a6436286b5010a1b2202ac05512da0d32216c4090c4e11021e0c42d07811d4e3a9892c8ec70ad459489b515e11d7628a83f68ea707dc0fc89528c5718ac184415d82b6057215bc2b7097101ce04680728b07104c0f8434f8b0628fa089c113069d16e602e85b88ea305343df473b829a1d72399c14d11491cc60a6880c8e47053441d470d829a1f9a375c14d0f291b9e0a688a88d0f05344454661829a227232cc14d115518e60a6886c8c5b0534451462b861e0eec17e461f829a216230dc9f312fd17de2b58b3a8bd70d7c56c45cd84ee09cc2288a2a89cb1394276855e85c3242c17282e105ba2422219c5090a1a10ca2dfc2830da116f636e82890ca916e61058aee8b6f0c1409e45ab8b5608e22dac4cd04a10b0614782c08b6316e405d459d82f204f22ccc283154d165e0bc813d02ae03e20aec15d0abd1656253862b0b6608e620b8b46806f092c11c85bf0b6a00da2c9c9250c3513161e783cd068d12e626284b88b0f16cc0c443e783f210441f3454583f2243a211c54f0a8a13e201bc423006d158e2a785308aab095436d45438aea2b3427ec4fd09050a5e14b810086df03341b745398b022aea296c18113c1147e141851e864711a4191451b811e14e212dc25b15a9144e0bc8afc898b0a2432844b990061942257c1790d0d0e5e2af8397094512b61be86d6895321fc3f044a3892a0d5a23dca65061911ce1488aae8843287409f441f80ce0bf21fdc46914bd0e364ed84c48713151424f4345871e0f1a177c5f70c710b4625684af08110aa65948af084bb05e408580f8849314b442741f382720c3a0cec4070339077651389a0838f11ac27e41a1819a132c1c18370833b073431e419b862a25b20c2c31505ad0596248838f06ad049626689008203097415e40b782020a0c092407388d20b4419440558342288a01ac1bf138d002646082b10566002446280350f02210201ac009118a00d4416805500e61fb451d85cd10b901ce02a806d030a02f202ac035105a103c3cd802103e601543f68073023a214c4094073806a20b43cd80550fda01cc42e8447081e0ac41578a390a220a8a039c1c7140a16a451240558f36008401a882d001223142078073023a015442e811f142e1f1202ac1f3077a) (ReplayFast.packedGroup 6 0x1bfc21d8435045e28b400681e5045a2ca45828133001a07941168b29160a18540fc830506020e8c15a81e5045a00342dc848102d212f40e18377070e22c40eb861b0942003413e8233020e1bec2b586fc820f182438286ed0e02137c2e281068c132c0c304863109be1bf237fc0fb036a28340a8815f0fd1196e0bc865a8d1b2ae434641f983ca07e2344c58103022772333c4550811199607681c0854b10ec21a854f16820c94152465d89ae0e1a30dc305147a0a922acc559038104ce099865a8783104c20b840f133d09ee13d8509078112ce2a984b283ef07dc46945eb965629b40e045598856152a2a4c8d905be251a27cc5570a9213e2286c5090a1a0fca15ec2bd11fd113e2148af2864b0ac40b48325089d14962ac816106e5127622a88b083f308b40068525090507de16f81f705be12740fc89488b3723fc16f89c081670d84059453586120c3c17c83c686ab12541aa452b81e203b409f432785ee0c9a292c575054d143e02382d889a7005404841f783ee26521a7c525069d0b2e40d81510596100c2a5430b80220c2a24bc1e5053d113e28484088617002c185444d88c6134c2044421950e0e1a155c6650e520aac39643d3956609ec1e0c50d08110d3e2958168868b04ec5054311868a0c22162c13b05510a2e1e082d684df0ad40ea826f13f2059a11ac44f02d107fe2318a9883fb0c1454e41fb923e246c0ff895a83b705e4210419f82d209ec24b84d8817708d436c403d84de0a7a006c03d03ca0d3c1e98933083606f40d881bb032a172c005800d001e077c201845103b602ec16f831105162a0c16c831d069a18540cf41db83ca0f4c1a78933007a106c0ca800d03b60ac40ef84510806113400581bd03fa07ec46d82e305ca0b7c4a6895112920b1416c8481094f0d940b443d3869e079401e83d3083606f40d8819501762b840058a8305be0a2a1e9c34f03ca00f40fe81fb083606f40d8819511b62b840058a8305be25221a7c03d03ca2b42188c03d037a02ec1718ace857f2d0429a42bd85c62722145c9cf03fe2502143c8f705be26ea142c8d505be24e210ec9bd05c623da0f6c8f305c626a20f4c0610121079e06d80e702cd067e59981df04ee101c12240bb920e07fc46b4045928602540498902807b07940f4819f0ef60a1402e803d008a079c0fe81ed0176238a0f6c1e503d2067c01e804503ce07f457082e505be0a2c4b989c308520b4c19f8add06fe07b20f3c1e9008a07943bd803d050a01740cf81e711da02ee05d82bd0d11079e0f281e9033e1dec142805d007a011457082e505be0a2c4c389c308522a0c19f8add06ce002c55f83eb09b6020a05dc15907a62bc2022c1e50ef600f4142805d033e07a415a821b043a01140f380bb12fe009425388e305ca0b7c14589730bd6066c4b6897912ea0c4453585d10bb628844be40bb83ca07a415a877b050a086c02281e7043a00f402e819f03fa009425388ed05ca0b7c14589870bd6066c56c8997131a02741ad80bb0b360c142f6899d07160d0a01ec77b050a01740cf81e903ca197430d803d15c22bc4087871908d6120c287834f0aea10ec21a81bf0aee0afc0b9896b050e2962185c013061500f63bd861b00520a1402e81e903ca086c10e803c8cbb067c4bb81fd1325186e0cf861b03fa238c17189768c3723b42d5c2e31325167e0ac815102810a2e0cf899903fa25ea142c19f0f1e186a0fac1f5050e0a1433341f58dfe0a2c32e41e7833e256c0fe8954808b01740228ade833f07e40fa81e7136607dc4a281e903ca167c4d38ae1033e241c16f82e305ca273c4e889d708520b5c4e1836715ba002c55f833f14160fac26d419f842e2cdc4e785ab033d167e02e82b50436087425389070856017416f82e5139e275c2f5836713aa0f6440f895e87a70c141e944a7805200f601e8af102f2167a022c05d07b204b402284a68eff05e42ee4681847e10221e9c02902a22aac05f8140857b00a457889f90a2507b6116822683d307b40fe8781057a248c0f281e912ce28ac0df88ed00ba076c1e9840305be0b8c172898713261a044cc41ed8f020af449181e512fe07b44b08a2b037e238c02e81db07a6100c16f82e305ca25cc4bb897b0d0312043bf832487a71e0415e81e512461a040f481fd12ce1fdc1e946818f02248c15e81e50fb225fc0f6896107a71a04515840307fe11441e984408f1f07a40fe89668f0307dc0fc81e703ea0af40f289b310c225143408a2b00ba100c1ff845103b60f4c22081bf120e100c17189d109020c9417282df13ae273c3bfc36506720b4a15ec2bd0d1b08cc346477b8eda248a3bacaf904f11d9e07780df02cd1d8e56581668b27142c17e45558cee155433c43a1822e0e8215fc71904a60afc19885928ec3142c1cf47578a8e155c24145b5818e02ca0c3c805030d09462da8251084e11020b9c1730da11bde198832f0d1d1ba620a8b1c8dcb071c56b45f780ce018c27a45938dee1554374457790c6151c268840908cb1194241439d892e09121cdc39d05fb113c17e415d873605721d1c50b074515b620685150b261d72219c2b1086605a208ac115002d135648282df139908be0a88abc839b0acc065816682e705cc11b822f04661b9435086830aee071c36d84570ada1b8c1be83311606182431881cd0572135422b86e306fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3402582a7149a00bc400847f090211e419c8a83050a166c1c383d5088615b2025c43508fe12041d18481012e00340bf847f0672012a04bca4d0a61012e292804b0b3606cc33a404b85a62a0c1b28011043a05a2022c339031d00be0e08435005e07b43158191038e012c02280bf09c607cc05f81790eae084c241854d0b02027406d8096813b29a41708a4f092d025e04b8a650611025e2a689e9021a290413f88f4808b012c0f681c70f9a07040c8802f086a106c0bf893b008a1d5c57c84830b020c3c53080c3014a14d2022c7cd083601141948af90c65012e0e381c103da0644315802f086a106c07d8615045e200404b822f141a03ec1bb88010c2a1f340bf893b009609f410382a30eae120c13d85610b022904533816f066203fc04e82c911e90276198817505ce00740498935123a24bc4a5894f04320274243874880971f3402282b90652194c57c82790eea09dc0b681cf14ce0e744fc80170ac21604025828905920cc41738093129a13644a7427f808e059c0aa8089002d07b6017800d0c56189c49d40978efe02562e48386808b011404a809711ad00be31880810c3605fc0f686310c5607041048611041a10d420d81c709061f342c0802f15d20ca413f8281134618a44db402f95f20834017863384f2030a30dc17f03da18c40e082090c2208340f284790c2a186c3ba81c709061f342c0827f0c660ca615c83288c672744140895d088e0094319427f812e0cc413f869d0502086447844fd8aea0afa0f6c1c10c62083410484fd0aea16040bf81ec8c632b440e0462b8eae18fa313cab90aa9186e03d807513f22a2a304c0610c4d003e00789e288bf10f422f400f801e2cfa16dc2db05c623922e2c07d00ee27e22dfc0db0ab62b7a2dbc3a30a4b1e1c049874c89fb184427e42ef968228f215ec5b70281087628585930d5507760f284791396070410489ab03ba0bbc18089c483db079423c8081057a08740f68289088e0cc429288fa8b7b16f4538856d0ba6111c30c89ad0eba26ba2dec8d5126200742b345b991fa024c49e456d804218ca2b3c4470c650a9653282a5153107fe55681fe88cf114c034859307a9113e22784091162119a0e8c1d10811149600e86328a1f0ce4541407f80fe00ca271c46b15c912e65a4818e80d7012c25c806b13be1a6225cc1d3002d12ae48b8913122a15b448c43d9805a01743d889f907b112960a88a0e83f710240fd8234892f10a4287447782d213a423b415d82ba059a247c4e90811117e2b38408889712ac1fc84a486f313ac27183790aa61612212c48f0a42161220fc2e505ba23e21d2c5bd0d8d0e561878309072a0bf21bdc4b90653117c32841078c56041a0fac1f506f5045e08b83a4822304441e94243802e02a60548496845b0c1c194841e82bb057421240ad93de124c05680a9045a090a11ac44b0469100e0e482a287ff14941ea43ef88060ffc1f7411b83a2046a155c021055502ee05d830e886715ec219410b82f2042a1a2c20b06890b2e10d82ca833b0ffc0ce45b5801a19b2202c20914a5044e283811286a304441a842ef881e0bba1f6c5690809080e10183ec8af300342bc4279822209e229ac311093e14d420443ef880e0fba2b5c5810d5d0a2637186cb0512195a26cc5170da112b610881e3093b0844135821488cf12541b8427988ce09e224bc0ad02cd05be36586b90db605bc32b424184822a1c121446783a21a0413b445f8b7e1af2132c55d04c91136203845103f605a2069c0d306e1109e233866682c70df40b1442588be128a210cb4102d10f864b68429069a0b4a1eac44d02d10dee341837b0cf106ce143851703650e8e2a98b1086f70a24325430b8a9e1272162c24516690aae012891a85530aac37e42a5899e0c92132c3e1002e117c5934233899210ca116c2b102cd089e4fc8017014203e20fdc42709b107e60088a8283ef12b436d417f82fe2c2a0f5c0eb0cc901960328b42820f0c4418740bb876a29ea006c0bb0d1a14e4346810703ca06f421f8435087606dc0df81eb141a054400688e915c207dc0fc8387009e03ac55581fb027e026454383c5096209943a941f98d1a041c21f8435087606dc0df865f15c22834308804f155607e40eb8421081107e624b800c83ef1a3408381bd087e10d421d81b7037e197c0f58ae1141a2b74494808702be05440f2822d06161fa4212836f04660dea0f5c00d03ca1844506808715de2b8456e815f045a0c2c15a82a9058a2c14014825d155607ac183848102d20794006822d06160aa412e88e90cba079411682b5070e157c458836103ae090c2da41eb88422a62083c68d0a722ae408341338ad62a8458141078d1a10d40838133037607da099c133020e07e434682b5087600340f280db01ce172c0f581c1034a086c085803d03cd07e621f843b0d1a041c099822f0c2a28b40f2822d044e06c446981f909020ad400683870efe0a940b483d5116107e604b866883ef06d45068ae115ba07da099c10703ca10ec34686ff0b9624a417288d2820f1a3415a81e5087e08b421d8435001a2ca458286ff020e06d430885b9026612040b48305070e118c45884b703ae28f41504133801a18445708a0d15ba079411684830a8e15d415382a10276075c2048ae1070e23d41a489ff060d041e34681e5001a10fc1168b29160a) (ReplayFast.packedGroup 6 0x77e0dd81de80cb2c6c03243258a5e140427f83f280cb019409f4313924e0b1a185c08d03cd0c1e1f0884285fb00ac07c42e7883205a45a084b285b710fc33842cb8ba20b1a164c23508ed0aae01382aa85770f1414f42b98f5a25ba15bc7ad12e10616214818483bf06c40de8014822b27e40ef410b81b6030405f817903be0044030810b0229078628c845c83bf07840ef8aab0a25059e0b3851a855313bc07942a5878a051201cc03901210a6e1e285368527151c1c442898d920bf4297428189de2d5213fc129053509ee2c2852106a509e60d68209044102c60588a2284db0e4c18342558092005a08ac0db0142079c08a8312848f065c1de8b570c2a152a119c34d024a0e1a10fc8b106e902be40482e080cf02bc033839906b1087600682ba8433003433d41ff8d0a05de0bb869082ff22c40bf83fe83f70f2c1e783d10e25053e16884c9029d07a610d81e8838b10e40e241ed85b613820f1c4ef162100be15a802e83bb056416541d380ce0e6a0e8c557061507162bd8232830f00b436240f3883203ca029c053102629dc0e2401f803e061a0a1cacb0285072e1b088ba8383068c1a641b38ad211f20cfc4cf14e506460e581aa82bb0d8c1b0815c82ff12641b64173802e0234193416b879204f2098c431145204c20b3c21f0116023c16a41338c7a2acc0994163834a042a098c13112da0ff45a2413395560882061c64909ee134c0614131945225b431e8b4b044103fe01881ad01eb088c31e82210aae154455580a50b8d0236044808c815304c40958166813b2ba425d849b15f502561bf82d4810b1254544407582f2051453f8a5a80d71894545404b80e2198a00ac43f0029011607385be805f02fc060812b1556079a00ac0150b9201ac0bf8387069a065400a8075009602040178213053a12d409c81e508f20112017c04b005e081c0e0402f805e012c00a807500d60e1c040834d018202fc271817f08fe120410a841b086a0a94186819500d600bc00a8075070e030405f84e30096020410a841b090211fc21a82a500d6005403a804b010210d409580db018202fc0bc81e508f20f1425a808504fe1cf4428887f108d02160bf859b036605ca03ac65b002901ae00a85c9002a012c07d80c102f203f44fc8075005e11fc3ad84810746293c05f835513d612945068a69092e07940bf847900d6084c09c80450332058c2a48093095501ae1968069065601ac0cc8163010901ae20f85b8802b012c0e0819100d6005458a8aa2808b16f449f4015805e11fc22b806b009600bc0e0819102fe005402289fb012a17ac1c389fb086a10ec23f80c3014602941e982a3168205ac185830d084e298424f40958876084c1c380db08fe0ce4180809506160dd2022c02f02fe02a400a861100d6012c3ad8a690d5a011404e832d0672021204ec199086a10ec23f8481019a113c20384bb04f60a8c5a083d708aa12f417f8a3d094204cc36d4045886a10ec23f848101fe027402284d501ea0ca204ec21308fe02720ccc6db0d96095435c40f58746025a054c0a9070e012c01780f503ba16e207ac0a9005e011420f40a9802a01ac01781c10096064421a843b02fe11fc24080a90bd627ec06180a3014a0f4c1518b4101ea05ae0b58409019e0c54543416b880e2c4417f8a3c81eb10d421d8427061616dc24f40a980d6012c01781c1032210ec23f8213015207744fd83390602025418588f48153084c23f8377013b07b43c28a72802b00541c3802f002a0704025820700d6064421a843b08fe12043ad8a69094a113407f8a0d1602078a00ac02f0382012c103820900d6064421a843b08fe12044fd80c3002a028c04e80a903fe0a94570859281530ce4186821d1241027621a843b0902025c5888339150d01ae07d809d005e01ac40080fb038210d421d804b02fe11fc24080a905462d041d18a3d07c601ac017817f090211fc025843b086a070405482a3168203ec4008169074628f4103838705fe0c2a054c20704fa03ec1bb8801045e18540bf832d05260c9413d826d097a0e740cf80a9070205ac07a81958db61b1c12a86b681eb0aa44c081990d9501ae07d809d01ea00bc240847f009610ec21a861501fe03ec40083a3012e08bc506817f032a01ac059838706ee0cb40fd40b3819a157a035c02f02fe120423f80fb10020e8c21d8435012e012c30a80ff01ea16bc0ca822f141a07040c884090432074410981d308a6114422689f900d602cc0b441d1880a074210cc17f01f60ddc1968ac303f70cec04241d1812e0ca41bb832d03a207ec19580858db61a5404241d186ee05bc036809703da05a428581d083db0c041854195850e0adc2cd81b30da103d6017848108fe012c21d84350c2a03fc40083a3045e283407a8aa3069a18fc26882470026202207ac0fb06ce03d40c0848108fe185407f8097100205fc10c8409032a120423f837700da0114231850703d9086623f84810432084c22884a708990866240847f012e0ddc036804506ca05a428581ed86f605bc0e8c6db0daa195438383dc832b084c0f180110a1d03fe21e81d108bd02563248a82809703fc0258615100208bc3bf809501f5012e02580ff94de0702025c0fb009605fc0068555013b0d345ab8181070d012e017833d005e070420d85cb045e28340ca800b100210d45318b4d02fe)) (q (ReplayFast.packedGroup 6 0x5e409e82fd149d08fe0e38482847b005c1a583a082db15d40fc409182da192a004c009012108d600485f6845b0024304422980120d62113c00905cd088600482c8843b00241544213801209fa106c0090ab10576004815c810b002404240a9801202a2061c009018502ce00480b28413002422741f980120e8a0f9c00908cd07a6004835483cf002411a41dd80120f520edc009044d0766004834e83af00240f341cf80121d9a0e4c00905150716004877e837300243a741ad80121c7a079c00901e505560048154808f0024023419f8012182a0cbc0090859064e004838c830f00241cb417b8012128a070c00901c105de004855a82d7002424a41698012154a0b3c0090a95058600485dc82b7002427a403b801200ea0a9c00914a905460048352814300240504147801205a20a1c581067a0ed45284117878e0c0c08b40b981720eb439283af0e4100ae0158b14827b00240bc8762826700242ba8420820b002421a857507ae04f207ec00909d101de1bd807703e901d603a8b14817b0724099407b88d203f41914077839209cc0ac827480470c14109400980461b0c004807b020a085415a82af00ed01ee004821300da163c0a180bc8013002441282b5055e00342ae854d028e19c42da87d1090608e441885ad0a8a186441483f705fe14644174009856a0ef40cb82af001a0ac42ae854d14ca1ec40a386710b6a0b6c241833d043a00240f582ab02b5008e011815100f5050e0dd88210286208a0a8c1bb02c2054c3bb407b80f611e415a82b102a202f4036821114ca0084006815b8eda12a43fb4151817a01b40a8830d05620abc15082b1055e0aea0a8c2b5055e19c42ae854d09060ac417f815b053d051e15a82af03be19c20a1c3bd05660ad4157824b03be1a8a011c2b5055e008c03bc1df0d3d008e40580bd0042003403b87ad0faa1d0c1de87d704961f5c00682b105660ad415786a308f210fc2aa87f7042221fc53287e08033008c4ab801911cd04f627e843b064e025a09dc077030d011603b8044826f103c518410b80ee0c7a083c04103d1020e0168083025a01dc32240bb8176041a07fc159045903f621484b881f3102417c842681eb05e40a1403980720992011c01b0046237a06ec32f06621b4a063c1f90b2502be33c855502ed022e0458a6e813b0dbc066837105ae155c5b0408b841a04040ef869f013a06e40d6819304120834016827901fe18f411189630116124406380ed00fa0c1405740c7951e1dc2056c1370a6d027603c809d03be1a7c10481510362088204ec1b10412077c34f802d032603d40de802d13f20a0407e40918a8e153c2ab814680fb068419d407780ee01ee15a82af0d3d01de0ef842e806300c454f841d162a024457a406182f201dc03087e900c201dc246807700c201ec063815f012205e412d80dd036e108c27c809d051e0a540568229058a131c03e40ad809e01dc030809101ba027403d828f09f2057c0bc89f904de07640e28670813b03742e28596812301840bc807709e203e403d825b02be106415880ad14ea10042bc837880f705e41488473153601ec4fc406184c20ac4086806109ea02440bc8077017e030408580590bee0c32030c06102f20ac40868077012214b44f5809d052204d421f813b14520cfc187406182f20ac40868077017e0304085809100ba01840ea81cf039a076c09d410b80761a6a048c0c1017e01dc08682b102f204e4048809d021609dc52089f1048a067c27c8167027a023426d84970192090c1954167826e04e406080bf021a0ac40bc8aab03aa05ac34d413d8272027409b80c1021a0ac40bc812509b605ac4fc81cf02772d342ac4125894a018401c410b85621544211850904f50276086809d04e5024603b8125036e27aa03ec579027501de0bc810b00ee136c2e2817b08e6139c03e8091027710cc338409180ee05e426d810b0b8a11cc2bc407d8706042c158810d00ee05e426d85c508e6167427384ef164a0eec2ca807d03ae09c4135849f07e501f62bc822480ef042c0b3807d00ee023c048857f0ce10246085816700fa01dc047825f0ce101f603b846906c501de0858167012201dc2bd857908ca071203bc1790216043403b8141051e059c366407781220eec03b813b05622c1c18483951646116a03bc07702f2042c086813d03e601f4555815f07060d4411e816703ba0af20f9c1790216043409e807d00ee2aac0af838306a208fc0b385790446075c1f9407782f2042c086813d00ee00e4130822e82cf0a44575410b8122043415880bf0182079c046810b077604dc0f9809102ce0af62868afa83e727fc184410b8122030408682b103ce02fc555808d02ce036c0bc8a7f15da0e342e68041024a027425d84070215059e09a81f281230434158830b05820c2c19c8179021a0af41478091052219c2048c30b070a02441c1816686c7139c219430b870a1e2a048c10d056205e418082ff0a5604fc07580bf0182079c555808d00c6024419f804100290b0605f80c10615097e12f82c084872ab4034824284eb2a1413a421d801a08741be866e831b105400d818c86b3106427783271561051e0b484e515a6051a19dcad3096e051c24880d2857f0b0c20c829d057e15cc21b8a4d15ed0afe15f8b548653151c2b143278a4e14842a9848e857f15d414e83c5057d) (ReplayFast.packedGroup 6 0xe0403683b7096902ae030809f076a0e7c384854f070229ca04fc337003501b626581b880c3006c04f8337013e018400583d1079a0f3c07e80ab07be1c440a18ab500da1c5207ec10f0c9102ae2968b5305ad027e1f2800b013e0bcc2c8409f80360c54033836f00360c54033800b05ea0d740058075883222c2036c2370de9019e1e683cf079607ec179872e80c30bfc00d4031953e124c58a8075052a018425a401b8002002c00d8751061e1b9c03680ab0e4627c42498031099a027c03340ab86121b9c005801b0ea20c3c00088170cc206342c685d514e1027e27581e709d6161421280fd05a101b6005806d0e46124c588406d80021b9c187800b14c2187c102840f07a201b404c809f0cc212440b28687106a019c288884e80db0004373830f0016006c3a88a610c3e0814207806d0e1a2b1c2d480670bda02ac40b866081570f341e78b5a80db0004373830f0016298430f8205079a0f3c20e84b5096e144424284910cc20d1c2f8861907ee11e41e1401b800200841e683cb0dce006c399822114d5006e005841900da198400086e7081e12441e883cd00361a1c0b28b0f0156295c17a846d11621024114842906e501b60008b5d0b1a175453886e680cf1a1c0f7870c80030004036800105ca1cfc03381bd004e1df20c6c48b013e1312000c79d00161bac10e85110f4a1bac00583cd079e0f2c0c6848509221e641a085f1000217f43c883b105fe1e7a0c6c1e30015031e1e683cb004a103c4ec406d85ba1e32033c6eb07e21e4410387a48017031c033801d04be01b4045825b0016104c16385d90b660632036c0c700ce007412f806d00160f341e5826b04de0b9416f85db0bda102c18082651436225c46485d90baa015c2d985ff10660ecc08e84050dd21fe2137c067003a002c20982ca84b7002c3f9825b0ff109ae00587c904b61f2a033c067018e01b413788c904e21f2404587f3004e09aa138c0c7119201b4012826b840e09aa137c00b04de009412d876f037a09c2137c06704de09cc2fc808b037a1d02139c00b004e096c3e5876f01d6230a137c26f0f96022c138c76d0ff109be005806d0b9e096c2fd80270bb62d3c16e826f0e82022c3a2426f837a1f8c1f887dc80cf002c063806d00ce1e943cf873f0b9e097c2fd80270b12176c3be8b4f0f2206bc3c1824107e21e32135c3011125096e209825a84cb002c20982c70baa17fc03682070b9e22d4449887b008e22fa12fc00b0826019c3d2879f04b70c4c2e7420794962d3a063c06d00ce002c18282ff0f4a1e442228b4f0bce176c2c685d10c2e286c3bc87fd08161df43cc825b0f1200342f9406d80da002c373840d00ce1bac063870d004e081c16340c780ce1bac036800b0dce031c3a88a1b040f17442ed8b4f04030c0c34340c780ce022c375406d80161b9c03386eb0e66173c2ff85d50ffa286c386808b0ea1019e00580670dce01b43998515018d07be1e881ee80db019c00586e7040e198412f862d00da0f341e783cb04020e3c523871a84bf099412f870c84cb008420682c70f86176212fc2e5037a1cea12dc0a71661081e01087ea80cf002c033840d00421fac163801b0baa17fc2e78207111a0bfc45a42078016019c206801b079e0f2c103825b05fe1ef412f889107c61c741af80eb10d20b7c3ac425f8042103416385d90b66006c1728759037a28943f1425b8042103416385d50bfe173c2ec85b30ba2162400d8893144a096a103c00b00ce008420682c70baa17fc2e785d90b6617442c4801b10b6081c449825b84be0992103c00b00ce096c28b8021081a0b1c2ec85b310b6006c1e883cd05fe1f8c42b820704a22d9a103c3cb076a0eec1f28663067201c4103869084b7008420682c70bb216cc42d85d50bfe173c2e8858904b6097c17f82658fe622fc0de82e50ed1097e02382ff10f61fcc16f82410ed206bc40c425b8042103416385d50bfe173c00d83cd0796224c12d889107c61c841dc872a84b7008420682c70bb216cc42d801b0fc61754309844b09ba06ec4244251866e1c2a103c20714521b82120c3d1079e1c0a033c00b0826019c461801b112e0b7444083f105ca1dba033c00b0826090444082511172011c00d8896808f0d7c18a82d503f6019c1f5804684a3002c205858d0baa160a120c0210016104c12088b91056102a120c2df0ede002c209824111920f8c1e683cb00361c841c788968483002c1e683cb0b0617542ff83b302421f1a042c16b010a2a441b08391028d08862ea812105e1080637586870826006a063c3cd079626c42c1401b8e72178c0f8400b91a2080400d87ff037a1dcc20d8659081e0b9446381bb03620054006800b113611145a785db0c2e024c3d58305119a07841d48864801710a422084e709e60d9c12883d107960c540c281e705a6031c005840906be0dfc110849f0d1e02f4120424b969e27f409b4201910e080416f87728403006c5af41ef85da1f0c2f4401b8496196400d85a90bb62d3c100401b83de006c33541ef8ee607bc125cae30f5507be32c81ef04030c0444d41ef805207bc1e883cd088a0ba42c385e883df19641e883cd079607940f78201060220dc432889b14160d14222811d119a112417441b9870229cc57381810afa14b40dc8b20848f0b641908160848b091c00a413d809e013409e4243819a))) (q (q (ReplayFast.packedGroup 6 0x3d4008804d0d3613bc010c4fd16a9006e0a881f8800b0b0c1e28004801727d41948104800f03441064005800a29741778670800b00141e2801b057e001c235800b004602fc06084e31582069453e802901e9002e15f800b000f00841e2800514ba043c29b8b19000e09f401f8a29044608940d2815f010e01ac12e81af06ee0cfc38c80c5015d00fe1e2801b000e14dc0bc8a7d005205f40324029826a0c3200dc179078a0434540829503aa006c0a089e70c49008e0bc813f164a056409e861480430f1454e8b3c8037141429940078ae60c92002c00700420a7400d8005078a05e409f81b511d1001e0038021053a29743384007800e008434581d905dd008600d80050549006e14d829d00162974366400b8aea0bbc5a08a34800f0f1454e4005853604bc05f80c1042602341e28005021e0c341878063051215d419f4005826a02b2001c481030a0fc418a819b0086063c00a8365028e074c0704001800e0004001862d0036001c00188c30016001c001862d081e0004006830111222d3c22285e90bb616cc30b818903c21fbc51d885e80071db4001800b083210a4277844103be11e4000870d0ff2003412580228007002c00180010c72220401487dd1476001442a87bb0042016a014c003000e21dc00584ef083200a433988708053000c0038877001613bc20c87fd0ba217b40c68af51071008628c80c6800f001c0dd876d0042012a003c021000e02d41bb80fa8043008401f81bd001a1eb40108007004a1c343fc8185040e1f8a010c00305ca1d540008029000e01340de87dd082e08e42e085a90132176c00b805f00ba209c02b8868800f0004005800709220084544805303020184066817680c3000401680a701fa005a029c001014e0184029812d13c5018600080a7005a02341f2405b860a21ea029c00100a6055c09d4053801612440b08a888043008400187bb0ea2001c1bb83cb085206f41f88b3708e206fc0db836b0f5e1ef457086a505f61aa423c85450f95001e00380530ea2000c3dd81bd07e21ebc3de802700cd014e003802185ca1d02003c021000200b41bb800300160b9400386390e7610a401f8471013a016a003c053000e009c00083010eb2081c3b7405b883201f44044007800200b4085800300020f441e683cf06021ff42e885db0bda0d0c003809905d6005c01f886880a700040168003001621c43af84710216106403e402180020084045870c80430ddc002802100970b943a24021800600143ee8001005a03a401f8b370216038c18e81da800b022c0004003800200841808003000a177c2f282dd11862d3c448400580060b7c12082dd0009008600182dd0c59000e00587b90042000c00082df0ebe06dc45c88110482177c2f28b4f06022232023c05900b6073a011c3010fc50086005841900420b7c39d40218042177c2f2800b0006198400084ef01d61f3c3a885110dce031c5a782010e650086120802080070b74001401b860a22fa001c0030ba217642c485ed0b660b7c1208b5d0045000e1e683cf00360d0c1a0800307f20b1a00dc5f50bde16cc2c582df0482006c011c0050482008c0db80eb0f65008e12082df0e9606c43b78745004e19aa00dc5ef0b16090416f85f50b66002c002801b0e961064277842b0ede11040ef840f163a1d12010c1b70e61006e01285ef0b1609040db8a6b103900163b281b710290006029801b05fe012c000818300360f4419b833d0de608dc387400180020f341e5806d000a008409083b30bf617fc2f685d516ba29c4029801b1102011c45c40218096006c1f480530046002c3dd8315083213bc214818f08820d9423f8226800b000401180050f9629c403085d0800b000401083d1079a0f3c1e58121076617ec30085ff0b1216842ea81f107ea0014166406d800201c4049887b00da16242e880748127006c02583e900a6002c18a803f063628dc04a81c902d2286428184b080eb29c446440718ed2024c000406d85be09043b481b7103101862c482df04821d040db87b280a70c3402583b50096006c1e883cd04a1012e1e683cb0e42012c03083b900160f3c1e584b503421b7a025c0530796198c005849100c20ee400d82ff074e014c0008021094205342a0853d0a760f2c1f2872b0672012c39387ad00da047c28e86410c4601c4103847c80e3002c42b82490fc501b6011800100421ef4033c2070f950186030801b06720f92030c01b061a0bcc19f4053879a0f2c02983bb0e41014e00d80610046002c592830d062a019c17a805300ea0dca029c3cd003601841e582f306721cd4033831506320c5c011814504fa2c9408e80010042002c250814d0a8214fc29e814b0a760ddc0e28109021a1bbc036873709be18bc31a85c30c4609a40d982310ed6111c029406d899613b40c3837480c301841e683cb07a21c5c011801b05fe12ba030c3cd07960f4438b83bb0619008e011800b0922161404f806107720c32011c061061a027c030811900da0f2c1dd8663013e0ee41d3806d00c202d400d80010016128429e814b029214ec1e580ab0246168c2d385c30c8614743788269038601c434983b90422008c4278113166102ae03683cb0d8201b404f83cb07720a0c371409f96ce01b600583d1079a0f3c0c0809f00da164438881a107021d1c25a406d8016060405584911512) (ReplayFast.packedGroup 6 0x11e400481df0f5a005c01081c70782001400e82c70ba6186409b875d131e262400188e0800b11e400481df0f5a005c0028006804311e400481df0f5a005c002802105be001e477875d0c3a175c50d800711b9008600481df0f5a010200bc1df00121eb400288eb002e0b7c4c2401783be00243d6800511d600740e3899d08f2005c001887f1315005e0ef8009000a23ac1718990800f001c0f5400b80720842002c0050b020f8c11f4005887e0e1c0ef8009087610d400284690672284c0398af90aea002c07680f1002e0f1c010830305ea0bdc019840902e6054c19080ce804300145098575087e0e1c19c8af9002e0f1c00581b515c22ae41848019810208aa00bc33908d20bcc167835f0645002e0028a130aea10fc1c380cd001200540108a8b045e27dc1e34005887e2ae41c381df001210ec21a800504b20c1c26b8a2303820f84058823306960d241c980d10c06142c01080f900160fbc02e801700fe08aa002c005087e2ae406e803a800b001421f8387019a2ae40ef8009087610d423c8253002a00844b68a8b0c2a0f1c005875711ea0d242048443008a07b4488801907cd002e21a843b0a16120423f82ff0396051a002c009000a094c00a8543060a00ba002c00b000a2d042ba843f1572150c23f8147097a0ddc00dc6db0d4e05ba005c57504fa002c11f847f003500f621f81c7002100e635a8a9908a612b424f4009807a10ec004804f009a03bc06f81bd007e010c108822d0072120c2c087cd036e011c5708211061e0c241f782f30df20f1a023c03d08760024027804d01de037c0de803f008608441168039090616043e68757087e2cdc1f780bb11e9010e077804d009e00f4004843b008e00e42418581008500e6234846b0071010e01f803d036e06fc0de843f00850116198819880871f34027804d008e005c3ab886315722be40408043070e0f1c1a581168087013c02681e5070e065415b823d017100fe01e8757036e218c01e81b7007e2ae4006823f0456160457086f6807f2ae401e843f0db61b9400686790aaa19fc3588676807b00f40db81bf069a0cf455c832d087e065401d403d867a10fc1c3403b8db61adc36386b10dad00be4b68481087e071c01081b1087606d40db847901f62ae401783e30076153c1c381dd09ae110c0ca803e807700840db843f087606d407d83e30c2a08bc24081c7086a051c2858b41070e07141e3402f804206dc21f843b036a12040d88435061a2ae411780fb038e00bc12283eb045608440f98386805f28b40f9833d070d008621f81b5086a009c01d8021000e00f40e3802f003603ca01ec1c7004e001c010896d00762ae406d843f087606d40db8435001a00bc24083e3010a0e1c17f88f5060e02cc0e8810703ae02a401e404185be23b201fc2850b36080c2f0403d8c9206ac0d38555007a002c020402f92da039c06d875715f2120c2ba8581070e23d4188812b015204e4017810715f601540b3400780760c3c01f847f000d00fe013803b087e10ec0d88021061e0cf423f8481065a2ae421a82ef007d01060fa82a7050d00fe006830d01b60ddc1c381f3042200fc0ff822b02c607d201fc00d0456068c2aa4007887e001a010c03b004e10fc0da84350086008406d804102b202a401f404188ea039c0204043808605644fb4043886a10ec285847508d200ec01380e7087e075c0d6808f03560e1c26b814709020bcc184404183ae06b4044808f0c4a06ac1c3803f0162091c186403f88ea284c2ba83c68077009c021808101b6039c0bb802d157206c421f843b036a06dc21a803f070e00ec0e3804502b2010410681911486086c04789fb150e083c098811106ea12dc15181fd0ead011621f802d004e010c04080e7007e0e1c0e380db02ee075c0508255008a1d5c3e688f500920e64136404986ae0f1c20380fe808b02840bb843b086a1204182830102ba0dd410f876102360742021c0db01ce05dc02280830082189201fc02701ce00b408784750a72030a01dc02d0352035451181771485009e01381b703620ce44b680318eda15c2013c1b7038e1d5c1708ad912da01240138b61005a2d640694027838e00340138ad7036a06dc01382e1061208fc4b680490aea0bcc190830f04860f1a013c1b1036e10ec21a8479090211fc19c896d121a15c42088027031616b430c8459088605fc20440298f5a15c2011c549121a080c2b8402186720c3a004c0210012008c19e875680471604277822708fe2942010c009077e0082004c637001210d427784190aea065c113849107f623d2004c4190011008621f84b4803715d427781f8802305b425a4007890207e2000c001055900160148007000a148c294801a800f001415f83c50022233c0bc8a8f1592008c0938021000e0f640e6815b044a0832003c127018202fc0bc80591556189401d8006804300141e2802080470f14002859f152604f454a802184c20082008c3c5057e0014008860d0376008a008c011078a0514002802304c214a40fc8029857e15e2008c2bf0af20afc05f80c100220364002826115a600a452e8ac103f215d4338402982f208b408a40118022001429185290052155c00d4029802204a400285230a5203041e28031017e05e412781470052067c11a830c8053083420c846b08de29e40a783c2802303041e2800502f2)) (q (ReplayFast.packedGroup 5 0x436b8003066608c43268697075e002a000c0050432000414b83a704321b5c32a83ab075e1b5436e85030d9d0006000800304ae2c32000c219001a000435d82990009000600680030432000432782971619000610c86d700060cd400686070c421694302821702ea15bc19982370d8e18ec43381010d661b6c13e84fb000202dc28f81710c8e130425f85ba801b000c0068b0c80170cd430386210b4a18142e181750ade02dc28f859902e2099c037809b0b622802000c5c30ade02dc27d82670a3e0004141800a801b086431d86d700060cd430386210b4a181410b8175052e0a6443381010db609f426185c30dae000c2b783330dba195435f80b709f6099c28f8001001705c41f685650912002a001c0030db1002e23085ba8013000c34f4007956a00165898003887e071c00680050012077c0038ab9000611e43d6899912b2103c01282c70ace174c4b2861907ee144400883a5133625ec33d82a30416098c24e823b12d10016001868903be071c00280a70016000c003800d004e002421d843508f2003c240833903d205ac0bd80cd0412142c07c844305f2051c18683690726004c0ce867a8027008c0df812502b5003e18784830aea0c42002c00f09020cf4196800303be001c0068ab900120014048864b016a10fc008801316821b242978531074e09f433f83db0c0e1694081867c80270a9c0fa87ad12f5003e002800b0006001c006802700122ae421d8435087e15ac18785770eae0c242418a730aea0f1c17986f705a60b842aa8034800b002c00481df087610d421f82110022003c57c83090f9a01a4002400f8672002c0ef821504fa115c0018007004e002455c843b086a10fc32482d7001e06fc02780d701c6030c05e82a3026612f4015824d032a006a007c0030061002e00181df001a009c004843b086a10fc00789e3014e028c0528013002a071c07280110016055401440138012000c013807913c6029405180a7002600b44fc8007157210ec21a843f037e038c00b846908d6064a00bc07913f20044005815503260674111840904160a4c04b8077137227344df89a5006e274a005c33914261d5c1498a7308120bd403d400983be2ae40018009004e02fc06084e3003208ac10a8211052204e423d400982f2077c0038ab9086a000c21f87e90192032c06682d9001206fc2e28929032a0ae2004c179023a1714019892901ee15242b88051003d001e0018689087e07da002c21504221d5c30784030015000e01e800d004200240ef87ad002e071c1e08005133e23b44c3801d058e17442f685ab03be10d419c800305a626341ad835f132e121c1c58340800b) (ReplayFast.packedGroup 0 0x380010012000c11882190002001414c86a0800b086414b8101051a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17116 : (runProg 6 (evenMask 217) (s17116,get4 s17116 0) p17116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h42 h72 h76 h84 h88 h90 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have u8 := (R (R (R (R (R Z4819 u26 26) u42 42) u72 72) u90 90) u106 106)
  have u36 := (R (R (R (R (R Z5544 u26 26) u42 42) u90 90) u100 100) u106 106)
  have good : Claims4 f s17116 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6234,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1094,(R u113 Z2527 113),Z3749⟩,⟨⟨(R u102 Z293 102),(R Z6595 u118 118),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1504,(R u116 Z2902 116),(R (R Z5337 u26 26) u90 90)⟩,⟨⟨(R u15 Z621 15),Z6828,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u102 Z1954 102),(R u127 Z3152 127),Z5743⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z7258,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,(R u76 Z2275 76),(R u127 Z3298 127),Z6038⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z6298,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R Z1176 u88 88),(R u49 Z2609 49),Z3823⟩,⟨⟨(R u65 Z434 65),Z6634,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1548 u90 90),Z2965,(R (R Z5430 u26 26) u90 90)⟩,⟨⟨Z689,Z6902,Z689,Z689⟩,Z2016,Z3209,(R (R Z5843 u42 42) u106 106)⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z7338,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,Z2344,Z3420,Z6088⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6430,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1282 u81 81) u90 90),(R u116 (R Z2694 u100 100) 116),Z3877⟩,⟨⟨(R u76 Z496 76),(R Z6682 u118 118),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1655,(R u63 Z3023 63),(R (R Z5528 u26 26) u90 90)⟩,⟨⟨Z720,Z6983,Z720,Z720⟩,(R (R Z2104 u33 33) u42 42),(R u63 Z3244 63),Z5959⟩,⟨⟨(R (R u84 Z1017 84) u88 88),(R Z7658 u118 118),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,(R u102 Z2389 102),Z3560,Z6144⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6526 u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u84 (R u76 Z1440 76) 84),(R u63 Z2811 63),(R (R Z5173 u42 42) u106 106)⟩,⟨⟨(R u76 Z601 76),Z6752,(R u76 Z601 76),(R u76 Z601 76)⟩,(R u36 (R u34 Z1829 34) 36),(R Z3096 u52 52),(R (R Z5581 u26 26) u90 90)⟩,⟨⟨(R u79 Z752 79),Z7191,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2218,Z3264,Z6008⟩,⟨(R Z1074 u81 81),Z2479,Z3656,Z6202⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6258,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1108,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3760⟩,⟨⟨(R u79 Z341 79),Z6600,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1516,(R u49 Z2921 49),Z5370⟩,⟨⟨(R u79 Z645 79),Z6849,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R u127 Z3163 127),(R (R Z5817 u42 42) u106 106)⟩,⟨⟨(R (R (R Z886 u17 17) u20 20) u26 26),Z7264,(R (R (R Z886 u17 17) u20 20) u26 26),(R (R (R Z886 u17 17) u20 20) u26 26)⟩,Z2295,Z3318,Z6059⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6318,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1181,(R u116 (R u113 Z2623 113) 116),Z3848⟩,⟨⟨(R u65 Z446 65),(R Z6647 u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1553,(R (R Z2990 u26 26) u42 42),Z5460⟩,⟨⟨Z703,Z6912,Z703,Z703⟩,Z2028,Z3216,(R (R Z5848 u42 42) u106 106)⟩,⟨⟨(R u84 Z951 84),Z7427,(R u84 Z951 84),(R u84 Z951 84)⟩,Z2351,Z3488,Z6098⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6463,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1287 u81 81),(R u49 Z2719 49),Z3885⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6695 u118 118),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1765,(R u127 Z3049 127),(R (R Z5536 u26 26) u90 90)⟩,⟨⟨(R u15 Z730 15),(R Z7007 u118 118),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2121,(R u127 Z3250 127),Z5966⟩,⟨⟨Z1051,(R Z7671 u118 118),Z1051,Z1051⟩,Z2401,Z3613,Z6155⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6571,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1471,(R u127 Z2840 127),Z5189⟩,⟨⟨(R u76 Z605 76),Z6759,(R u76 Z605 76),(R u76 Z605 76)⟩,(R (R Z1892 u33 33) u38 38),(R u116 Z3106 116),Z5628⟩,⟨⟨(R u79 Z757 79),Z7222,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2229,(R u63 Z3269 63),Z6015⟩,⟨(R u24 Z1078 24),Z2497,Z3670,Z6210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6271,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1125 u88 88) u118 118),(R u49 Z2548 49),Z3764⟩,⟨⟨(R Z349 u72 72),Z6611,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1534,(R u113 Z2946 113),(R (R Z5399 u42 42) u106 106)⟩,⟨⟨(R u79 Z656 79),(R Z6867 u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1977,Z3177,Z5823⟩,⟨⟨(R u84 Z902 84),Z7274,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2327,Z3327,Z6071⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6342 u118 118),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u24 (R u8 Z1192 8) 24),(R u113 Z2636 113),Z3860⟩,⟨⟨(R u65 Z452 65),Z6655,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u127 (R u79 Z1595 79) 127),(R Z3012 u106 106),Z5503⟩,⟨⟨Z710,Z6934,Z710,Z710⟩,(R u36 (R u8 Z2048 8) 36),(R Z3225 u118 118),Z5854⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z7437,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z2369 u38 38) u42 42),Z3495,Z6106⟩⟩,⟨⟨⟨Z194,(R Z6486 u118 118),Z194,Z194⟩,Z1392,(R u113 Z2744 113),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R u79 Z555 79),(R Z6711 u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1809,(R u127 Z3057 127),(R (R Z5541 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),(R Z7029 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2130 u97 97) u106 106),(R u127 Z3254 127),Z5986⟩,⟨⟨Z1058,(R Z7716 u118 118),Z1058,Z1058⟩,(R u63 (R u15 Z2421 15) 63),Z3632,Z6174⟩⟩,⟨⟨⟨(R u8 Z261 8),Z6579,(R u8 Z261 8),(R u8 Z261 8)⟩,Z1482,(R u127 Z2849 127),Z5324⟩,⟨⟨(R u76 Z610 76),Z6768,(R u76 Z610 76),(R u76 Z610 76)⟩,(R Z1897 u33 33),(R u116 Z3112 116),Z5704⟩,⟨⟨(R u15 Z762 15),Z7234,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2238,(R u63 Z3274 63),Z6026⟩,⟨Z1085,Z2504,Z3701,Z6216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6279,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u24 Z1130 24),(R u116 (R u113 Z2569 113) 116),Z3813⟩,⟨⟨Z406,(R Z6624 u118 118),Z406,Z406⟩,Z1541,(R u113 Z2955 113),(R (R Z5420 u26 26) u90 90)⟩,⟨⟨(R u79 Z660 79),Z6877,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2007,Z3197,Z5832⟩,⟨⟨Z935,(R Z7285 u118 118),Z935,Z935⟩,Z2339,Z3380,Z6079⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6415,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1259 u17 17) u26 26),(R u116 Z2684 116),Z3866⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z6667 u118 118),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u24 Z1617 24),(R (R Z3016 u90 90) u106 106),(R (R Z5517 u26 26) u90 90)⟩,⟨⟨Z716,Z6973,Z716,Z716⟩,(R u102 Z2059 102),(R Z3229 u118 118),Z5931⟩,⟨⟨(R u84 Z1010 84),Z7583,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u102 Z2382 102),Z3524,Z6126⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6507,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u84 (R u76 Z1428 76) 84),(R Z2776 u38 38),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R u76 Z594 76),Z6726,(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R Z1815 u97 97) u100 100),Z3068,(R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R u79 Z748 79),Z7048,(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2135 u97 97),(R u127 Z3259 127),Z5999⟩,⟨⟨Z1069,Z7777,Z1069,Z1069⟩,(R u127 (R u79 Z2447 79) 127),Z3641,Z6190⟩⟩,⟨⟨⟨(R u102 Z283 102),Z6584,(R u102 Z283 102),(R u102 Z283 102)⟩,Z1497,Z2859,(R (R Z5329 u26 26) u90 90)⟩,⟨⟨(R u76 Z614 76),Z6820,(R u76 Z614 76),(R u76 Z614 76)⟩,(R u102 Z1905 102),Z3120,(R (R Z5732 u42 42) u106 106)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z7242,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R u36 Z2247 36),(R u127 Z3294 127),Z6031⟩,⟨(R u24 Z1089 24),(R u49 Z2511 49),Z3739,(R Z6227 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6242,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1095,(R u113 Z2530 113),Z3756⟩,⟨⟨(R Z294 u72 72),(R Z6596 u118 118),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1510,(R (R Z2909 u88 88) u118 118),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R u15 Z622 15),Z6832,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u102 Z1959 102),(R u127 Z3153 127),Z5747⟩,⟨⟨(R u79 Z794 79),Z7260,(R u79 Z794 79),(R u79 Z794 79)⟩,(R u76 Z2278 76),(R u127 Z3299 127),Z6039⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6302,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1177 u88 88),(R u49 Z2610 49),Z3829⟩,⟨⟨(R u65 Z437 65),Z6635,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1549 u90 90),Z2976,Z5432⟩,⟨⟨Z694,Z6906,Z694,Z694⟩,Z2024,Z3210,(R (R Z5844 u42 42) u106 106)⟩,⟨⟨(R u84 Z948 84),Z7346,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2345,Z3451,(R Z6094 u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6450,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1283 u81 81) u90 90),Z2700,Z3878⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6683 u118 118),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R Z1656 u88 88),(R u63 Z3025 63),(R (R Z5531 u26 26) u90 90)⟩,⟨⟨Z721,Z6985,Z721,Z721⟩,(R (R Z2105 u33 33) u42 42),(R u63 Z3247 63),Z5962⟩,⟨⟨Z1023,Z7659,Z1023,Z1023⟩,Z2390,Z3589,Z6147⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6530,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1447,(R u63 Z2826 63),(R (R Z5174 u42 42) u106 106)⟩,⟨⟨(R u76 Z602 76),Z6753,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u36 (R u34 Z1831 34) 36),(R u116 Z3099 116),(R (R Z5583 u26 26) u90 90)⟩,⟨⟨(R u79 Z753 79),Z7195,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2219,(R u63 Z3265 63),Z6010⟩,⟨(R Z1075 u81 81),Z2491,Z3661,Z6203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6266,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1110,Z2541,Z3761⟩,⟨⟨(R u79 Z343 79),Z6603,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1520,(R u49 Z2932 49),Z5371⟩,⟨⟨(R u79 Z646 79),Z6851,(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R u102 Z1974 102) u118 118),(R u127 Z3164 127),(R (R Z5818 u42 42) u106 106)⟩,⟨⟨(R (R Z887 u17 17) u20 20),Z7268,(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,Z2300,Z3320,Z6066⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6326,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u24 Z1184 24),(R u116 (R u113 Z2624 113) 116),Z3849⟩,⟨⟨(R u65 Z447 65),Z6651,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z2991 u26 26) u42 42),Z5461⟩,⟨⟨Z704,(R Z6915 u118 118),Z704,Z704⟩,Z2029,Z3219,(R (R Z5849 u42 42) u106 106)⟩,⟨⟨(R Z969 u81 81),Z7429,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2352,Z3489,Z6099⟩⟩,⟨⟨⟨Z139,Z6468,Z139,Z139⟩,Z1343,(R u113 Z2738 113),(R (R Z5074 u26 26) u90 90)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6696 u118 118),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u36 Z1770 36),(R u127 Z3050 127),(R (R Z5538 u26 26) u90 90)⟩,⟨⟨(R u15 Z734 15),Z7016,(R u15 Z734 15),(R u15 Z734 15)⟩,Z2122,(R u127 Z3251 127),Z5967⟩,⟨⟨Z1052,(R Z7680 u118 118),Z1052,Z1052⟩,(R u63 (R u15 Z2411 15) 63),Z3618,(R Z6163 u118 118)⟩⟩,⟨⟨⟨Z244,Z6574,Z244,Z244⟩,Z1478,(R u127 Z2841 127),(R (R Z5313 u26 26) u90 90)⟩,⟨⟨(R u76 Z606 76),Z6760,(R u76 Z606 76),(R u76 Z606 76)⟩,(R (R Z1893 u33 33) u38 38),(R u116 Z3108 116),(R (R Z5656 u42 42) u106 106)⟩,⟨⟨Z758,Z7227,Z758,Z758⟩,Z2230,(R u63 Z3270 63),Z6016⟩,⟨(R u24 Z1079 24),Z2498,Z3683,Z6211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6274,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1126 u88 88) u118 118),(R u49 (R u34 Z2549 34) 49),Z3765⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z6615,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,Z1535,(R u113 Z2947 113),Z5414⟩,⟨⟨(R u79 Z657 79),Z6869,(R u79 Z657 79),(R u79 Z657 79)⟩,Z2002,Z3182,Z5824⟩,⟨⟨(R u84 Z903 84),(R Z7276 u118 118),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2328,Z3372,Z6072⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z6343 u118 118),(R Z87 u98 98),(R Z87 u98 98)⟩,(R u24 (R u8 Z1196 8) 24),(R u116 Z2678 116),Z3861⟩,⟨⟨Z455,Z6658,Z455,Z455⟩,(R u127 (R u79 Z1598 79) 127),(R Z3013 u90 90),(R (R Z5509 u26 26) u90 90)⟩,⟨⟨Z711,Z6935,Z711,Z711⟩,(R u36 (R u8 Z2049 8) 36),Z3226,Z5857⟩,⟨⟨(R u84 Z1004 84),(R Z7442 u118 118),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z2370 u38 38) u42 42),Z3496,Z6107⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6490,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1394,(R u113 Z2745 113),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u79 Z556 79),Z6714,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1812 u97 97) u100 100),(R u127 Z3061 127),(R (R Z5562 u26 26) u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z7036 u118 118),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2131 u97 97) u106 106),(R u127 Z3255 127),Z5994⟩,⟨⟨Z1059,Z7718,Z1059,Z1059⟩,(R u127 (R u79 Z2437 79) 127),Z3635,Z6176⟩⟩,⟨⟨⟨(R Z272 u38 38),Z6580,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1494,(R u127 Z2850 127),Z5325⟩,⟨⟨(R u76 Z611 76),Z6781,(R u76 Z611 76),(R u76 Z611 76)⟩,(R u102 Z1899 102),(R u116 Z3114 116),(R (R Z5725 u42 42) u106 106)⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z7239,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,Z2240,(R u127 Z3291 127),Z6027⟩,⟨Z1086,Z2505,Z3703,Z6219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6286 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1167,(R u116 (R u113 Z2571 113) 116),Z3814⟩,⟨⟨(R u1 Z414 1),Z6627,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1542,(R u113 Z2956 113),(R (R (R (R Z5424 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z669,Z6884,Z669,Z669⟩,Z2009,Z3198,(R (R Z5838 u42 42) u106 106)⟩,⟨⟨Z936,Z7286,Z936,Z936⟩,Z2340,Z3412,Z6082⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6423,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1260 u17 17) u26 26),(R u116 (R u84 Z2686 84) 116),Z3868⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z6671,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,Z1629,(R (R Z3017 u90 90) u106 106),(R (R Z5520 u26 26) u90 90)⟩,⟨⟨Z717,Z6975,Z717,Z717⟩,Z2064,(R u63 Z3235 63),Z5935⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z7634,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u102 Z2383 102),Z3525,Z6135⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6510,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u76 Z1430 76),(R Z2777 u38 38),Z5134⟩,⟨⟨(R u76 Z595 76),(R Z6729 u118 118),(R u76 Z595 76),(R u76 Z595 76)⟩,(R u36 (R u34 Z1819 34) 36),Z3071,(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R u79 Z749 79),(R Z7051 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2189,(R u127 Z3260 127),Z6002⟩,⟨⟨(R Z1070 u81 81),(R Z7780 u118 118),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2476,Z3642,Z6198⟩⟩,⟨⟨⟨Z290,Z6587,Z290,Z290⟩,Z1499,(R u24 Z2875 24),(R (R (R (R Z5333 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R u76 Z615 76),Z6822,(R u76 Z615 76),(R u76 Z615 76)⟩,Z1911,(R u63 Z3128 63),(R (R Z5734 u42 42) u106 106)⟩,⟨⟨(R u79 Z787 79),Z7243,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u36 Z2250 36),(R u127 Z3295 127),Z6034⟩,⟨(R u24 Z1090 24),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3742,(R Z6228 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6246,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1096,(R u113 Z2531 113),Z3758⟩,⟨⟨(R u15 Z320 15),Z6598,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1514,Z2912,(R (R Z5366 u42 42) u106 106)⟩,⟨⟨(R u15 Z631 15),Z6834,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u102 Z1965 102),(R u127 Z3154 127),Z5748⟩,⟨⟨Z864,Z7261,Z864,Z864⟩,(R u76 Z2287 76),(R u127 Z3300 127),Z6042⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6306,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R Z1179 u88 88),(R u116 (R u113 Z2621 113) 116),Z3830⟩,⟨⟨(R u65 Z440 65),Z6639,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1550,(R (R Z2988 u26 26) u42 42),Z5440⟩,⟨⟨Z695,Z6908,Z695,Z695⟩,Z2025,Z3213,(R (R Z5846 u42 42) u106 106)⟩,⟨⟨(R u84 Z949 84),Z7348,(R u84 Z949 84),(R u84 Z949 84)⟩,Z2347,Z3452,(R Z6095 u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6460,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1285 u81 81) u90 90),(R u49 Z2706 49),Z3880⟩,⟨⟨(R u15 Z531 15),Z6686,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1657 u88 88),(R u63 Z3037 63),(R (R Z5534 u26 26) u90 90)⟩,⟨⟨Z722,(R Z6990 u118 118),Z722,Z722⟩,(R (R Z2108 u33 33) u42 42),(R u127 Z3248 127),Z5963⟩,⟨⟨(R Z1046 u17 17),Z7662,(R Z1046 u17 17),(R Z1046 u17 17)⟩,(R u102 Z2394 102),Z3593,Z6150⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6531,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1452,(R u127 Z2834 127),(R (R Z5176 u42 42) u106 106)⟩,⟨⟨(R u76 Z603 76),Z6755,(R u76 Z603 76),(R u76 Z603 76)⟩,(R u36 (R u34 Z1833 34) 36),Z3100,(R (R Z5585 u26 26) u90 90)⟩,⟨⟨(R u79 Z754 79),Z7197,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2223,(R u63 Z3266 63),Z6011⟩,⟨Z1076,Z2492,Z3665,Z6204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6267,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1119,(R u49 Z2546 49),Z3762⟩,⟨⟨(R u79 Z344 79),Z6607,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1528,(R u113 Z2940 113),Z5372⟩,⟨⟨(R u79 Z647 79),(R Z6854 u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R u127 Z3165 127),(R (R Z5819 u42 42) u106 106)⟩,⟨⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R Z7270 u118 118),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,Z2318,Z3324,Z6067⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6330,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u24 (R u8 Z1185 8) 24),(R u113 Z2632 113),Z3854⟩,⟨⟨(R u65 Z449 65),Z6652,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u63 (R u15 Z1569 15) 63),Z2992,(R (R Z5490 u42 42) u106 106)⟩,⟨⟨Z708,Z6916,Z708,Z708⟩,Z2030,Z3222,(R (R Z5852 u42 42) u106 106)⟩,⟨⟨(R u84 Z998 84),Z7430,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2358,Z3491,Z6102⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z6474,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,Z1388,(R u113 Z2739 113),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6699,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z1791 u33 33),(R u127 Z3051 127),(R (R Z5539 u26 26) u90 90)⟩,⟨⟨(R u79 Z742 79),(R Z7020 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2125,(R u127 Z3252 127),Z5982⟩,⟨⟨Z1053,Z7700,Z1053,Z1053⟩,(R u63 (R u15 Z2417 15) 63),Z3619,Z6167⟩⟩,⟨⟨⟨Z247,Z6575,Z247,Z247⟩,Z1480,(R u127 Z2846 127),Z5316⟩,⟨⟨(R u76 Z607 76),(R Z6762 u118 118),(R u76 Z607 76),(R u76 Z607 76)⟩,(R (R Z1894 u33 33) u38 38),Z3109,Z5659⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z7229,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,Z2236,(R u63 Z3271 63),(R Z6022 u118 118)⟩,⟨(R u24 Z1080 24),Z2501,Z3697,Z6214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6275,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1128 u88 88) u118 118),(R u49 Z2550 49),Z3774⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z6616,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,Z1536,(R u113 Z2952 113),(R (R Z5418 u26 26) u90 90)⟩,⟨⟨(R u79 Z658 79),Z6874,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2004,Z3194,Z5825⟩,⟨⟨(R (R Z915 u81 81) u90 90),Z7277,(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,Z2329,Z3376,Z6075⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6346,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u24 (R u8 Z1198 8) 24),(R u116 (R u84 Z2680 84) 116),Z3862⟩,⟨⟨Z459,Z6659,Z459,Z459⟩,(R u127 (R u79 Z1599 79) 127),(R (R Z3014 u90 90) u106 106),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨Z714,Z6939,Z714,Z714⟩,(R u8 Z2050 8),(R Z3227 u118 118),Z5863⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z7472 u118 118),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u102 Z2376 102),Z3500,Z6110⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6499,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1401,(R Z2750 u118 118),(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R u79 Z557 79),Z6719,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1813 u97 97) u100 100),(R u127 Z3062 127),(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R u79 Z746 79),Z7042,(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2133 u97 97) u106 106),(R u127 Z3256 127),Z5995⟩,⟨⟨Z1063,(R Z7721 u118 118),Z1063,Z1063⟩,(R u127 (R u79 Z2443 79) 127),Z3637,Z6182⟩⟩,⟨⟨⟨Z281,Z6582,Z281,Z281⟩,Z1495,(R u127 Z2852 127),Z5326⟩,⟨⟨(R u76 Z612 76),Z6782,(R u76 Z612 76),(R u76 Z612 76)⟩,(R u102 Z1900 102),(R u116 Z3115 116),Z5726⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z7240,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,Z2241,(R u127 Z3292 127),Z6028⟩,⟨(R u24 Z1087 24),(R u49 Z2509 49),Z3706,Z6220⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z6287 u118 118),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,Z1168,(R u113 Z2576 113),Z3816⟩,⟨⟨(R u1 Z415 1),Z6631,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1546,(R u113 Z2958 113),(R (R Z5427 u26 26) u90 90)⟩,⟨⟨Z671,Z6894,Z671,Z671⟩,Z2010,Z3200,(R (R Z5839 u42 42) u106 106)⟩,⟨⟨Z937,(R Z7288 u118 118),Z937,Z937⟩,Z2341,Z3417,Z6083⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6424,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1273,(R u116 (R u84 Z2688 84) 116),Z3874⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z6674,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R Z1653 u88 88),Z3018,(R (R Z5521 u26 26) u90 90)⟩,⟨⟨Z718,Z6977,Z718,Z718⟩,(R u102 Z2070 102),(R u63 Z3239 63),Z5954⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z7636,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2384,Z3553,Z6139⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6514,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u84 (R u76 Z1437 76) 84),(R Z2778 u38 38),(R (R Z5141 u42 42) u106 106)⟩,⟨⟨(R u76 Z599 76),Z6731,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u36 (R u34 Z1820 34) 36),Z3087,(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R u79 Z750 79),Z7121,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2214,(R u127 Z3261 127),Z6003⟩,⟨⟨(R Z1071 u81 81),(R Z7789 u118 118),(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2477,Z3644,Z6199⟩⟩,⟨⟨⟨(R u102 Z291 102),Z6588,(R u102 Z291 102),(R u102 Z291 102)⟩,Z1500,(R Z2880 u52 52),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R u76 Z616 76),Z6824,(R u76 Z616 76),(R u76 Z616 76)⟩,(R Z1923 u97 97),(R u63 Z3140 63),(R (R Z5736 u42 42) u106 106)⟩,⟨⟨(R u79 Z788 79),Z7244,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u36 Z2259 36),(R u127 Z3296 127),Z6035⟩,⟨(R u24 Z1091 24),(R u113 Z2525 113),Z3745,Z6230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6250,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1107,(R u113 Z2534 113),Z3759⟩,⟨⟨(R u79 Z340 79),Z6599,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1515,(R u49 Z2920 49),Z5369⟩,⟨⟨(R u15 Z634 15),(R Z6837 u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R u127 Z3162 127),Z5749⟩,⟨⟨(R (R (R Z885 u17 17) u20 20) u26 26),(R Z7263 u118 118),(R (R (R Z885 u17 17) u20 20) u26 26),(R (R (R Z885 u17 17) u20 20) u26 26)⟩,(R (R Z2289 u100 100) u106 106),Z3317,Z6054⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z6315,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,(R Z1180 u88 88),(R u116 (R u113 Z2622 113) 116),Z3847⟩,⟨⟨(R u65 Z441 65),Z6640,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1552 u90 90),(R (R Z2989 u26 26) u42 42),(R (R Z5457 u42 42) u106 106)⟩,⟨⟨Z702,Z6910,Z702,Z702⟩,Z2027,Z3215,(R (R Z5847 u42 42) u106 106)⟩,⟨⟨(R u84 Z950 84),(R Z7351 u118 118),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2348,Z3456,(R Z6096 u118 118)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6462,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1286 u81 81) u90 90),(R u49 Z2707 49),Z3881⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6687,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R u127 Z3045 127),(R (R (R (R Z5535 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z723,Z7004,Z723,Z723⟩,(R Z2109 u33 33),(R u127 Z3249 127),Z5964⟩,⟨⟨(R Z1048 u17 17),Z7668,(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R Z2397 u106 106),Z3596,Z6151⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6570,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1470,(R u127 Z2837 127),(R (R Z5177 u42 42) u106 106)⟩,⟨⟨(R u76 Z604 76),Z6757,(R u76 Z604 76),(R u76 Z604 76)⟩,(R (R u36 Z1843 36) u52 52),(R u116 Z3105 116),Z5605⟩,⟨⟨(R u79 Z755 79),(R Z7200 u118 118),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2224,(R u63 Z3267 63),Z6012⟩,⟨(R u24 Z1077 24),Z2496,Z3666,Z6207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6268,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1124 u88 88) u118 118),(R u49 (R u34 Z2547 34) 49),Z3763⟩,⟨⟨(R u79 Z346 79),Z6610,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1529,(R u113 Z2943 113),Z5393⟩,⟨⟨(R u79 Z648 79),Z6864,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R u127 Z3166 127),(R (R Z5820 u42 42) u106 106)⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z7271,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,Z2326,Z3326,Z6068⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6334,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u24 (R u8 Z1190 8) 24),(R u113 Z2634 113),Z3858⟩,⟨⟨(R u65 Z450 65),Z6654,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u127 (R u79 Z1589 79) 127),Z3002,(R (R Z5492 u42 42) u106 106)⟩,⟨⟨Z709,Z6925,Z709,Z709⟩,(R u36 (R u8 Z2037 8) 36),(R Z3224 u118 118),Z5853⟩,⟨⟨(R u84 Z999 84),Z7433,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2364,Z3493,Z6103⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z6476,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,Z1390,(R u113 Z2743 113),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨(R u79 Z551 79),(R Z6710 u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1808,(R u127 Z3056 127),(R (R Z5540 u26 26) u90 90)⟩,⟨⟨(R u79 Z743 79),Z7021,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2128,(R u127 Z3253 127),Z5984⟩,⟨⟨Z1057,(R Z7703 u118 118),Z1057,Z1057⟩,(R u63 (R u15 Z2420 15) 63),Z3620,Z6170⟩⟩,⟨⟨⟨(R u8 Z258 8),Z6576,(R u8 Z258 8),(R u8 Z258 8)⟩,Z1481,(R u127 Z2847 127),Z5323⟩,⟨⟨(R u76 Z609 76),Z6763,(R u76 Z609 76),(R u76 Z609 76)⟩,(R (R Z1896 u33 33) u38 38),(R u116 Z3111 116),Z5698⟩,⟨⟨(R u15 Z761 15),Z7233,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2237,(R u63 Z3272 63),(R Z6023 u118 118)⟩,⟨Z1083,Z2503,Z3699,Z6215⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6278,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1129,(R u49 (R u34 Z2551 34) 49),Z3810⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z6623 u118 118),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,Z1540,(R u113 Z2953 113),(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R u79 Z659 79),(R Z6876 u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2006,Z3195,Z5828⟩,⟨⟨Z917,(R Z7281 u118 118),Z917,Z917⟩,Z2338,Z3378,Z6078⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6347,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u24 (R u8 Z1202 8) 24),(R u116 (R u84 Z2682 84) 116),Z3864⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z6666 u118 118),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,Z1606,(R (R Z3015 u90 90) u106 106),(R (R (R (R Z5514 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z715,(R Z6944 u118 118),Z715,Z715⟩,(R u102 Z2058 102),(R Z3228 u118 118),Z5864⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z7581,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2377,Z3517,Z6122⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6503,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u84 Z1425 84),Z2764,(R (R Z5111 u26 26) u90 90)⟩,⟨⟨(R u76 Z593 76),Z6720,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1814 u97 97) u100 100),(R u127 Z3063 127),(R (R (R (R Z5568 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨(R u79 Z747 79),Z7046,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2134 u97 97) u106 106),(R u127 Z3257 127),Z5996⟩,⟨⟨Z1064,(R Z7725 u118 118),Z1064,Z1064⟩,(R u127 (R u79 Z2446 79) 127),Z3639,Z6186⟩⟩,⟨⟨⟨(R u102 Z282 102),Z6583,(R u102 Z282 102),(R u102 Z282 102)⟩,Z1496,Z2855,(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R u76 Z613 76),Z6818,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u102 Z1901 102),(R u116 Z3117 116),Z5728⟩,⟨⟨(R u15 Z768 15),Z7241,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2242,(R u127 Z3293 127),Z6030⟩,⟨(R u24 Z1088 24),(R u49 Z2510 49),Z3719,(R Z6226 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6290,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1171,(R u49 Z2607 49),Z3817⟩,⟨⟨(R u1 Z426 1),Z6632,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1547 u90 90),Z2961,(R (R Z5428 u26 26) u90 90)⟩,⟨⟨Z688,(R Z6899 u118 118),Z688,Z688⟩,Z2015,Z3201,(R (R Z5841 u42 42) u106 106)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z7292 u118 118),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,Z2342,Z3418,Z6087⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6428,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1280,(R u116 (R u84 Z2691 84) 116),Z3875⟩,⟨⟨(R u76 Z486 76),Z6675,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1654 u88 88),(R u63 Z3019 63),(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106)⟩,⟨⟨Z719,(R Z6980 u118 118),Z719,Z719⟩,(R (R Z2081 u72 72) u100 100),(R u63 Z3242 63),Z5955⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z7638,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u102 Z2388 102),Z3555,Z6143⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6515,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u76 Z1439 76),(R Z2779 u38 38),Z5144⟩,⟨⟨(R u76 Z600 76),Z6741,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u36 (R u34 Z1822 34) 36),(R Z3092 u52 52),(R (R Z5573 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z7126 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2217,(R u127 Z3263 127),Z6007⟩,⟨⟨(R Z1072 u81 81),(R Z7832 u118 118),(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2478,Z3645,Z6200⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z6594 u118 118),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1503,(R u116 Z2891 116),(R (R Z5336 u26 26) u90 90)⟩,⟨⟨(R u76 Z617 76),(R Z6827 u118 118),(R u76 Z617 76),(R u76 Z617 76)⟩,(R u102 Z1952 102),(R u127 Z3151 127),(R (R Z5737 u42 42) u106 106)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z7246 u118 118),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2274,(R u127 Z3297 127),Z6036⟩,⟨(R u24 Z1092 24),(R u113 Z2526 113),Z3746,Z6231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17116 ok17116)
