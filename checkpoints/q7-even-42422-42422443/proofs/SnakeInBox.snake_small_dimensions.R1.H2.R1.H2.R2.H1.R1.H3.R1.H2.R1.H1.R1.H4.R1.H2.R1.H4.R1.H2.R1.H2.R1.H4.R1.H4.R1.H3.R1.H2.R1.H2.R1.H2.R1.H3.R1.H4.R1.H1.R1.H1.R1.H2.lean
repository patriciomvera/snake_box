import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s37178 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 111063291478076) (lf 90117)) (node (lf 1826967) (lf 963877535526600768) (lf 1826967) (lf 1826967)) (node (lf 43435743043599) (lf 8855301938875533361192) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177963) (lf 122609640030264) (lf 16175177963) (lf 16175177963))) (node (node (lf 756683911430455428) (lf 3490127) (lf 118760409694264) (lf 756683911430455428)) (node (lf 1053944579064422538) (lf 7084333429808762830864) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119311307415701) (lf 7084387489496965791790) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936103172250681444) (lf 6567806576947399835656) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956873) (lf 3441023) (lf 1062968273408983122) (lf 9731956873)) (node (lf 66524279136281) (lf 927841584031383576) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241820701) (lf 9298113881832055013440) (lf 6241820701) (lf 6241820701)) (node (lf 8389615707) (lf 91268860657676) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 878307491728326696) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 8043600157037493141532) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1004410478975811604) (lf 16577798375) (lf 16577798375)) (node (lf 2056431) (lf 11140530214) (lf 2056431) (lf 2056431)))) (node (node (node (lf 873778601320824964) (lf 3391789) (lf 14497136710) (lf 873778601320824964)) (node (lf 12953329821) (lf 1117009268907638868) (lf 12953329821) (lf 12953329821)) (node (lf 47834460741651) (lf 819750793317302316) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194343) (lf 1004423676336767044) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3375457) (lf 1098999263142838328) (lf 13624369291)) (node (lf 131403384971431) (lf 9298023783451228373008) (lf 131403384971431) (lf 131403384971431)) (node (lf 1540295949585793046) (lf 9150539919346505515054) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712114389) (lf 129751499767816) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013756563) (lf 864770297587589136) (lf 12013756563) (lf 12013756563)) (node (lf 7010609527555859234970) (lf 1080969471201902616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 23623368796) (lf 9150666041026793046100) (lf 23623368796) (lf 23623368796)) (node (lf 68727732084845) (lf 7748515293456293724172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 105557613084716) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 7822347314543632957468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258153) (lf 122610043371558) (lf 7047258153) (lf 7047258153)) (node (lf 8658034753) (lf 108863060230186) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 14765719644) (lf 13221666949)) (node (lf 96218610196615) (lf 79167790186512) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206034056162730178) (lf 927843783054671916) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1657395039200706664) (lf 129757339123820) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10537246859) (lf 3244397) (lf 1044953873423073340) (lf 10537246859)) (node (lf 102816619585683) (lf 1080949679992307736) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564376788) (lf 9150512902146787754038) (lf 14564376788) (lf 14564376788)) (node (lf 16712130775) (lf 1062924286098341896) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 107214866432024) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 756690502258327580) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 14966390792) (lf 1892547) (lf 1892547)) (node (lf 139105067245757) (lf 14496727060) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88521223348365) (lf 837765192699297838) (lf 88521223348365) (lf 88521223348365)) (node (lf 50033081278475) (lf 9298275991627431346204) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117020816129425576) (lf 1826872) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3285391) (lf 7305793452179133595690) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 972892980178993202) (lf 13356032135)) (node (lf 15637749927) (lf 7084306408210998558736) (lf 15637749927) (lf 15637749927)) (node (lf 12544308438262509879316) (lf 981901273039798316) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7718199347) (lf 9002641686692668473352) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 3252619) (lf 1098997069488488516) (lf 9731956871)) (node (lf 65424767508519) (lf 105557411594264) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407855819) (lf 9298113878533520130106) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710125199416) (lf 8117477194329896861704) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838921751) (lf 878307490923020316) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 954848888547016732) (lf 1564859) (lf 1564859)) (node (lf 1908965) (lf 1004384090159480844) (lf 1908965) (lf 1908965)) (node (lf 9445872513899808129212) (lf 8707745989688981749780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270351) (lf 963877534855512118) (lf 270351) (lf 270351)) (node (lf 14832722117) (lf 9150368779262130241576) (lf 14832722117) (lf 14832722117)) (node (lf 16846250187) (lf 15570821224) (lf 16846250187) (lf 16846250187)) (node (lf 3490065) (lf 120958225186866) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 127555966140476) (lf 286739)) (node (lf 1318945) (lf 1080971125838446656) (lf 1318945) (lf 1318945)) (node (lf 13893198023) (lf 9150512894450206359592) (lf 13893198023) (lf 13893198023)) (node (lf 16980517101) (lf 129757338239032) (lf 16980517101) (lf 16980517101))) (node (node (lf 1138699) (lf 3293523) (lf 118760543928376) (lf 1138699)) (node (lf 59927477723149) (lf 7822239221555506102288) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470204565) (lf 9150422825756193669166) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250566740) (lf 8560054936911655288840) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10805715081) (lf 107212852977692) (lf 8707908153360427843666) (lf 10805715081)) (node (lf 66524279021593) (lf 1116992771199516696) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766869) (lf 9298140903429819285568) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255135803) (lf 103363488743436) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127819) (lf 981891932425502760) (lf 6107127819) (lf 6107127819)) (node (lf 1663171) (lf 7084387479601361141788) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 122610043224084) (lf 16040911015) (lf 16040911015)) (node (lf 2023647) (lf 111061815083046) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 134153707094086) (lf 4630585349)) (node (lf 352291) (lf 1117010368419266646) (lf 352291) (lf 352291)) (node (lf 63228026183699) (lf 954858784151683116) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040943791) (lf 122610043633734) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 3490145) (lf 7748515319844572790844) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 9298140877041540218896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 9298276001523035996206) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 7305712368694143107080) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 954870333050617872) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 1117005965339246616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 23623368736) (lf 9150666042126304673878) (lf 23623368736) (lf 23623368736)) (node (lf 70926889558109) (lf 990910674673303564) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129237020685) (lf 116553870237740) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177349128326) (lf 7896161312436369653788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032745) (lf 12819185706) (lf 8121032745) (lf 8121032745)) (node (lf 17249050873) (lf 120957688315946) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 127558113624156) (lf 2617319431)) (node (lf 100617059360903) (lf 1080943082922508304) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 1135009369000722476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419347177) (lf 1099008066416705644) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537246853) (lf 3285391) (lf 7453376426261984362564) (lf 10537246853)) (node (lf 12685041813) (lf 819747494782369816) (lf 12685041813) (lf 12685041813)) (node (lf 16644776148) (lf 9298122883533751631926) (lf 16644776148) (lf 16644776148)) (node (lf 16577781975) (lf 972880882732335112) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 117660831105048) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091067) (lf 7084306414808068325404) (lf 16980091067) (lf 16980091067)) (node (lf 1089999768121016514) (lf 860290892048072712) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 141304224719085) (lf 134150351650836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719763613) (lf 954870335063883822) (lf 121508719763613) (lf 121508719763613)) (node (lf 14698537163) (lf 864783491727196200) (lf 14698537163) (lf 14698537163)) (node (lf 7449976939) (lf 13154902084) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 8560235099588448108586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924423) (lf 3293509) (lf 1044953872751984690) (lf 1140924423)) (node (lf 1400875) (lf 9297915697060171284496) (lf 1400875) (lf 1400875)) (node (lf 134704738771155) (lf 1080981565829988396) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 7231790284410349322248) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 3506553) (lf 9003056050843736145988) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 131948911886360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 9298239979323086733370) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 8117513223126915891208) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 14429642887) (lf 14429642887)) (node (lf 35738222010401) (lf 1116978477548273692) (lf 35738222010401) (lf 35738222010401)) (node (lf 2007269) (lf 1004400582834143244) (lf 2007269) (lf 2007269)) (node (lf 1056887) (lf 972892978165727252) (lf 1056887) (lf 1056887))) (node (node (lf 516111) (lf 1135014320695902262) (lf 516111) (lf 516111)) (node (lf 1810629) (lf 7822239234749645635624) (lf 1810629) (lf 1810629)) (node (lf 1941613) (lf 122607492333618) (lf 1941613) (lf 1941613)) (node (lf 3227925) (lf 12616958008) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 111063828348996) (lf 1204357)) (node (lf 270365) (lf 963883583041880142) (lf 270365) (lf 270365)) (node (lf 8781650092016033906830) (lf 9298113868637915480104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 1004423675799896124) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885804043) (lf 3359063) (lf 1062960569982206008) (lf 2885804043)) (node (lf 1433647) (lf 8855274904083629555728) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 8855301942174068244526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 103363220307976) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 878287698908119056) (lf 1098999269853921372) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 981886979388424216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 8855392031758801862734) (lf 16980353237) (lf 16980353237)) (node (lf 16980598971) (lf 115458116829196) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 1135014319756378152) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 9150422815860589019164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 1099000914557960212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445859000902036996286) (lf 129753513033766) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 127556905664586) (lf 9463472261)) (node (lf 15302197380) (lf 1117012567442522202) (lf 15302197380) (lf 15302197380)) (node (lf 102158438020455122562727954) (lf 837769590141796396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 122610043666506) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957888517) (lf 3195235) (lf 8707746011679214305340) (lf 24740957888517)) (node (lf 63225878470707) (lf 783712100156669976) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 9150422830154240180278) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 8560090965708674318344) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 1135014318145765392) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311931) (lf 1117009263874179096) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 14967046207) (lf 942187) (lf 942187)) (node (lf 68726792364093) (lf 8117333085738890510356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 131948911886371) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294601) (lf 9298113862040845713436) (lf 4765294601) (lf 4765294601)) (node (lf 136904835915945) (lf 945860936517435434) (lf 136904835915945) (lf 136904835915945)) (node (lf 17249018049) (lf 7231925411090868355114) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 134155988795496) (lf 9597689991)) (node (lf 1035927981128999046) (lf 702640709660016656) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132995624981) (lf 981890277923356716) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 76974940848136) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973575) (lf 3506545) (lf 9002902928456405270596) (lf 1140973575)) (node (lf 16443138197) (lf 954855485616750616) (lf 16443138197) (lf 16443138197)) (node (lf 67626072694859) (lf 9298276005921082507318) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 9002857859474782650376) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 136352529055768) (lf 1237015) (lf 1237015)) (node (lf 139101174472861) (lf 8855193845887406506012) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258181) (lf 1004413776705437704) (lf 7047258181) (lf 7047258181)) (node (lf 141304224653501) (lf 7305757411287486660628) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6936696433977169445004) (lf 1080959575597277230) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698504331) (lf 981877083783659560) (lf 14698504331) (lf 14698504331)) (node (lf 8255266891) (lf 14966931530) (lf 8255266891) (lf 8255266891)) (node (lf 3326217) (lf 9003056036550084984874) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1677860873) (lf 3457353) (lf 891816085010481208) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 864770297587662864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330785941) (lf 1117012562409111596) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315699) (lf 8707529810309797806088) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 3375485) (lf 990910678565617734) (lf 1187857)) (node (lf 1107989974220161174) (lf 837765192095219736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 8043708263219759530048) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 1044953869933412360) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31337759301653) (lf 1116999920441557020) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705568800) (lf 7600842270470639566876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 1004411577950584844) (lf 7986815079) (lf 7986815079)) (node (lf 974959) (lf 1098997066267262996) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 963877535123947578) (lf 1319055) (lf 1319055)) (node (lf 1810573) (lf 7084387486198430908456) (lf 1810573) (lf 1810573)) (node (lf 68727060930605) (lf 122610043469874) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375385) (lf 14093533240) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 127556503011396) (lf 1597575)) (node (lf 4362346513) (lf 1135020368882270286) (lf 4362346513) (lf 4362346513)) (node (lf 1974417) (lf 9298140890235679752232) (lf 1974417) (lf 1974417)) (node (lf 7449960495) (lf 1004413780731969604) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476770955) (lf 3359067) (lf 127557845188664) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 7896071233846752313360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426781003847) (lf 9150512897748741242926) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028053) (lf 115457848393736) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403094675) (lf 107212047745040) (lf 9003056064037875679324) (lf 10403094675)) (node (lf 103916399583387) (lf 927847081589604376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135028616763703452) (lf 9298276019115222040654) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846250171) (lf 129751768203276) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 100059182366755) (lf 12550627467) (lf 12550627467)) (node (lf 5839118407) (lf 8043645193033766928412) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642341) (lf 1004410480183771174) (lf 66528037642341) (lf 66528037642341)) (node (lf 1056893) (lf 97867943788586) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 120960372670546) (lf 10000375941)) (node (lf 56628540137479) (lf 1135043453861691459) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605361361107) (lf 1080963973643681836) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323242088) (lf 1062972121699680338) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 8117477222917199183932) (lf 9887652997285959254020)) (node (lf 12282388627) (lf 927827290380009496) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 8043645207327418089526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 891787497708126216) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046451145187346) (lf 4496654360) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35738221912093) (lf 1135026961187029016) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 860280996443275272) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672121417788) (lf 107762072190996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86322065875085) (lf 136352529055788) (lf 86322065875085) (lf 86322065875085)) (node (lf 180326886850568) (lf 9150566931048665137180) (lf 180326886850568) (lf 180326886850568)) (node (lf 136905372803241) (lf 1044940128319766570) (lf 136905372803241) (lf 136905372803241)) (node (lf 3187075) (lf 909820588183715882) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 1062947375842525234) (lf 11208351879)) (node (lf 57728185999399) (lf 8855139796094808195088) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045637) (lf 954876376337989676) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896979) (lf 7305541231908302716936) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154239495) (lf 3228021) (lf 8707809066472044118084) (lf 3154239495)) (node (lf 2007189) (lf 1134999473395925016) (lf 2007189) (lf 2007189)) (node (lf 12765696388745191374874) (lf 9150449853951027707962) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872528070710259515496) (lf 9002893888271801679880) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 107212853051420) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 819740897712635932) (lf 516155) (lf 516155)) (node (lf 13134604257418583777348) (lf 1062954524547579912) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 139104664395965) (lf 8117414150532183326740) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414155484147122316) (lf 878304194132918326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663173) (lf 7084333443002902364200) (lf 1663173) (lf 1663173)) (node (lf 15906726091) (lf 1827032) (lf 15906726091) (lf 15906726091)) (node (lf 3293453) (lf 108863597101106) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 1098981670956531768) (lf 92918464454791)) (node (lf 102266259726474) (lf 1080943082922672144) (lf 102266259726474) (lf 102266259726474)) (node (lf 121510599237829) (lf 1135043453861691436) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727597867123) (lf 7748380183268449107976) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784716) (lf 3539325) (lf 9003002008747719229510) (lf 1224996691971784716)) (node (lf 35737953558553) (lf 1116988373152940056) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 7896161332227578953792) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315186392) (lf 9003056017858387312648) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10330428900450345598996) (lf 107213658357800) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 140750441922720) (lf 9297942725255005323292) (lf 140750441922720) (lf 140750441922720)) (node (lf 7986798663) (lf 860280997248581652) (lf 7986798663) (lf 7986798663)) (node (lf 2105583) (lf 7231889380094826070054) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 1135014320964337722) (lf 1269903) (lf 1269903)) (node (lf 15906611341) (lf 9150422822457658785832) (lf 15906611341) (lf 15906611341)) (node (lf 13429788193594314407980) (lf 122608163455032) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391773) (lf 15838576696) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 115461338054716) (lf 155653)) (node (lf 1564815) (lf 981890277923356707) (lf 1564815) (lf 1564815)) (node (lf 1504262753983479878) (lf 9150449844055423057960) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16980484331) (lf 14497079352) (lf 16980484331) (lf 16980484331))) (node (node (lf 92368171745412) (lf 3162451) (lf 990899676335603768) (lf 92368171745412)) (node (lf 33538124898317) (lf 7822203192758487072784) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704738771093) (lf 7822257252446690033710) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936103172250681428) (lf 7231889363602151653384) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 88520417976457) (lf 3506559) (lf 1098997070428012626) (lf 88520417976457)) (node (lf 35737953443865) (lf 954863182198259736) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 8855401031261475225664) (lf 8389369885) (lf 8389369885)) (node (lf 8389615675) (lf 93467883945996) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 927848736896958504) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 8855256896282189807644) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1004411578487455764) (lf 15638257863) (lf 15638257863)) (node (lf 2056415) (lf 103365233573926) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3457325) (lf 120959567364166) (lf 1089541)) (node (lf 12953329809) (lf 1135023667417153620) (lf 12953329809) (lf 12953329809)) (node (lf 63228026200147) (lf 837765192095219756) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194319) (lf 1062972120760156228) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3408225) (lf 1062977062656868408) (lf 13624500363)) (node (lf 131403384971407) (lf 8855391997673941401616) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 9298113871936450363438) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461525) (lf 134149546344456) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161240211) (lf 864770297789153296) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 1116998268757737496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 23623073824) (lf 9298239993616737894484) (lf 23623073824) (lf 23623073824)) (node (lf 68727732084829) (lf 8560172032700990390284) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15944730714125) (lf 107215269134380) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393151111) (lf 8043708243428550230044) (lf 118211393151111) (lf 118211393151111)) (node (lf 8121098345) (lf 1004423674323501094) (lf 8121098345) (lf 8121098345)) (node (lf 1056881) (lf 111062083518506) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1613957) (lf 3277113) (lf 15571026024) (lf 1613957)) (node (lf 127005338443943) (lf 819734300642705424) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043744303020015894674) (lf 954865381221548076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 134155385634932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 86321394720901) (lf 3260781) (lf 8560280145480326545468) (lf 86321394720901)) (node (lf 133603213598867) (lf 1116978477548142616) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006221012) (lf 8855392018564662329398) (lf 136354006221012) (lf 136354006221012)) (node (lf 16712130743) (lf 7231970428395444469768) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 107215269134360) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115557187741) (lf 6420223628153316507676) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 1004400582565707784) (lf 1990891) (lf 1990891)) (node (lf 139105067180253) (lf 120956211920916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914654638229) (lf 878304193596047406) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328519692063694914) (lf 783718697226567720) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465768) (lf 12819333180) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3293443) (lf 8560172049193664806954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 8117513246216660074546) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 7822176171160722800656) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308438262509764628) (lf 1080980466318344236) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896691) (lf 81372987424776) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 3375481) (lf 8707854102468317904964) (lf 11745239183)) (node (lf 65424633258023) (lf 113254932512792) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 8855419042361449857082) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 8707773004689676255240) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 927848736091652124) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 963856087935975452) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1004393985764278284) (lf 16443613413) (lf 16443613413)) (node (lf 9335178535360133824700) (lf 7748524305053594992660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 15906463941) (lf 9297942731852075089960) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 15839256684) (lf 16846250155) (lf 16846250155)) (node (lf 3522833) (lf 127555295051826) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 129754989428796) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 1116999922857476160) (lf 2214830105) (lf 2214830105)) (node (lf 16040714443) (lf 9298086847040151207976) (lf 16040714443) (lf 16040714443)) (node (lf 16980484325) (lf 134155384815672) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 3342675) (lf 990900775847247928) (lf 1006739467)) (node (lf 1351139265865949226) (lf 9150404794865009737744) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 9003002018649834406084) (lf 9297996778346138517550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028083) (lf 8707628889501600137224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720655664502898824) (lf 107214597963811) (lf 9003056058540317540434) (lf 720655664502898824)) (node (lf 11511308769138242404392) (lf 1135007169977434136) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 121510733455517) (lf 9150666030031676768320) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599027) (lf 107761535320076) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 1080956277062172707) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 7600896313666168111132) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 990873288056496148) (lf 16577781959) (lf 16577781959)) (node (lf 2023615) (lf 14496874534) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 115462277578826) (lf 1409392645)) (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 1080959575597105196) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 1004423676470984774) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559941) (lf 3514795) (lf 972885284268572732) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 9298239956233342550032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 7084387493895012302902) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513108) (lf 7748434226463977652232) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944596496403) (lf 981891930814890000) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548349) (lf 1135020364117164056) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 9298239996915272777818) (lf 876645) (lf 876645)) (node (lf 68727329366109) (lf 91269397528596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 116561319460908) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575395639430) (lf 8043735265026314502172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 105014769418282) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 17249050865) (lf 127554758180906) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 129757136912476) (lf 4764803079)) (node (lf 819750800968704134) (lf 1116971880478343184) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1744981) (lf 927847081589604396) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 5460866824533992112136) (lf 16175177961) (lf 16175177961))) (node (node (lf 702640716170477700) (lf 3375473) (lf 7748524331441874059332) (lf 702640716170477700)) (node (lf 16443220147) (lf 837761893560287256) (lf 16443220147) (lf 16443220147)) (node (lf 1794139) (lf 9298140897932261146678) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 8117414143935113560072) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 119859854393368) (lf 14295474325) (lf 14295474325)) (node (lf 139100906021021) (lf 7600815248872875294748) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 1004406080123928584) (lf 1876069) (lf 1876069)) (node (lf 141304224719069) (lf 8117369114535909539860) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386137229) (lf 963877534318641198) (lf 103914386137229) (lf 103914386137229)) (node (lf 15772278987) (lf 927833887449907240) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 14966882372) (lf 7315742795) (lf 7315742795)) (node (lf 3178761) (lf 990910676686569514) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1677795335) (lf 3342661) (lf 8560280139982768406578) (lf 1677795335)) (node (lf 32438747504683) (lf 783705503087034384) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307530389) (lf 1117010363385823276) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 7748299118475156291592) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 3539321) (lf 9003074065242245660740) (lf 11745222791)) (node (lf 135801968418983) (lf 136347495268376) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 9298276008120105762874) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283609) (lf 8707809033486695284744) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 1134992876326191132) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876165) (lf 122604942196748) (lf 1876165) (lf 1876165)) (node (lf 1056879) (lf 8117513229723985657876) (lf 1056879) (lf 1056879))) (node (node (lf 10551816850932691550222) (lf 878307492936286266) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1941701) (lf 8855256902879259574312) (lf 1941701) (lf 1941701)) (node (lf 68727060930667) (lf 1004406082942500914) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277077) (lf 13153894456) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 115461874925636) (lf 1597573)) (node (lf 2214797329) (lf 981897981551394894) (lf 2214797329) (lf 2214797329)) (node (lf 1974479) (lf 8855401018067335692328) (lf 1974479) (lf 1974479)) (node (lf 7584211047) (lf 1062972120223285308) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3408215) (lf 1098989367538040888) (lf 5033517067)) (node (lf 25841409253391) (lf 9297996761853464100880) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 9150449847353957941294) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549875) (lf 107761266884616) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570207763) (lf 878294295977984016) (lf 1062977069904658536) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 1080966172666970136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 9298140911126400680014) (lf 14832803997) (lf 14832803997)) (node (lf 16846315739) (lf 14496661516) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 95660598984739) (lf 14698127515) (lf 14698127515)) (node (lf 14295801989) (lf 9297996768450533867548) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 12819152934) (lf 1908841) (lf 1908841)) (node (lf 2105473) (lf 134151559610406) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 129755928952906) (lf 10000343173)) (node (lf 1368103) (lf 1135026965952036954) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 864791188308672556) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 1004423676739420234) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 3228003) (lf 9002893916859104002108) (lf 9887580933094851559428)) (node (lf 11289920813158002606098) (lf 819740897712504856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571270) (lf 9297996782744185028662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 8707664918298619166728) (lf 8121147479) (lf 8121147479))) (node (node (lf 46730922074117) (lf 107212852920344) (lf 46730922074117) (lf 46730922074117)) (node (lf 33539064438813) (lf 1135023662652096536) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 1004379691844468744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672658419804) (lf 97866467393556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280076) (lf 131954482479148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047012361) (lf 8043744272225569259548) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803301) (lf 1004418177033715754) (lf 136905372803301) (lf 136905372803301)) (node (lf 17248952513) (lf 7305712387385840779306) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 134156257230956) (lf 10134560903)) (node (lf 1035927981531652230) (lf 7084252365015470014480) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327135158341) (lf 1080969471201902636) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 6567671468958578475016) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 3539313) (lf 8117477227315245695044) (lf 3154255887)) (node (lf 1548437) (lf 981877083783626776) (lf 1548437) (lf 1548437)) (node (lf 50033349713947) (lf 7600923351756606799930) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440393785) (lf 7748515291257270468616) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1677910035) (lf 138546787147800) (lf 1677910035) (lf 1677910035)) (node (lf 16980091037) (lf 9150341751067296202780) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 1004418174752014344) (lf 7852630117) (lf 7852630117)) (node (lf 141304224522429) (lf 7453331363877431509012) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117288054694580748428) (lf 1080971124630487086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772246155) (lf 1080956277062205480) (lf 15772246155) (lf 15772246155)) (node (lf 7181262891) (lf 14094426194) (lf 7181262891) (lf 7181262891)) (node (lf 3178765) (lf 11945836594) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2751602697) (lf 3162443) (lf 118759872757816) (lf 2751602697)) (node (lf 90068884532266470469812234) (lf 954842291477250064) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319301) (lf 1135026961187029036) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 6272640657369000624136) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 3391869) (lf 1044953874094161990) (lf 9346855575561)) (node (lf 1107989974220062870) (lf 864786790262095896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869909) (lf 8855365002464456196160) (lf 6241869909) (lf 6241869909)) (node (lf 1153058410315284712) (lf 1062968268442927112) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31338296188949) (lf 1135014318951071772) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115624304800) (lf 7822203199355556839452) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274567) (lf 122610043158540) (lf 7047274567) (lf 7047274567)) (node (lf 14093889000144529899582) (lf 8707854076080038838292) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1564833) (lf 981891933633462330) (lf 1564833) (lf 1564833)) (node (lf 1941645) (lf 7600896320263237877800) (lf 1941645) (lf 1941645)) (node (lf 68726792429613) (lf 1004423675128807474) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424537) (lf 1769528) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 129755526299716) (lf 1204363)) (node (lf 270353) (lf 963886881576763476) (lf 270353) (lf 270353)) (node (lf 16107815056) (lf 9150666016837537234984) (lf 16107815056) (lf 16107815056)) (node (lf 7449927727) (lf 1004418178778546244) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 3391835) (lf 129756868476984) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 8043645186436697161744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 9298086850338686091310) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582645) (lf 14496628744) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 878297594512916496) (lf 9003074085033454960744) (lf 14161191059)) (node (lf 138001394393259) (lf 954868679756480536) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 8855419056655101018196) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 134149814779916) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 100060054863916) (lf 14698111115) (lf 14698111115)) (node (lf 6912860231) (lf 8855301932278463594524) (lf 6912860231) (lf 6912860231)) (node (lf 7584161893) (lf 1004411579695415334) (lf 7584161893) (lf 7584161893)) (node (lf 8658067521) (lf 11408965674) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1155205) (lf 3326259) (lf 127557442535506) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 1135043458626453624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133604958691475) (lf 1116992771199516716) (lf 133604958691475) (lf 133604958691475)) (node (lf 1657386792662171752) (lf 1099000918718709842) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997286160605188) (lf 3424613) (lf 8117513251714218213436) (lf 9887652997286160605188)) (node (lf 16308953267) (lf 954848888546885656) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 8855301946572114755638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 118756383064072) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 13086588952) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311917) (lf 1117024657037197336) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 1004396184519131144) (lf 1876163) (lf 1876163)) (node (lf 114852675792886373586534460) (lf 108861583835156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186389) (lf 138551552344108) (lf 103914386186389) (lf 103914386186389)) (node (lf 180326886834184) (lf 9298140883638609985564) (lf 180326886834184) (lf 180326886834184)) (node (lf 1117024664621465828) (lf 1099000916034355242) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3219847) (lf 990885382684344362) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 8560172053591711318066) (lf 13355835527)) (node (lf 57727112241161) (lf 9297861653864642740240) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995510293) (lf 1117005965339246636) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896947) (lf 8117197971152999383048) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723143) (lf 3277173) (lf 990910678431400004) (lf 5301723143)) (node (lf 134153036513428) (lf 95660598984728) (lf 134153036513428) (lf 134153036513428)) (node (lf 12765696388745191309338) (lf 9298023806540972556346) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 13872528070710259515448) (lf 972886380290555912) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691175955) (lf 878297595318222876) (lf 3691175955) (lf 3691175955)) (node (lf 516151) (lf 837755296490553372) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 1062972116733624328) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131228) (lf 7748515297854340235284) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414157133615890572) (lf 878307492667850806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1810635) (lf 7600842277067709333544) (lf 1810635) (lf 1810635)) (node (lf 15906726059) (lf 14765514844) (lf 15906726059) (lf 15906726059)) (node (lf 3326221) (lf 111062620389426) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92918464454789) (lf 3359055) (lf 891820483057057848) (lf 92918464454789)) (node (lf 128655344124075) (lf 1116971880478507024) (lf 128655344124075) (lf 128655344124075)) (node (lf 134705007239381) (lf 7084369475098456277038) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727597867093) (lf 972868788104249352) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 9003056051943247773766) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 1135002771930857496) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 8043735284817523802176) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410180968664) (lf 9003074032256896827400) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10330428896601853558792) (lf 878297596123529256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 6863008536317934354460) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 12819005460) (lf 7986798631) (lf 7986798631)) (node (lf 2105567) (lf 7305676356389798494246) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 927848738507571264) (lf 1564827) (lf 1564827)) (node (lf 1062970471896088716) (lf 9297996775047603634216) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13429788191944845590572) (lf 122608700391480) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473693) (lf 16375513144) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 14497054780) (lf 155655)) (node (lf 1826959) (lf 981890277923381312) (lf 1826959) (lf 1826959)) (node (lf 1504262753983479822) (lf 9298023796645367906344) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104396091621) (lf 14967046200) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92368641532038) (lf 3227987) (lf 1044942872669356088) (lf 92368641532038)) (node (lf 59927477723179) (lf 8855220860888101011472) (lf 59927477723179) (lf 59927477723179)) (node (lf 134705007206597) (lf 8043618181331607306286) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724918087124272316500) (lf 7305676339897124077576) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731940489) (lf 3539327) (lf 8707854110164899299410) (lf 9731940489)) (node (lf 66524816023593) (lf 981884780365135896) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 9150548936441364922432) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332443) (lf 97865930522636) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107144219) (lf 954870334661230632) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 9150404801462079504412) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1004413777510744084) (lf 15638257831) (lf 15638257831)) (node (lf 2056383) (lf 107763280150566) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3522861) (lf 127556637229126) (lf 872488965)) (node (lf 105563922071696) (lf 981902379597906006) (lf 105563922071696) (lf 105563922071696)) (node (lf 63228026216531) (lf 864786790262095916) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194287) (lf 1099000917779185732) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 1099008059235991608) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 9298113855443775946768) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415315) (lf 9150666020136072118318) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549861) (lf 801715504221143048) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 878307490117713936) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029082) (lf 1135012667535654936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193522637176864) (lf 9298276022413756923988) (lf 193522637176864) (lf 193522637176864)) (node (lf 68727732019261) (lf 8117459182130410602508) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 33537051025429) (lf 113262784528428) (lf 33537051025429) (lf 33537051025429)) (node (lf 1035945575865442498) (lf 8855364982673246896156) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 1062972118746890278) (lf 66528037642281) (lf 66528037642281)) (node (lf 8657969217) (lf 115460130095146) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3359035) (lf 15839461484) (lf 1105927)) (node (lf 100616656707719) (lf 864770297587499024) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929188018558074372242) (lf 1080966172666970156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194349) (lf 1062972122370768988) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940485) (lf 3309933) (lf 8707908141265799938108) (lf 9731940485)) (node (lf 1089973376620322962) (lf 1134992876326060056) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136354006221012) (lf 9150539923744552026166) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577880279) (lf 7305757404690416893960) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 113262784528408) (lf 14295408787) (lf 14295408787)) (node (lf 139101174472891) (lf 6715371533333206204444) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925315) (lf 105012487716872) (lf 1925315) (lf 1925315)) (node (lf 139105067180221) (lf 127553281785876) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506840682645) (lf 878307492130979886) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328513094792527882) (lf 819747494782402600) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621449384) (lf 14966816828) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3318163) (lf 8560181056392919564330) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3227973) (lf 8560235103986494619698) (lf 1122313)) (node (lf 15637749897) (lf 8855193839290336739344) (lf 15637749897) (lf 15637749897)) (node (lf 121510599237843) (lf 1117009263874179116) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846332147) (lf 666607515399782408) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 3424633) (lf 9003002007648207601732) (lf 13892722831)) (node (lf 65424633258007) (lf 116553870049304) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855771) (lf 9298140900131284402234) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554777) (lf 9002920909869565952008) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642899) (lf 954848888546943004) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 981870486713892892) (lf 1564847) (lf 1564847)) (node (lf 1941733) (lf 12818939916) (lf 1941733) (lf 1941733)) (node (lf 9445872510601273245884) (lf 8117459186528457113620) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 1080971125167358006) (lf 221199) (lf 221199)) (node (lf 13624713357) (lf 7084369471799921393704) (lf 13624713357) (lf 13624713357)) (node (lf 15772246187) (lf 16376127604) (lf 15772246187) (lf 15772246187)) (node (lf 3178773) (lf 129754318340146) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 134153036005436) (lf 1106053)) (node (lf 2214830097) (lf 1135014321366990912) (lf 2214830097) (lf 2214830097)) (node (lf 16040714439) (lf 8855392010868080934952) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399416036) (lf 1004410481660166204) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885787659) (lf 3391829) (lf 1044943972181000248) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 9297978747454954586128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8117540287063797563540) (lf 7600923345159537033262) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 97865662087176) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 107215269134371) (lf 1044956074325377116) (lf 1204243)) (node (lf 1531963) (lf 864793387331960856) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 9298239982621621616704) (lf 16980353243) (lf 16980353243)) (node (lf 16980599019) (lf 108861046964236) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 1080956277062393896) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 7822257242551085383708) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927)) (node (lf 1958111) (lf 120957419880486) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 14497169482) (lf 4630618117)) (node (lf 1384581) (lf 1080983770423492698) (lf 1384581) (lf 1384581)) (node (lf 102157552558725185994768402) (lf 1116988373152940076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 1062972120894373958) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582149) (lf 3539297) (lf 8117450201319434911804) (lf 24740152582149)) (node (lf 8781505959233624260750) (lf 756690501989793816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 8043618185729653817398) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 972875385174114312) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074131) (lf 1080971122617221136) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738222026797) (lf 981901273039798296) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 9298276025712291807322) (lf 942181) (lf 942181)) (node (lf 68727329366077) (lf 93468420816916) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 117660831105068) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 8855392004271011168284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 860290894329774122) (lf 136905372803303) (lf 136905372803303)) (node (lf 17249050817) (lf 129753781469226) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 134155183489116) (lf 2617368583)) (node (lf 1035927981531660455) (lf 1134986279256260624) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132995625029) (lf 954868679756480556) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952557) (lf 6124949611188743929864) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 3457393) (lf 972886384317087812) (lf 1171471)) (node (lf 1466517) (lf 864783491727163416) (lf 1466517) (lf 1466517)) (node (lf 51133398278219) (lf 9150666024534118629430) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 8560136001704948105224) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 131948912074776) (lf 14295408773) (lf 14295408773)) (node (lf 12953559197) (lf 7822176177757792567324) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 1004410478170505224) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719037) (lf 118757188370452) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572181645) (lf 981891932828155950) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893197963) (lf 954855485616783400) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 13289119814) (lf 7315742763) (lf 7315742763)) (node (lf 3211529) (lf 1044953872215113770) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 8707908135768241799218) (lf 13745036271621)) (node (lf 25841543503883) (lf 819734300642869264) (lf 25841543503883) (lf 25841543503883)) (node (lf 121510330785989) (lf 1135024762163740716) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880243) (lf 8117233999950018412552) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 3187075) (lf 8117477228414757322822) (lf 13892706439)) (node (lf 855784546461073558) (lf 138546786959384) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029609626) (lf 7822347334334842257472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238745) (lf 9002956938666584981512) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963870385950048390) (lf 981891931620196380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 6862972507520915324956) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 1004406080392364044) (lf 1892455) (lf 1892455)) (node (lf 1007735) (lf 990910675210174484) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 927848738104918074) (lf 1319067) (lf 1319067)) (node (lf 1613965) (lf 9150404808059149271080) (lf 1613965) (lf 1613965)) (node (lf 68727060930661) (lf 1004410480989077554) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293461) (lf 13288128568) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 14497120324) (lf 1138823)) (node (lf 4362346521) (lf 1080977173353726030) (lf 4362346521) (lf 4362346521)) (node (lf 1695889) (lf 8855419032465845207080) (lf 1695889) (lf 1695889)) (node (lf 7584211023) (lf 1099000917242314812) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 3424599) (lf 1062964968028782648) (lf 9597722763)) (node (lf 61026049810447) (lf 7600923328666862616592) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834291348) (lf 9298023799943902789678) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662549) (lf 108860778528776) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570453523) (lf 79167790276624) (lf 1099005866923688040) (lf 5570453523)) (node (lf 103916399648939) (lf 1116994970222805016) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 9150666037728258162766) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846315707) (lf 120955675049996) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 95662008287276) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 7600923335263932383260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584161895) (lf 1004400584578973734) (lf 7584161895) (lf 7584161895)) (node (lf 8658067577) (lf 118758396330022) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122437) (lf 3227955) (lf 134153975529546) (lf 1122437)) (node (lf 30239724216359) (lf 1117024662070427760) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092925651) (lf 954863182198259756) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129856946281) (lf 122610043732050) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652990688889487364) (lf 3260771) (lf 8117459208518689669180) (lf 9887652990688889487364)) (node (lf 11289920815357025861650) (lf 837755296490422296) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191327264458147414166) (lf 7600923349557583544374) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 846751500763332616) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 107213658325016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860077) (lf 1135024762163740696) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 1004384089891045384) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672658419772) (lf 9932570644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663780156267462668) (lf 136347495268387) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7046995977) (lf 9298122869240100470812) (lf 7046995977) (lf 7046995977)) (node (lf 132506789388457) (lf 122610043404330) (lf 132506789388457) (lf 132506789388457)) (node (lf 1157563659344281792) (lf 8560090984400371990570) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 882803388063350834) (lf 11208302727)) (node (lf 1384489) (lf 7822122127965194256400) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 1116998268757737516) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 6936606350433440595976) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3178869) (lf 972892981386952772) (lf 5301739535)) (node (lf 2007229) (lf 1080956277062172696) (lf 2007229) (lf 2007229)) (node (lf 67626072694811) (lf 7822284280641524072506) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926621122617) (lf 972885280778911752) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1677910023) (lf 138551552344088) (lf 1677910023) (lf 1677910023)) (node (lf 1135012671898730652) (lf 9297915703657241051164) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693637) (lf 122610043125768) (lf 7315693637) (lf 7315693637)) (node (lf 139104664527069) (lf 7748479269057321205780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615939732) (lf 1116999921649516590) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129207314800843) (lf 1116985074618040360) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 14966997074) (lf 16040960235) (lf 16040960235)) (node (lf 3244301) (lf 103366038880306) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2751668233) (lf 3244363) (lf 990895278289027128) (lf 2751668233)) (node (lf 102816082649227) (lf 963849490866208784) (lf 102816082649227) (lf 102816082649227)) (node (lf 117112149942421) (lf 1117024657037197356) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 91268592222216) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 1062968272603676742) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 954858784151683096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 9150512907644345892928) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410315284696) (lf 1098997065461956616) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 31337759285257) (lf 92361929850915) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922748) (lf 8855220867485170778140) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 1044957718492545036) (lf 7047274535) (lf 7047274535)) (node (lf 2105595) (lf 9003001981259928535060) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 1080971125435793466) (lf 1826977) (lf 1826977)) (node (lf 14832672909) (lf 7822257249148155150376) (lf 14832672909) (lf 14832672909)) (node (lf 13429788193594314408036) (lf 1062972119552196658) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490073) (lf 14764703800) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 134153572876356) (lf 1597579)) (node (lf 532513) (lf 981901280086278228) (lf 532513) (lf 532513)) (node (lf 1728595) (lf 9298239969427482083368) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 122610043617348) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3490139) (lf 1044956066809086008) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 8855301925681393827856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1540278906820018198) (lf 7896161322331974303790) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 136905641205973) (lf 120955406614536) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 878301992559493136) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 963875879145439256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 9150566961834990714964) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 972880883000770572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 107214597963820) (lf 14698373275) (lf 14698373275)) (node (lf 5302181895) (lf 9150449837458353291292) (lf 5302181895) (lf 5302181895)) (node (lf 62129454227497) (lf 1004413778718703654) (lf 62129454227497) (lf 62129454227497)) (node (lf 8658034801) (lf 103365502009386) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 129756465823826) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 702640708586242064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361377491) (lf 1135007169977434156) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200723052) (lf 122610312216668) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720907) (lf 3211625) (lf 8560235109484052758588) (lf 86321394720907)) (node (lf 12550824083) (lf 963856087935844376) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043093) (lf 9150449851752004452406) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130803) (lf 990866690986672136) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 107214061027352) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 1135039055815114776) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 9127321608) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 111060607123476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572230805) (lf 878301994572759086) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 9150666010240467468316) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 12819251250) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227907) (lf 1044928579018096682) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 8117459203021131530290) (lf 11208417415)) (node (lf 57728185999369) (lf 756683905188560912) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045589) (lf 1135020364117164076) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332435) (lf 8559919828922833928200) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301985295) (lf 3309941) (lf 1044953873959944260) (lf 5301985295)) (node (lf 1499191) (lf 100059182366744) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 8043735281518988918842) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872496543863466164280) (lf 8117459179931387346952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838659603) (lf 878301993364799516) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 864776894657429532) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1098983321566609416) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345131196) (lf 972885281584218132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270363) (lf 927848737836482614) (lf 270363) (lf 270363)) (node (lf 1941707) (lf 7822203205952626606120) (lf 1941707) (lf 1941707)) (node (lf 16040943819) (lf 14967079004) (lf 16040943819) (lf 16040943819)) (node (lf 3375377) (lf 115460666966066) (lf 3375377) (lf 3375377)))) (node (node (node (lf 756683911430455428) (lf 3440975) (lf 909834881834975288) (lf 756683911430455428)) (node (lf 128654538793098) (lf 1134986279256424464) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510599237781) (lf 7822239238048180518958) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528306045013) (lf 8117315064743311228936) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1224996691971768328) (lf 3383707) (lf 8560280153176907939914) (lf 1224996691971768328)) (node (lf 31339772715033) (lf 837769590141796376) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 8855392024062220468288) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 81373255860236) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 878301994170105896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 565315) (lf 7084369465202851627036) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 14966489108) (lf 6912794663) (lf 6912794663)) (node (lf 2105535) (lf 8560054953404329705510) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 954868679756480547) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 7600923341861002149928) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358828) (lf 122608834625592) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3490077) (lf 107764756545596) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155659) (lf 3522847) (lf 120958896275516) (lf 155659)) (node (lf 8191210140627507527822) (lf 981891934036115520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1504262753983447054) (lf 8855364989270316662824) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16175177957) (lf 129755190755384) (lf 16175177957) (lf 16175177957))) (node (node (lf 92368641532036) (lf 3277139) (lf 1062957271447273528) (lf 92368641532036)) (node (lf 59926403964941) (lf 7084369458605781860368) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 8855274920576303972398) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781798484) (lf 7748398197666958622728) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10805715085) (lf 13086515224) (lf 9003002015344788996178) (lf 10805715085)) (node (lf 66524816023577) (lf 1080963973643681816) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853205) (lf 8855419045659984740416) (lf 14832853205) (lf 14832853205)) (node (lf 8255266907) (lf 9395699724) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959644171) (lf 963877533915988008) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 9297978754052024352796) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1004418175557320724) (lf 16040911047) (lf 16040911047)) (node (lf 2023663) (lf 108862791794726) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 129755660517446) (lf 1409359877)) (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 50033618214931) (lf 927837185984806956) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943823) (lf 1004418178912763974) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3473761) (lf 7305793462074738245692) (lf 1155085)) (node (lf 1071961176664260774) (lf 8855419019271705673744) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 9298239972726016966702) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549845) (lf 7231925392399170682888) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 927848735286345744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 954876376337989656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193522637176864) (lf 9298140915524447191126) (lf 193522637176864) (lf 193522637176864)) (node (lf 70926889558125) (lf 8560181039900245147660) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537050976269) (lf 116553870049315) (lf 33537050976269) (lf 33537050976269)) (node (lf 963883583311200390) (lf 9298086840443081441308) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161833) (lf 1099000915765919782) (lf 7584161833) (lf 7584161833)) (node (lf 1056833) (lf 14496907306) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 16376332404) (lf 1006706695)) (node (lf 127005875314855) (lf 954842291477086224) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206032956583854226) (lf 1116994970222805036) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194345) (lf 1099000919389798492) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537279629) (lf 3342701) (lf 9003056046445689634876) (lf 10537279629)) (node (lf 1548467) (lf 92361929850904) (lf 1548467) (lf 1548467)) (node (lf 16644776150) (lf 9298113876334496874550) (lf 16644776150) (lf 16644776150)) (node (lf 16577880247) (lf 7748479262460251439112) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 116561319460888) (lf 10537312389) (lf 10537312389)) (node (lf 12685107357) (lf 6862945485923151052828) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 122604673761288) (lf 1990851) (lf 1990851)) (node (lf 139105067049149) (lf 129752305074196) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914654638221) (lf 927848737299611694) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328519691862294538) (lf 837761893560320040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 13153894463) (lf 1925227) (lf 1925227)) (node (lf 3326211) (lf 8707755008982864412714) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541129293831) (lf 3260741) (lf 990910677223440434) (lf 22541129293831)) (node (lf 127554691580040) (lf 9150341744470226436112) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311307530437) (lf 1135023662652096556) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 6936642379230459625480) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 3449251) (lf 8707908145663846449220) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 117653515894808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 9150666026733141884986) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456473) (lf 972892977360420872) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159239) (lf 954848888547205148) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1080949679992438812) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 14966423564) (lf 16443547845) (lf 16443547845)) (node (lf 1056891) (lf 8117477200926966628372) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 1116999922186387510) (lf 188431) (lf 188431)) (node (lf 15906463885) (lf 7600878305864728363048) (lf 15906463885) (lf 15906463885)) (node (lf 9224444023324234301610) (lf 16376389748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195157) (lf 134152364916786) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 108864805060676) (lf 1138821)) (node (lf 4362346525) (lf 954876383787122766) (lf 4362346525) (lf 4362346525)) (node (lf 13893165199) (lf 9150539916047970631720) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 1004411581171810364) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3424597) (lf 1062958370958917688) (lf 5033271307)) (node (lf 11068532865973856059404) (lf 7084387473004291375120) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9003002018649834406036) (lf 7822284274044454305838) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114419) (lf 9127264264) (lf 16712114419) (lf 16712114419))) (node (node (lf 1812111379) (lf 107212047581200) (lf 1062970472834891868) (lf 1812111379)) (node (lf 33539064487979) (lf 954865381221548056) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 9298276011418640646208) (lf 14832853149) (lf 14832853149)) (node (lf 16980599003) (lf 111060070252556) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 1080971124227833896) (lf 10537361547) (lf 10537361547)) (node (lf 6778691653) (lf 8855274910680699322396) (lf 6778691653) (lf 6778691653)) (node (lf 15503777959) (lf 1062972117538930708) (lf 15503777959) (lf 15503777959)) (node (lf 1958079) (lf 127554489745446) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 120959835799626) (lf 4630683653)) (node (lf 1876137) (lf 1117012562409111587) (lf 1876137) (lf 1876137)) (node (lf 102158438002440724053245970) (lf 1135002771930857516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 3162467) (lf 8560172059089269456956) (lf 24740957921293)) (node (lf 1466419) (lf 85764859985944) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 8855274924974350483510) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 8117369107938839773192) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496389) (lf 1116999919636250640) (lf 15944596496389) (lf 15944596496389)) (node (lf 35738222026781) (lf 1080980466318344216) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 9298276037806919712880) (lf 942183) (lf 942183)) (node (lf 68727329235005) (lf 6936741465019331723284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127537679366701088780) (lf 119859854393388) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047012421) (lf 9150539909450900865052) (lf 7047012421) (lf 7047012421)) (node (lf 132506789404841) (lf 1004410480452206634) (lf 132506789404841) (lf 132506789404841)) (node (lf 17249018097) (lf 134151828045866) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 129757942218856) (lf 4765048839)) (node (lf 1035923583082487942) (lf 6198808649475800924176) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327672045651) (lf 963875879145439276) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952553) (lf 6272523563778688778248) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973579) (lf 3482023) (lf 8117459212916736180292) (lf 1140973579)) (node (lf 2007219) (lf 927833887449874456) (lf 2007219) (lf 2007219)) (node (lf 51133398212635) (lf 9298239977124063477814) (lf 51133398212635) (lf 51133398212635)) (node (lf 9150697582724241866934) (lf 8707709954294892953608) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848892909928580) (lf 131954482479128) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980123837) (lf 8043537106642709839900) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 1004411577682149384) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653533) (lf 990873288056438804) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730837) (lf 1080959575597105187) (lf 121508719730837) (lf 121508719730837)) (node (lf 15772377291) (lf 963862685005742120) (lf 15772377291) (lf 15772377291)) (node (lf 7449960523) (lf 13557555274) (lf 7449960523) (lf 7449960523)) (node (lf 3260681) (lf 8707908131370195288106) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 882808885621522488) (lf 22541666230281)) (node (lf 58827831894059) (lf 837748699420786704) (lf 58827831894059) (lf 58827831894059)) (node (lf 134705007206611) (lf 1080983764853276716) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315731) (lf 8559955857719852957704) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 3219847) (lf 8117513257211776352326) (lf 13892968591)) (node (lf 1107989974220161190) (lf 819750793317302296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956382669815962) (lf 7896134310629814681664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185305) (lf 990910674404868104) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 13745439023113) (lf 1080971123422527516) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601568) (lf 7084333436405832597532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 1004410478438940684) (lf 7449944167) (lf 7449944167)) (node (lf 1007727) (lf 1062968269248233492) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 954870335869190202) (lf 1319063) (lf 1319063)) (node (lf 1941725) (lf 9297978760649094119464) (lf 1941725) (lf 1941725)) (node (lf 62129722662957) (lf 1004411580500721714) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326229) (lf 13556596792) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 120959433146436) (lf 1204359)) (node (lf 270361) (lf 1117005970372755534) (lf 270361) (lf 270361)) (node (lf 16174932113) (lf 9150566937645734903848) (lf 16174932113) (lf 16174932113)) (node (lf 7584210991) (lf 1004411581708681284) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 3539287) (lf 120960775323704) (lf 10403029131)) (node (lf 61026049777679) (lf 7822284257551779889168) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 7822347324439237607470) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 111059801817096) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 79169333854224) (lf 1099008065946943596) (lf 10134659219)) (node (lf 138001394393267) (lf 1135009369000722456) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353181) (lf 9298239990318203011150) (lf 16980353181) (lf 16980353181)) (node (lf 16846250203) (lf 127552744914956) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 107214061027372) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 7822284264148849655836) (lf 1630279) (lf 1630279)) (node (lf 8121032807) (lf 122606687027238) (lf 8121032807) (lf 8121032807)) (node (lf 8658067569) (lf 1044953871946678310) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 14497235026) (lf 13221568645)) (node (lf 30239724199943) (lf 1135039060579942512) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211795902611) (lf 963870381587218476) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926084186217) (lf 1004423677276291154) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887652997286160605194) (lf 3309923) (lf 8560181066288524214332) (lf 9887652997286160605194)) (node (lf 12550856883) (lf 864776894657298456) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 7822284278442500816950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896951) (lf 882780298319167496) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980732527781374738436) (lf 2953076760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570860061) (lf 1117012562409111576) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1004393985495842824) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658288700) (lf 103364025614356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 136347495456812) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 180324605132808) (lf 8855419025868775440412) (lf 180324605132808) (lf 180324605132808)) (node (lf 136904835899561) (lf 1004423674591936554) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162371) (lf 882798990016839722) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 990889780730855474) (lf 13355786375)) (node (lf 31338833174537) (lf 8043483056850111528976) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158293) (lf 1135012667535654956) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 7231754255613330292744) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239499) (lf 3195253) (lf 8117513256112264724548) (lf 3154239499)) (node (lf 16443220117) (lf 1116985074618007576) (lf 16443220117) (lf 16443220117)) (node (lf 12765696388745191374922) (lf 8855301948771138011194) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 66528306077753) (lf 8117450172732132589576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 878294296783290396) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 783712100156801052) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 1004423672310235144) (lf 7852564549) (lf 7852564549)) (node (lf 139104664527037) (lf 972880883537641492) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615939724) (lf 1135014320159031342) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634058124478159274122) (lf 1134999473395957800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 1769663) (lf 16846266603) (lf 16846266603)) (node (lf 3260685) (lf 107764085456946) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79790579942186610048679940) (lf 3260747) (lf 1062952873400696888) (lf 79790579942186610048679940)) (node (lf 129205167055019) (lf 981863889644126224) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319253) (lf 1135039055815114796) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 7231871349203642138632) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 8707854103567829532742) (lf 1224988445433233416)) (node (lf 35737953558569) (lf 1080959575597105176) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869853) (lf 9298086860234290741312) (lf 6241869853) (lf 6241869853)) (node (lf 1121531563521933528) (lf 9003001974662858768392) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330320810210796666888) (lf 92363473387560) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1153027620231151776) (lf 9150368772665060474908) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449927751) (lf 1099000914021089292) (lf 7449927751) (lf 7449927751)) (node (lf 2105591) (lf 9003056024455457079316) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 1116999922454822970) (lf 1269911) (lf 1269911)) (node (lf 15906414733) (lf 8855274917277769089064) (lf 15906414733) (lf 15906414733)) (node (lf 13429734148749317144620) (lf 1099000916571226162) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375389) (lf 15570108472) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597587) (lf 3375405) (lf 115462009143366) (lf 1597587)) (node (lf 10805813393) (lf 1080980471888609364) (lf 10805813393) (lf 10805813393)) (node (lf 50033618231379) (lf 9298275998224501112872) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 990899676335603775) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3318163) (lf 1062970465587003448) (lf 11476885643)) (node (lf 96218744414351) (lf 9150449830861283524624) (lf 96218744414351) (lf 96218744414351)) (node (lf 1540295949585891350) (lf 8855392014166615818286) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712114405) (lf 127552476479496) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 878304191582781456) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 981890277923356696) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 9298140914424935563348) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 7305793435686459179020) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 107214866432044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687883271) (lf 9298023790048298139676) (lf 56630687883271) (lf 56630687883271)) (node (lf 8121032805) (lf 1004418176765280294) (lf 8121032805) (lf 8121032805)) (node (lf 1056889) (lf 107763548586026) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1220741) (lf 3424567) (lf 134154512400466) (lf 1220741)) (node (lf 100617059377319) (lf 756683904919994384) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605092909203) (lf 864793387331960876) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723048) (lf 127558315868264) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940491) (lf 3178861) (lf 990910677894529084) (lf 9731940491)) (node (lf 16308986035) (lf 981870486713761816) (lf 16308986035) (lf 16308986035)) (node (lf 136354006221012) (lf 9298023804341949300790) (lf 136354006221012) (lf 136354006221012)) (node (lf 16712130791) (lf 1044909887320424456) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046451145187332) (lf 107214597963800) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723570745373) (lf 1135043453861691416) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 12818907144) (lf 1990887) (lf 1990887)) (node (lf 139105067245789) (lf 115458653700116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386186381) (lf 837765192095219747) (lf 103914386186381) (lf 103914386186381)) (node (lf 58829979639883) (lf 9298239962830412316700) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 1564728) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260675) (lf 1062942977796014122) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8560181060790966075442) (lf 13355901063)) (node (lf 11342766217) (lf 6715371526736136437776) (lf 11342766217) (lf 11342766217)) (node (lf 64327135043605) (lf 963886874261880876) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332403) (lf 8707493781512778776584) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956875) (lf 3342709) (lf 1062968272469459012) (lf 9731956875)) (node (lf 31339772796967) (lf 102258474057752) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 8855392020763685584954) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259417144) (lf 9002902895471056437256) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838659591) (lf 878304192388087836) (lf 5838659591) (lf 5838659591)) (node (lf 1581247) (lf 927827290380140572) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 1099000913752653832) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345000124) (lf 8117450179329202356244) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270359) (lf 954870335600754742) (lf 270359) (lf 270359)) (node (lf 1663117) (lf 8855220874082240544808) (lf 1663117) (lf 1663117)) (node (lf 16040943787) (lf 15570108479) (lf 16040943787) (lf 16040943787)) (node (lf 3457297) (lf 14496972850) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79174032212100) (lf 3457359) (lf 945863679390810168) (lf 79174032212100)) (node (lf 128655344099466) (lf 6862972500923845558288) (lf 128655344099466) (lf 128655344099466)) (node (lf 134704738771141) (lf 9150404811357684154414) (lf 134704738771141) (lf 134704738771141)) (node (lf 112434676557187077582389332) (lf 93467615510536) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956877) (lf 3408255) (lf 990910679370924114) (lf 9731956877)) (node (lf 66524279136297) (lf 864791188308672536) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369941) (lf 9150539929242110165056) (lf 8389369941) (lf 8389369941)) (node (lf 8389615731) (lf 972858892767887372) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345582600) (lf 878304193193394216) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 581699) (lf 7822239228152575868956) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 846758098034458644) (lf 16040927463) (lf 16040927463)) (node (lf 2056439) (lf 97867675353126) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 954870336271843392) (lf 1237135) (lf 1237135)) (node (lf 61028197556295) (lf 7822284270745919422504) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 122609103093816) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522845) (lf 108864268189756) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p37178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x496e3f688dca4b316342c286f28c0b17fc3028548a4af01842c783aca4ab03ac0738020a4a7004c29d8230a4a3150400c824ea49f1e9c292524d9e86401c0d38f14a4971e9c280813123ae46e49214f699ed2115c2298f5c9ed33da422f90d4888b0e2c22252498672491e2809234a42300d49088535046149162c291c1001a0942921c20f065e49060c181b0a47f066c06f8206a47b1e7c919841f1132226c47e88f51142224c91e85248fef060c919841f1132226c47e88f50fee224c0d8923d83be127a91dc79f0a02475c91cc211246f22b40d887ff90be1ffa91ac21d243948ce0c587092463107c26c522f8e220c8a1cac037072948b62c285c0a457188430f8548a4531e7c29286d9244f2294472c8e711c9475e10885010a4939be73791d7159a0bec56451d7860e0c045f24e6f86120bfc1828afe9ccf3b3472e81a71cdd395672a8e67035606b47254e679cda069c72d4e559cce39540d48ecaa20f15ac8eb4f759eea439422a910697db1ddc3bf875a888b19cc2224b0997da2c22912c38b070a1242911d209173a2e441968b68a44340747a48455207d11160928444a43f2c8c58a832d15d548763d38525243746a48975209a41231541978c46864b0d841925219806a015403e481d8b9a023429982711172214440e4beda4320c0c17c8beca433300c17e8cbc96132c2456b82f71645485e08d8446a42b14742615213858a008413a8199064d484602a8250a41f146c28e8440a41b16342c48790856708ac159520b88aa3b52904c33306723362903c38b02361112902c711064946763d5919ca4070e2c22252019306251418189faa3ff00cc04151fd85e6059c0415151870e160c1d448278b0a093232dd151104d15ee069829c85c715ec32d82e30a6608f43e488b8a3f7087c1a5851723ed0c9e1b08326a3f30d843888326a3ef06440eb51f58bca028c13f42ab86ca0aaa8f9c35f04420dca8f8cf031e120a1478c51ef854e47b631686290a9143ce114808d04e5433687990dd0766433240ac287102943ce1da83b121e547ae5618a4b015e2baa8f4c2f104a5479e20583d6a3cb1dfc3ba86f8a3c71e5c39b51e1805a47728efc229012609ca8eec555072120562aa85cd06fa08a4046802d04e620541c84869913e21a23f6c89f0fd9476e1848684a32f0df40d49175232e476643587ef90a21fba8ebc043046147567748ef708a63b5a8e9c53d0a7e1c72899c12905b5205e2c79132901b1eb43b047df84361e8c30b835d01a60c3445088a711fa233c400882711f61f7c46691d1053a03e407d863d0c7e09a42ba8049011a00942e6854d04e6206c40b889f11c21f0c459880d001614cc11e815b0d6e07ac3b981810dfa0c9a8e8c61706ba034c14d435186a2473e3d6837686df1e641ab821d06760dba8e6c6170be218f28e5c79b06d9149e3d18526a393088c1bb48bd8aa622f28e3c8310fc947168da87a90f2120c64768830a387049422442e786b60b9a8e0c5610461469e1ab91a6a37f00ec11851bd91fa209a8ddc527035e46e645187f991ea1fe28dbc7a30c2a101c31f915110f546d6386870b0a9146ce2ee863086f30d7c3d88378a3630d7c1bc51af830a136a8d6c6170c7d46ae389843909d546a642d88a9915622a28d3c21d06e146961ad82350c2e0a740f382e8a34700e48aa8020a3431c240c58310a33f0d8438c919d8c3e1e428cdc51b06c21c6c3c851998d321d7a0edc0e30446042a0ecc1d903da076a8c6c533231a17ea8cbc45f022204f2477c09f0a8214f4140819500411f3647787cca327464c75d46fb8e221e4237bc6fb0eee1bda8cac7ab0eb51fc644888fd0fe1464e1da9080a3231cac2fd518f8a66463645f88ed115d462e395845d0d0d46262e585f6a30f173414385f6a30b0ebc84051838632081a8c0c865118323844604103838e040c065517b8e5a1a1a40ad17b102945fe45f85f68f831f0446d8686a2fb1b340b582f0a2f723b44305179802a003c03f5177820a01fa8bac557005e117c1c8517388ae044c09e51718d9a05ac25b516f842207ac292880111fa22828b6c3830caa044c21847eb91921faa439c87311da1f4a8b5c6e30dd21e428b4c1a90175459e0ac86b302fa459636f91638fea22ac474516183e207bc155878705e5457e31282aa810f02640654085810e0034042515d8b76456e37386ef0f2117f602e82508bf317f429585f8a2b3172c2fd51578e320c8a8aac119022e081a409c83111da2352154c36505511d9628f862f08211d8e3b187750ec91f263e4881290f321e440a51538ee618fc47d915191fa232a8a7c8d510db23b443947b98f7221b28a6c8ed102922f639685fa910f1f0444347bb8f7622f241bc7c1106d452e43a88e1110945262fd914790e621e647688be901723bc40542a586ca0a923e2c7c510f145162409142901323b44045143870a0e5241ac8352283238440b513f81fa44f6453913b919e1f7a89cc16502d2008289bc16702c600821bbc35f06ed44d606980faa26701841285131868608841bb41e983d2079438183130e72211447e88f0a25f0d5c1b7512d80f201ec010512b83de07dc0eb51298ef61de41c383890821449e2a786d70cfd44960f881f903ad3b6e1d783b51db5448e3be877503220c92890c05900ba081a88fc289050a3c0a88ec21d06d9) (ReplayFast.packedGroup 6 0xa6a993c22123ed4c96143863ca6471de4155532190b64c7e4548528a63b00b405c531b80ae01fa98cc5e305014c5e069861724794c5619e879b225d4c4e452886f0771186e19b861aa623034c07c530f8f321492986c8a7119a44ec45091bd01a6185c8d6857b04b603ea985c18326131c0c18953078bb609ea982c56722854c0e3cd912f0e72236c42a530190e2229a45bc8b725ff225425052fd80e203ea97dc19325994be694f863ca5ef086c03892f58a52499c0be52f3819205240e952878f464a1c93852eb815e4baa978c2a5055618a413f52ef80e203f4976d13d0a514bae069826b01f24744974d1bd0fb94b9e89b82f2a5cb037420352e38a064aca970c71b09dd4ace10880af24e24acc45381e5227603e296fc39925bb1aec0b084a08c371c0c0c183590a061e6410888a1114621143fc88db06260c440d881b30e721cdc8b4808d0b9a195c08885f7117e453441888af04e20acc35c861b11694b6e89792bf01f10b0e38a819505860ca247cc19d09d91ffe3ff88f8a5b306cc3fd80f8a5af0f2427452d584fa0ca2969c15902f94b4630a8404a59f061427e870109b54b361e484eca567084495952b9a572101294ec3cd014923c638189010c2e09ac46591bd108a4a7414d41e98e061ce40f488f1259746f414d52c987924b1e0ce871b09d9190609881b08c7719043b5863aa58b084429252c3841e4b063d2912ea57f1f8442d52bd81c60aa295dc7a7225d4ae61de83faa56f182c351875aa56b06a47a252b3a4e24ac68dc81b2a55f038c94952ad8c2a4a7c31f52ab8aba1702954c8cd0c7d4a9e0c181b2a54b18541cc840691a7217446952a3809e1edc43052a183ce05da94fd2950a511fd63fa885aa53b0794189529b830a4a663809230a52f149494ac8a911a14a4e31282a8a52318bc154528f8c3a0a72946c0fb0fc618fa3fdd13b0ff54a2e38084d8a5131494943c739250b236c4515283a4e24a0689e80faa4ff21a4402527d8f8e228293dc06f015e03f293cc221236149de0288053040d49d63e18804a4e7156c2de513fa27e49c291fc1eb117148f607c863d0fc71f8c469407d8062032c00a807ca3fb1c048d751ef81aa03ea8f3c79923bb140c29251cd88a63ce28e5ce511d420a1c73f51bb9e2e413c1438faaa33b05648b75199919a18f28cbc84f115946461348312a3173a842aa8e92a2d31cdc2a987388fbf0d843ef47f789f61fda40ec229103945861c491e6a23b1acc91e4e6f86c647f2171c22705c52c261b291ee920b08448dd49038f3e1492480c797239923fe015916891fb154c8c548fb8aa6464247ac51b247d23ce386919c8af70d742bd48ed9cde2c22473c357239523861be91dc919f00bc8cb48ab83e64582081c0310205227e3d4919886e30d5c1b8429b86ba0a6a139c22904e509c61148270913b086489a42e986b60ba211ec227047908ee113823a853b0d7414e43c587020f1214cc35d05310ad611582b490bf0d5c88e436d86ae0db21b5c35706d50e461be8390885f0e0c21743a186fe0e82215c383085510b61c1842c9003217c400485d90be2172427c85f109d210642f8840905f217c417482590be20923f1c85f0fc507ae45581ea8ffb22ac3fe488191562202428c8ab11391f8645587e08feb22ac3fa400b90a2002a3edc8510fb51f4642887d09077214441d47c3913e1f0a3ecc89f0fb1222644f8888919b233c466487f919e21fa438c8cf10e120ae467882a9047233c411455991ce1562447c8e7111d2256473889490df239c43748db91ea23ca44dc8f51135223647a888c908f23d4423482191ea208245ac8fd11691f1e47e87c6913323f444c489191fa224243dc8fd10f5211647e8844907b23f441e48c99192236a421c8c9108521d647088748fab23843ea48af91da22ba3dbc8ed0f6d220e47688828ee724143b948bb91fe1dca45cc9030ee522de4808772916b23ec3b9455991761562299c8b50a6522ce4598532916322c429948af915e14ca403c8b90a65201645b853283d720140f54803900607aa400c80703d51f1e40081ea80171f1c00547c38f86002a3dfc7bf00151ef63de800a8f6f1edc005431186b20c42189c35906250f1e1c083c687870e041e14431870610c2927c21d249d484612f9210a48b0984922522f86c248ba1cac3850729486612f9218a40b0d8490251fb818e47ea90bc38b242d49c610d8526a34f1e9c8d351df8ba6477a8e1c673238545d61be9174a3430d648d051ab8a3646aa8afc36522bd49be2af9144a2af0d848ab42a786ca0a9a156c3650559104628f841089cf146c27343d787120f5a177c36305dd0bce1b182f285eb0d8c17a444187161102194c36106510c8e1b0832286430d84190444987161122221c38b08850eae1c383aa8977147425d44b98a3a12e225bc51d096d0bb61b182ec85e30d8c178513186c244c21d6c38707590ea61c383a8874b0e1c1d243a7870e0e9a223c38b088d12ce28e84b2896b147425a437586be0dd21b9c35f06e513be28d84ee89d7146c27544e98a3613a2276c51b09d9495e1c39256a4db15948df520f8716483a1a8c22106a145c628e9170a2fb0d8c8be526b82220acc8e3813ca4d305e4933c8a50fe7239c3f9483f91ce20fa932d25f0d09498e3128650a4c301bc747525f90d2237292ec22106ed)) (q (ReplayFast.packedGroup 6 0x199c355544986c20d8ca23c1250ce60b12a22d445197d49be020926ea88b0c0459254439a160c0465d544186c20d941af8b0d15e609ac570543f86c20d94a14543d808615ac8a1543b98aa30cc1808ae0a873315417c8c3aa86f0d841b29306a86b0bec17c9432a3b7195c0889435056620e441887ed11aa476c09d543585fa0bfca19c13b24b61a12a18c7eb026950be99a80b8a85b023405c535f80824d7aa15c55f228550a604c8278a84f128c90354258946508e2c183aaa843198408a842ea83f159c23f8394a6bf159c9af541d8082450aa0dc5670729506632b8684a82f199c90b5415a27a4fcaa09c36306ca015412554118c2e18f2a07c3590e0622d296dc21925b510fe29f83a9087e12eaa06c7af0b721942336c6710cd9502e3818738a8131acc36c54078f6e1f9409d533181ba4cc2a02c7770f0e19429cac21b01aa4e542945403818e087c0eb5401833a1c6c27552858f324a1299dc21700e24cea9ffc0df01c2008295fd2bf06e14ff60c193fb8e060c429fcc79909ea14929fac7a727e54d4610d9350a7e7086c29453c184460de2985c33f04d64c2a147c22301c60a3c9e053f18a0606ca9f7c1590d66127a9f5d025076240628d1c503182144761118b1186820dca147c22327de02641478b1106e5332610b852927da210642088ac98e344dc01082b905e12c461a0827f0a6e46fa147d3ef278a038c111835f26fe46c41b987930eee1dd43bc877b0f621ecc1a68341055608cc12182411622031404c827f0a8a20841478217082a0cac053802127d60fc41f6812307520b5424984c9096631c429488a5107e4fb46638ccb199232cc7bac4f3223931c65e093f71a59208604c91a2851f031410b809904fe10542a2832b04d2029c01093eb07e20fb409183a905aa124c26484b3051e14a445288a1114620fc42287f911b64fb49fa93f316b10a3e10b8c710a522294451889510420a3c2f88d291a2a4b7c6664b11a7de026411183730682038c8d88779055609041a6832b0f621dec3ba8269014e4f141af822d1eea4fac5618b11167d3dd604c834104fe15141a6832b04d2029c1af822d05aa0b4c01093eb07e20fb409193f109262c4455d8abf0cf613cc7ba53eb84fe1514010812327d531c66238b690b8a31c29fbc211030a13dc958d2b10a494fd6281930b0366061465653f3970e2e049d88b829623084428191e71142228c42287f9261606cc0c28b10a7e32ce45628b170b8b08442e253ef81c6088c0ed93e726fe46c43bc921105554f6618093d8a7db0c040ab86b505d13bfe0d581ad1dfd4f9e0ed93cf01c64f9a639d3ed18e613dc5b553ed89ea140c5b253eba3ea13bc04f819704fe151401053e98b46307a9f3c77905564f9602a9185806a020a844d099230a42229f1c16b09754f8627a8ac4a7bf1c0494453dd842e05f29edc6b30db530de0ab8159186d4f660ab93ca8247048c08f8206a7af169c1dc53d5806e020a9e9c14b03a14f460eb91f7031e09fa9e7c22323614f36007801501054f2e3cf92f5842e4bd29e4c223278f1ecc8d853c5869e4d029e1c22301c64f06154877923614efe75083b1204d4ef601d80caa7770d3c1ba53b986c2064410353b783220c9a9dac193079e13b29a1c07126854ece27f9234a727144c979939300414ec63d185f10e0213d439c529d81d24a729d7c1c322a94aee135832d0e12062c95d8313108e215299fc0991047176c13e434b86964cfa40fc21d25750a36135832d051a207c41191bd10b20a6c3b5912ea50f145c3b045c583061c2427b8313250e06ca2e1c5c30a6a17129d6c0d5041a4eae8f393a9a27a03e29d3c0eb04920aaa9d2c80301f14bb610d92ed01f54e8e21984b6a743056493e8528a73f012411e53858c5e4e129cec07102f94e6e2f1827ea7331c0439c5397806601fa9cac40510ff21fc4535393831a050c0e9539189fe085c942538f82d612e2414c8db10514a1629292850e6d4e3606a80d319314e2e224849283d309ac0f452898f324a229c4d25505554e1e1c5838909d14e1607782aaa707079c07d538187a24bfe0cd84eca47b1e5c10685f1015e48f243ed2ff10f91fee07d87fb03614dfe8d887770ef24dda3ffc7ff03654a1e3fe884ca33317c43cc9271250e229c3b79198a6fb00e4065537b86b221143e3831102a20abc1785379830a13629bac23f054e0a943c39374a6ef08fc155937583fe0bca9b9c58f00c20eaa948c0ef25214dc605a936f8fb621aa3e1c7c310354db643a87bca6d701949b4c2330b26099a997c361265d4d9e019927700414d969428524a6a70ce49a953638fe6215c1b853618b160eaa966c70f25994d7e2449142a6bb067419248f984fa09e42f288f8a6b714dc13e5359912a22929abc89b11454d5603780faa6a744bc0d987fd10b54d4606a80f8a69f22444508528a69b09241608020a6971ecc8e44155831a063c896415382aa054c15988370f7d4d160c19344a693196c31e5347831a063c0105345866e4c229a1c15702f94d0611191ce900744ec401528d8b4e01cc946533f832247e299ec18d0286075299dc52924ce05fa992c61701a6228445391bd227623348e8932501f14ce63bb877f0ec14cde2fd93358fb6231a999c6c50f214cc630e8404a65f1c54192866d8cda1e42996c22126571ecc1bb53298c3a) (q (ReplayFast.packedGroup 6 0x361c32a844f1aae360c2b98d309aaf147428f83a50ada34c600483eb0b96363a517c51d0a36119ca8245978022450a2b8d5191aae37cca698597290a53f471f877b0f121bc428d8d311c8638d42668a2f2a1e15c22cbcd572a3237cca6994fd1c7e53d4a838e430a9e38d432a844b1c7e165c004950f8b960fac72055079c861e0c3bd851b1c6a113c26683eb0eb6541c72054f58da2147424084bea9a738c4a42c48129ed37cea8c95171be5499606a92ec916f1474a874009899a0e04a3d88770f8a221c402800908611ca628e851f0aea15cc391cd9924ae385a2b8c44f099a19542a7838128f621dc3e288c9110e201433f842b086215bc2b885730e461ca40ae88b69be738743c495190ef61bc46ab8e3f1c8637cc36b8e049a3b147428f8da124ae38a2297c02d0aa2146c29785750ae638cc932845909160e4468e886709ea53d2932c02d299a112c9324e338a3a147c6d392571c5d37ce6f98e429c57147428d94d29be700b42a8851b08b20e4443388c91be6122c68e84f50d1137ce22c85510a3a146c08d94850891355e6ab8e372a2638f26abd5192a5638fc72395312a5e38842a7844b0722218c3dd88671192218432a95350da219fc38f8d571c663884a968381014e0fec6f988af0b8e38ac31985650c1938aea9685ab075e0954715805723fd54d6a8c952b2a5e107424595338a3a131aa98c02d1c4254be2408e3c9be708ac1668df2aa5b147428f85750ae6368c92b8e2a9aaf0ed46ab552ba9ee38f2a94d4f71c39549e2ed860caa4b4a5431e551985b235f2a7cc287285a4dbc4704e3faa3253e471f95238a3a1a842635521835604f2a8fc65529da45ca5d1c4cd17460e645d9551d910e1efaa8dc7bd10ea52aaa8cce3f2a2f1dec28e878929d1545691386dea4cb49941c8551388d65332a88c6570d0d459e1849166aa1f1b44263550d8b962214443887510ce0f1c00088e0aa1714dc13f550980921edaa83c72b1a3d0f0e2e584cd07855416221920f002214e48a1550388e65352a80c51d0a3e533a3e0c7c110cd53fe088813aa9fb11d4a6654a388ce0e52a40c287290148fe28d851f0937028c2f283d6893300bca51917487ff126c24c840107fe48faa7dc015019553e671f94f78a3a1302a7ac8c90cfd53ce28e851b29a153c628e851b0a3e0e941d3853d002a0f5aa77c13b29db496c34354eb85e20bcc15d8b39848e152255fcabf09ee140c59c54e98de6131aa51d4a310d54ca606e9328a9cf042c20d54e585b21d6aa71c21129c3536c29254df8c121942954d2a906e153763d1927129b74a5431f54d98faa1ef2954d2a910b1535e02a8082a9a7046c22454cd8a3a146ca694d75a99a35d2a6ac667241d534e08d8442a9a30e2c8e154cf80ae0e9aa66c51d0a3e0ebc6b883b5074e015c699473b8f321ceaa65c6b302b21e84183837110ae1fcc44a88e502fa12841d986de97572ec427a8baaa9931c6c0ce8326a98f172c2fbc5550bed197e32f87030569531627f867b1206489c36d53e18692481255fd3e1157d530e2398394a9831ebc37c46fb8f561beaa5fc109083552f6027823aa97714c4218465d8cba1984188549fa93e52e64448838a96f069c8b954b58e1e139aa59c08f016952c60c984eea95f132436084c0a95b023c02587b6a957023ca54c5cb078945ee8bd81a711ba1fb48b950f38b9a0a1c87950f5876643d2a53c7110eb9529644594a38fde04eaa50c6a50eb94f8e36693e2a293023c2e591490789525ea4b86daa93f04543308430a93b517445c549b800e0ad2a4cc5cd0bf5525e42e88ea99cb339427b8b92918723244615177806245daa4ac2b51076201aa48c33d1891024609e87eb10ce0e42026c2270122013400554358236053a904c5430d55471e26684309b730444017813b238e0aca6d8c7c910d52b260ba8ac89b5b14bc1594dab8f6e1f92462d491118a17ea6bcc8d50d0134e6a4a82c71a720b34a4b94491b9235ec6e98dc322f6524446e4d39859e37946e48de3292e3594a1b867728920d843be878b06be49b416682c7286a35e46d88dab1b5a00bc22f8113293245cc09d81751a7209943798db90dae4822a4cc7eb10ce45d2a1acdbf1b8649b41be867706c21df43c5835f1af6374c017845f0caa044ca1a82650de6378436b92090d0a496c09e54359af6364c113836306ca34fc0248175027651043f294350f6e2b741368aeea92f52542ab8dc8a92b0b3c6f245f7872246042fb549388a60e42a48c86922e951be2ad946ea91f01240ba8076a2f7115c32a917aa91b0bec1838aeea917114c34254898dae1a12a43c105010952163298684a90711541c854818b9a23eaa3dc08f099a0f1a6e6c3af1b99516623486f8a827023c1e24d93a8f637846c9941328b237341d98d3ea8ff01549cb547d90361f64a16547b9b260d8c1b28261104d51e63339202a8ef157423f9142a8eb1bb42dd547388f61322a38c6d10d0951be32585baa8db0c041838c32a8d70034118545586c20d8c1b2827b28aa09e2a09c25f282551a60829396a8cf05649ed9163a2c605e2a32c65728c723243425461811a02d2a2fc5e501460a02a2ec0dd03d5516e52182fb148951661b1836528af163c0308252a8ab14f400a8252a8a7015c1d5517780ae45daa28cc7b06022bcaa27c3f703a551361a98b5ca897) (ReplayFast.packedGroup 6 0x86c90e529b89f64a6aa69c28729a538ce0b38e32a9cb0ce496154c38ace530a9fec33727f9509e2359426a76b143c9da5315841e4c528f3c21123cd4b3628692cca5f7143c97d51e186fa47828d2c2ff0d6a469242fc7a710bd483e01a920ea9ab04a4432541788ee505aa69c08d0b9a09c2a5dd2f104f14e3e366938ea90b1574376922ca7b715fc2c08790a4af142c92b42e78d6a0b9a9a9c56104cd4d3e04c8095055149fe292887f080d495e21991c6a41f09948e051c7832613aa8e1c07505fa4f7289fc7870f0219d4915443d8e2610f2724c05f074d391e0fb81ef03a510f60c9843d0a1e13aa21fc01702ca10fa722c5d50ab61522720c5130a1e111a71ec587075138de02d82069c6709141794e2b843e03841034e238aea08ea710c51f01ca081a70ac21502f1384e1c3858f2369384627b8524929325242a44dc18a023db26ddc6270a9136de0698db5a75249c26d9c2110f4e4d4a6d7c5f10f2e18f26d3c0d50c2a101a6d2c09904fd368e3bc87810eb536863d486f09b3f2f340378a729b3b1a8437b4d9b8c2a53726cac1851a55359e10881b09a5708440d94d258f3e4f6a5d1c6570565152e3cf8217269e4fba297c54b03ea07f42c98d2b1a4a540c6b38d731c6a14bc09483e903a6164c2978e3d0352147428d851f07b22e8c7184d6787da34926b1c113238d3586441842e9a57358c692cd25145e152c6b08d2a9ac711fca7b4d579122238a517c54b1ace164c517852f07da358a517c54b145e359a68ec4cd297651ea517ca2f1b3e34746d08d571b2a11fc23c8da71b46153c32a83ed1ac60f641f58d9d1b4a365e2e580089b2b53dc6d04a2f9b42152c5178d67875e3662695c3b31a9934961d7854a9a3b34942c98d2b0896359c68e8e1c9acf112c22f8d1d1c8534ae6b3844b0a9653546cf85691a560ecc6a94d679a4a112c22a95289ac315a4695c03504be08c2692cd2b089614e4907856707d23492695c44b072a152c22583b329ee3552692cd251c8e115c71b4d2588ba114471d4d1d8ef614743c486f309851c8e225943c8a9734942a887230086152c8a18d250a9e38cc2a88d1d0e4534966ca8d2b0b2621946b081751a4935866b38d9b070a36bc7198d970896164c4328d611b2a34ac013813b0fda237434286d71a4936be6cd8d671a3b11fc68e4d9b9b2a34ac1da87229acf14742608d1c8e47147428f87229ac3044c0888d9b1ac219cc6b34d9b8a3a146c0868113089235826cad5011b29365e28e851b0caa195c6b091c31acd36566cd8d7d80aa097c8c24d7588ae1a126b3c51d0a3e359a6b7c1ab0e5e547a6b3cdef24ae36526abcd570ae615d468e4d618a3a147c6cf92571c4d355e3bd851d0f12164ca74851d098e34c635084c09a57147428f8d4f24ae34da692c51d0a3e37f492b8d9699bb026413e4a399c7e14bc6b08d2b07da3602432c86507e214bc6b348b7843644fa432c7830ef621946be94e51afa219445b82d91472392472387311aad28e651c872b0e5e384a51cce450e5a0b4c70848b79afa1dec71f87890a360b643798ddd1bce370436b8d2d09e613dc692814b17811fee3fd8bbe90cb14bc1f98d7507d635ba394c1150cc252522b8c4cd19b914be2b883dd1c7e14bc2b88d2b07b23602297cd310ae20f6c1ec8e3f0a9a48fc45b852f1b6e36bc1be8db52a2636cc22691e110ce232439486550cfd1ca691f82d91b7519fe395867e8a5f0f6471f88650a5e194c7158e411c4514be43288b707b238fc2a687830ef61e2416c875b0de21ca451c852f2a5928e693f8e3c8e53173414382290a9a1ca47108e250e5628e48c6486587b2372c71f83d92a263904432854d1c2a49fc16c8e3b0cc20b346fb486590ca38fa93fc02d06fa17341438229116622bc8c687d510c250b428291e09c831734114854d1c820df4716952d1c6e114c32a927f23c139062e682870452153470d8729290a388245bc3d9116e3902a42c3830e5619548c64e41a47e388c6da8e1d1c7a38b61be8459290246048f04e2385b2390a70ac2d91c8d34c671f8d310ae137ce32a86849a63363ca788e2d075e3904a428e229a5737cc1d78d828ff713dc69545718ae21fec1f4802d1b951fee2b88d310ff6385472094cd88fa53da709c2d31c254dbe08a82b49c2b0fbc2b84dd1872237169b780b89aaf0b4c70a47fb9a621fec16c8de690cb15d42b982d91c651fee2b88d310ff6355c6e88e3f0a9a533443283e90cee38fc2a694d31b9521962e5808f0a3621ac43287db2a0d355e6e28d308ff715c4698847d1aae1fec6e2c28905a637126abc5cb1c611fee6e887890cee1dec2b88d3108fa1bc4243878d0bd2194471f94cd09e2029c10281f50a3e372c3fd806529cd1fee04786770a9a355c430886b10ca21b43ed88c11baa52ac1e394b3017222f426980d5041a1feaa87c86d2955541e46080b90bf6068438f8518aa0b15d4024825b047553f616c82d30eb953d62ed827ea99b11c4a6654d38ef614743c48d5709821bc26abc391089648546ab5493843a1e9c1b88d8da352493a6abce1d1c86524c71a4d318ae234c41f48d81075e38fa401c80301f510a63db8429115d34c62b88e3f1b06540469a83e9076a36022b8ce3f2a3215c46c68d851a6236046ab8d831be754041da8d349aaf0ebc6c04d319b2238fc6c4854f145e)))) (q (q (ReplayFast.packedGroup 6 0xb543b05671858e0ca2b37c57f0b12099ab36c2b727c259ae0fb82f0acd3006c0a7565b8602596aad1c1310a0a1e64ad153918e060cd49c85667802a0ea2b32c4f7030a45bab31c38b280228caae9c5032ba64fc2b30c5df04f5597e3e488deacbb005407592f0acb71e5410581312cb319ecb21536ba6d612eab2bc03b010d55561a39554ac830d4cb205555857e555291dc1312475489e1809226acab1a4c3af565392860c044ed5651923a0c04487564f8a221302b26c5872b0159261cc96490a51592e2bf85beac9321fc97256478f021de42789634984f034c61356458a7e150c318564382ae1ad48b15641818e145ca01818f031a44b4aa249ad87160e1c9f189acac7f145cb1f535d857e4d72b1fc6091b4558f61989562ac770bc41778167049d55a60cc827ca6d755a425c5227842e577c913879f26d558e60f68376ac6f054425d56358c121d6ab19d61b04cd58c6359940eac5f151431852878f021de4943562d8d221d6ab15c4390792139ab14c2172989589e2ea860cac4b06441a382b70649588e28981d8ac43177c66e561f8f021de4288875eab47082c29288a511461fcc3fc95a302f15876163875cac3715fc2dd4dbb8c5636eab0cc4c922e1585e15f8324ac2b2d9c19e8c76ac27140409885232c23499c0bb560f85f230f2b06c19127c1582e3c08787086a1a5433a55fb8b4657eab04c38b070e26b49f1899cac0b08fcb0256078072053ab02c2bb05dd580e25b84b302d20ea2a36c38b070e12caa1cd46d28714dfe1c586730a9122ae9bf823f11554dae66493d926d602dab00c93b0a9157fe4dc8548abfb0aec17855fb85f602daafcc7790f0e1a3c3795269842e04c493491d6aad310d426447698b4655a2370d13909711b7637087690db957de1a08bc6abeb0d041ba55f38a1a13b2695cd2b0a45171613585c4a46f08442809236abe3027413e55ef89de07dc25d51c382ae470aaeec21702ae577243ec0dd02c221f2473c33b060e239a9b2d365281557b619d9563860e558a43ec3990d7621f2af2c4c72bca1322af5c27d013a042aaf4c79925e9579e23384ba81771ad405d55e588664f8a0bfc13102fd5366a6c80b8abc72284422930aa2c7458c36d55e1862a09eaaefc79f0a5148de91b8522abbb49a429155db856e45f2aecc34d26591cee10587950a064d9439d55d782c2127a77ccef925e11fde09887f6abab01bc9ec5239a4721492ae9d1b90a4957463cf8c1a9a5746e469555cf8ef21e1c37955cd8f3213fc292487d90fa101aae5c41f093d333618382f9199957269ec8cba8fe31fc40be55c78a060cf4ab255c5842e18e2ae1c15725e956f60ac95bcab830adc9f042e782ae0b9a953c21106664a9aadfc79f199156f61cc95bb8d661282adcc7a30a5156de0ab8178ab6b1e8c29050cd8b4618e276ad0cd1da956ce18c8206ab6345540b655af8d6a0c0436f46398f4618e429455ad8e621cb485055ab8e4222d2ad4c4c90866131aad3cc25060e2b6aad2c497098d52f60ce8195088d4ae60b582f288070ef42014fcf8f3e3f1e10d8529110344f407a47ff8afa52f20efc8a91102148429484f103c24ae20eec33d11cd06de0c287ff273106d67e383b31f9d05fe0da81dd036d05ee0bf81df02f5568e0f181b0ab430ea407582a4aa6f55cc0309536ab3f144c1fd559d8992131c23284baab370654896559985de23b2acbc2c705e1565616f86571b71564e1848b20ab232b5460082f917d506fe04b81beab1f014c25d558d8f3e02eaac5c50d0eb556260ce8328aae7018412751658d6a45949a14ef981ce55ca76dc6b529893b567788edb1da90c660fc831905493b7e76f8ef9075e3b62ac3c05f09560eaaac2c79f2b07085c29454fb801a53ea0dfc1bf019556062068061075155fe52e8075148155f617d8adcaaf71de43c3869f0b6e1bca980d3010a510c6618c809f25e155e618c827eaac70854ab1557786020c245e25575843a02eaab9c099054955c62898494aadf49a4294556d87321282ab5c21d2ac555a62d48bd2aacf07fc0855565a49e46a442f55638f4e4c8442f556187e21d6aaafc01b01955576288875aaa2b048c22440bbaa2a14a205bc6b50dbd000605d8001016d556e02b9150aab3038caabc21f018e042aaaac1910649554e1848ae0aaa3038c1524639914e233431c554f9802306c1838ad4aa9b0a84318552faa5e2f4aaa5cbc917ae0cc45e355498d6a20f447155479b5604f2aa2c1ed03f2042aaa1c21f03a15506602833517e154fe0ac92f4aa7b015c1d4553b983a0cec60055398cae044415a55378c5e38f2a9ac40d1c7954c6602833f169154be2d18bd4aa5b087c085552b82222e8aa94cbd716820cf45e448e391c61b6aa8fc2a104f554665288a6f066e29f2a50c7810ef25282394c3830e51545e22b951ea743085c9d052ef84264bba93dc20d24f52076143881ca2c317748b054898a9e52226b7c4511add19fe2a9867ea90700bca41548f84ae523aa62c795298945ee2a9917aa7bf13d49ef53f184224fc29c8c79927214d0e109934291e30cd44784e458afe3912708c2111c2136de10d8db69b2b13dc6ca4d6388a2358a37dc3610df552de01594b6aa2700b41c855078aaa4562a26c34f289951761ae945ca5e7144c97952b78a224adaa73c21926214b8e19f92e2a43b) (ReplayFast.packedGroup 6 0x40747c287ff0aa6597c3404db9ace60ec47c38f3b1fb240a416f817508be36e23e8d4fd0ef21e040c6968b09921a6c3ad83e907b614343ae83492dca105420c956704aa1c7c07887872cc2591426090c504c20b1c3e884bb088e043495193bf2d3e15541d880291e1a42c47d047d19c7a128c02287d11ca23a848c58e7f1d2600b485847d1ad361f44b4fd01d1e723c2c7cf8553004e42c23e8c55500525a7c3e88efd21623cb23e8c02902ea01dc3e8886b22ea48841c8569f9f3642c4783569ba0363fe47c89053207a3d1c7f282df0caa114c0ba8db8a5473a8c7468e631cfe3a5c7498e951cea08ac8ba802f0702024c951568f809601247c354fd831a1e043bc94fd2ac31a6cab054fd831a4cdeb4584c88ce719ccb5950c58f021de4a7e50b18b9a0a1c046933701693b3e76790c5076a42c2b45c7810ef25576353955cad0b16e4b7256739fd63fb41d88e8ea77f4efc80d566f89461302b29cf9d050e402a7d6c283223e3eb2b20c7810ef259cab19d3532c6558be3d194da90ff21fc99855e7845a0082abec301196950e6a1c957d15d557161a48326aaa31324af384c6a63f0c04b21484ba63e5b42415c84b10564ca29b5d6dd16ce0cb45c7531f860e5a7a3c6c26b26510a2eadc85a329b5098e2d1863e831b1e043bc93cf0c120634316862f01c60fbc1f5828b2a7a1e3400e931f0d365b943af826306924bc298fc7810bd21de43079685263e4dac3af86a7099257229b5c01d06920d4c9789697047e5bbc6c6d6532d351e360c6828b021201e407183ef0c1618243bc93cf0bd21e04307878723da5814349875f2c820cac1a4878d2dca1bd42c982632aa24bc4ad9801b270205b425e8d8d104a5a5c31c4d8dad2e5b9a3c6c7810ef20fbc305818d23da1a4c3af86092c820a2c08480e307d64f3c2f4860f2d0a1e346c696d92dd64dac2644d8d8d2636329b5c4c7094e582c16484929b1b5a5c3c087790ebe0cacb73478d8f1e1e34103825f06310a2e0c680e307e60f741f583ef0c1618243bc93cf0f02555caa29567021608246c696850d361d7c1a4828b003a58ba145c32b0ef25a143c386f50b261e04276862f0baa17a430794eb2c5e0294134828a909f213c44b4825acde4daa145d6e72b8a12f431c8c5319e632ec681828b104a4b7aae2d5c50c7259be590968f173558be13092f0ac3f061427b8d66ab8b5b9c31c936b973633f46838185246d3636317860b0f0e5b9413382a1047e5a2c0528d8d23da0e2c25d84c71da936363c087790d261d7c1a4862f0f0e4bc4b45936b098e363298fd6d91412168c4a195c51411063698f860906a6031c28b9403082a063c0c695452c5e44b298fc60b0c121de49e785d50bd21054b22962f0c6239142c396e507d64c7cae4d04320420ebc80a531f8c6258bc30787870992131c353961f16720d2498f966f2db20194b4b95c92dad363630485e90c1e3c4c7f996eb24465b648028d8d2da20b4c82081a91e815bd63d28370ad3b3c5c36b8f1aaca75a741839652995b06140c18cacade71e9431e51cda39a3cfab78d2950c755bbe3d396eda642469ab75cff320861b5c8234f2787623c9ab6ccb231a16085c97cc7a325f157263cf92f92b91209641288969b8304c46e056d7a19a2c8298fd6972db25a5c3c396d710b61e9c98f56d98c1e1e8499096d8add30874b73c7a70a5246a440f56d98f420dc489783072db65b62b72c7790f0e5b8e34d86f2adc31a6c37a56df91a64b02b6ec339065e31126c6c7790f0e13c43aa86f31b1a5b5a59cc16b257257f459c5569a45e55a490256d7ad2e5b5cb6e966d2446207ab6ed6d1103e0ce4a1c8aeaadaf0dac1b887a52dad5b6e19c832f15bd5b668668ac0adaf2ef419c8c74adab132421b84c6ada71c040c284fd09b15b465c282f91585465e8f3919726895b3e42e885ead9b0be4658569bad362542b65c5090eb55b2633d84ff25095b1e25d8a00ad8b06149d056c3809e08f20b7c16f0f8d02de2c980b6ad83052c0ec56bf8296588a320c5050c8147763ca91dcad7b08541058a52ad7713d45cc56b9843a14a2b5bc8db0e655ad61f887609103220429256b3824a111ab58d67d097559ae15b966b0649516e018807e95172a2ca2d830706022a1a545ca9f14960be454556af84365632abac7a12ae95ab61d18062ad571e7c03892f703ce3f1ab54c6432d095a9e283844909215a9608d848aad4746c40f782f2a6df195c9b7562d8f021de4b1656a18f021e1caf7569f956e0bec5594afd961a0bec57e569daca60bec49f569b94160be44f353658a064d92acdc1992b355a6612f82f2a6034c041dc43ad8b0e0eb2577c2fb15dd510e0708062960f2c1c17d8b20999b3334a215697843a084410b8ab6a18338cc63850aba1b63bbc1d890f09d93430485583b51d915a562ae961aad27157cb0d56918b0e0e92ab3c1ef2acd5a0e29a9682ad1f04c467e568d89261312b45c0611c795a263c384bb26d60e2c6dd5687973e13dc68446e1a8da1b82b42c55b2c355a0e29b86308d471a8c6d1443b8f021e1c2a3867508760082b17c5412c5d59d63c787810f1a1de4b3a5681a1ca44641d790f8acff025c04a8206ab671e3c3c682a1054656ca8c1c78f0f1a5984af89182acfb016c1d4567b8bbe09f2b3cc09f040d59de94a95b4aceb483412956738eb6)) (q (ReplayFast.packedGroup 6 0x1522890c6c10de53f0689082529d073f047e183b31d055e1e0d49516af0b163c1d457838d9212e2bc0c38b086e4952bbfc31b27355de6bbc82a6aefb14f429b85c0aef70054073825122bd19be1cc8ba68cd719bc3358790a1b31b143c8866f09753d867b090e308a24362bbcc0e704fd5dde8a885832cfa01848af57758b0a0942331c6650cc61e42bb9c20d067e02bc0d9562b8e2658aabb8c657022a2e8ca5c842eaedf1c0427c8732aedb0864bb5c33b225d5da60a0814724a95d9e10c832d225d4a3e06e928e9c0b0cf4b0f4e039c0a380c10357658ab616eabb1c7a52dd95d8635f86bd0a915d7e1b881e710ae1fcc9ce536384320be49b19342aebb1ec493c46058f5e181435e868b0de518f630a863ca57f086495f575ba96621cca5552bfa57e03ea70ac1590d661e841b888570fe622544728e1527de115c36d55bb82b256ea94fd29f23594e76109939caeb31eb4b7157578f464fcaa2ec79d27e6229445388e5119a1b643b8863ea34f0c1c8d344d58c3a0d7442b885b10a62254a2e88b509aa127abaac4af00be0eaaba9c6c109715d460a380c903b15d3e74d9043076a4052ba6c58b0f215d2e9ed85baae930ec480e57479fea3fe43958ffaae8b4dcc155862f2d215d0e010925500aa0aaaba0c389070a0feab9fcd290732345285ec219225d098e30b829d0cb61e7413150a98c1a0fea763d0a9217a0ed476352098ac6482430644418cce1102b9ec5830b755cee30b88b4ae73597c80a57378a7e59f2b9ac495091a1a542245733ab32405c826845f1e855cc622d9012ae5f14d429e860cae5b405c1da8e9c9b9b37246e68de0ae57405c81c84551e8506de106833f015e06dab94c5d70c195c9e3c087750ca15c96288876285171e7414557238f425bb610e96eca48704a4921452f8b6616b48da413f8b5e16d48da41398a5e38fa001c13f000604e2b90c5830b7d5c769e381f122bd538e3d194e2ae3315fca3a41ad835206b479b52b5a56a3c5ab5ec7a30f323432b20c50109e62e62b02cffd20120ebc7ff55fd8b4e18eaa47c027291d45ee015917aa577087495d554d8bbe5532ae2c7112b89563e10996bca7771eb49dd55738d8e57f2ab0c6c72c090b9e18082e6a6bb1c6c9ae52e58c3a4b92a8fc5df2a3d10fe362843eaaab1c54aaa52b98d9a4ae2a4ac58f2ae54ed638b93b488530e0c2145337845652520a9c15702a542c63c087790afe5384b20875c9cdf3fdc6d8d71d1fd51a0602b958e831b063434093371b62191c2e14681a66e36c49e28681031a1e1c8588037010601547379632a163063434093cd2ac24cdc6d89719278a1c7c0788787208a3fcc80a8f13218a23b401690b12cda5c847d356418d4a590299bc681241e4cdab90c5df04fd58beb1795b8a66f5b94b8c9336ae3f1a9c24954e18c865382b8ec3af1fd95c6e02b80530976131ab8cc18d2e261a02b8bc303060a2cc2b08c2172c215c56008801701055c4e01a95b4ae23027c18e8121033d5c3e02b93d4ac8b015c71e510b88a640da3facb9709ee33ea1b5c17d0fea0daa7bbd10b08aa3dda910c1a9027a001c05951cdac8a473491055b58aca08c2accd5991e92116479c559988ba116c80e5561820a1a02a9bd04920460ebc80b4681831a1e1cab095990c8e56d4340970f2ace54dc1799632aa6f1884a9b94fcae1f0d3c9a555b5ab32191c32296e5266d54963d195252b695c3610b89428b13162412652978f464a5c31e5193a3264262469c8d32de95c2e15b922eaa9b1624aa657099d1e3fdc12d8f80ab330634acc961d8afe15842df5599ab324f14b0e818d220e55843c396e52ace0bc44768e5c9f73172c2e68fb8ae0f0fa49f5570580ea2c82b81cbc9158e0c1c5ea561d8f021de4167961cacab2f1456393d917a95666acc818d29c20fac9f585d50f021de41c385870c160fbcb2a8548ae030b4c24a56ff87de1d7ab7dc8d3258156660c694e12dca4f14b7d87872dfe0b1cacc56fd843a5bf2b7fc18d29c20fac72e56fd84222d2272ecff71fd60ed47474e599cb20ebc72e50fb876a0ec487d54cb842a532ab7dc18d29c20fac2c4953727d55be6353869b0991234e46996f2adef4dac62956ef989a2d841978c42adbb4064b6ccf451fc6233c82456d7869e473ab68c04f24e95ace01494c6ad3f1624127569ba0a6117c7a3568b88d650d2b2fd04708be3d02b22d22108ae117c80955818caa1a1aab0d5810c8e5582b20c69b0b815586ac083f3031a1e043bc95610b8556061f993c5031a1e043bc87872d160fc41f687610eb64fac34d82cb0b0e560426482ef2c6723b47f954fda0423a6c1d99042a9c315fc2ad85bea9434f8c26353eba7d63a7c74a83af1d254fae9f583b3076a403a880c7810ef21d74a50869324553e563d194e09d773e5484c825b1d751a0634d8da0831b44040c6868100f2105471e964107d24a8e90795c8a22f0b1c7ef5101831a1a046d884192c820fa4b1985892b02437674d901507624082580c2fb160143162a6855521b936e6150967a9b631de43c396e08fa3437c88b845322011a060c6968b0d02132490796e48d031de40c6968b04aa1c7c3c0841509921b4434d957b2dca1d743ad834907d21f4414880e3218a098416392f1002a00748a891ed0ca64efc3408db91d2a3a8c7318e750ffe36c48ba4681a01e) (q (ReplayFast.packedGroup 6 0x1c443af87ab143e5ee48fd8928944319dc34d8a212a92616a92ec85f24ba0d444ff525d8f4e500cc2b4a1b870e0e2c0ab81591435448e063892890bf4e1c50e8a2309ea448c4f7885f14425d744ff83312469217e89189ef270e287451184f5128e085c48188ad10ba49744ff8331060e217a92ec8a311b649723b2c0ef0ec9497689189ef270e287451189ab066a4ec4aec8a1ea2474e1c50e8a2309ea251c10b985913fe5d745108903114a20fcc2d912324b9616e15782b705ce277ac2cca23128e4e1c50e84f5130a26ac19d9564930b61642a2830705f20c0c51089df130a1b0c15b82ef064208fc66e5859a70e287489581d903ae0824110821f128e27fc494985913de616c51184f529260c1c17c8a213086277ac2dc9472b824f8438889df05a20be43af87ab2f72287abe1c5572f8561660eb822113fe1e9c10f9857925226acc2ad76730a7216c45493f29437277c9f18a1ab0a3283c3b289c8b09f1b0c17881ef06f1613629a853f0b5a5f5292cc6c305de4964b1d4d578d660c1c9f78d570db5612e110834d03a9100e1cc956d093a14a43b8841d114213a443d84029083085c8ee884105cd61262099784b083015cc208e3cb08f14442494e3da70a38f415558458f221384c1d47438e9e1d0c3c85843856e5f6ac20c4152f0960fe10b821d164160f634f86f6b07719ac22342f5856e0bd2a29c58b0d9a514ac1cc7a30b464c02c1bc21109ee48e2c1ac5a9260160ce20a955aa30b015c8c252898a06084494458318f521bcc37c8699098160be2c586c128a560b62ea85d70f2160ae0ab830127b960a68f685490bb60aa2c13c7750ce960960929170b04707c43bc82a8b043199c223581f8f0e1de437c46978d161a5c2a457eb8f625faac0ec775064d529e3d694a6b03709f413c85e306494dc68f0802d26e160662ed9818ad4f195c15a549bad4e125258dc1e9163509ce187949b04e56066a7a827b013a0aaac0bc3f903a91fc60ac87f12b75605607182aab02700d403f58118bb63692989d3132b714f5eadc88a510de4f5ac07c5a7253f1e8c94f55df8436577aabfc35b0d6a22e27d6c32b1f5a47c2a3ed57f00e601c456350f3a8fa43cac06d0531e360a1c7d7580b8e320ca2c04c2cf22f9601e2b48230b0031024bc257ff8b665d82a89c53f0a7216ea961c251104e016415448d3865e4b0a43cc2f911a517ee14285fb10f2477a0d9c183066e06ca9f8c4592a2508e641882270cae044445787b704722e8a999c51d2665207629f85390b811ae633682c48d6f2114281870303064d1419b940f281645a49f886b70d722072a19c655022650ca0f0cf9b1fa60c3c7f440fd999a2cea07bc0f703c203f2bfec35b02ae2002446c1f70649118e2928463111a228a593c52526ae136a0f4c1e9148e2c9c5688ae52fe22aec057820d00e603f489d88a723ce5ffa593d801165e5ff45988b27281a0fccc034b2795ca07a452389472ffa2cc4c008b2f2fe22aec05785b90c46573c59393ad16661a5c345922ab00f2b940f48a472ffa2cc4c008b2f2fe22aec057940d0c120fbc59985031e296006c008ae4b00b1ec41ba580183d2600452358038ebe0fbc3ae57fd83d2291cbfe8b2f15ca6006bf88abb25c65ffe9dd8b32affb1ecc0f48a472fe22aec10695df11461fe457281e9148e5fc455d837527760d045998b0f0a06060cbb957fb84ae096c36f57f98f660dd2b0bc7152c2d5fde388880c83d307a49e28b32afeb17a43ae57f38f5a088c1a2837683d32b949e48b2f0be25fc455d833f0f2e088c1478af506e6185c1a0850303d22c3abf8c34d23e55bc6b789270905317c4381826b0e6a20a48e852cb83c24b2c46557ef8a2e5e2ab3cc279013a59e2bf6c69b0ded5fae36186f8a9b7185c3d194db2ead5fa63d193252ead4bae10692eaafcf19cc9f15795822a5e52ad8c5b10b6e1522a1dd5b1040d50e6a1c943aafcb15542a885572235564e1829592afc72cec1818d0aafc314f429b85baafbf4e3ca4a92b8afbb16e4a6057db8d860bc215cc2b905d95f663c08324afaf4d1c0e857d5a4561942a03c227009205d4a0340b98056069c05c57d398720be457457d18812556aa1cc36728714aae37692aa90fb187443e57cf85ee08d47c041ad835a3bf40d58f08af9b00fc8e04229845202343db57cb89261302be4c265290d5f1e12f94d6ada3089cb6857c58a3a147c9c057c388a6544c92f9580af83044c22b97bf8caa10c2bdec7b30ca15eee281821125095ee6bab91a92de913e627c9232a6f313ec9bc489b83de46c2449c89b11255ede34e868d0a914ac610892b0a703160c1d2419b8a1a4e020cbc19b032d5ed637684c8af670b5416783249973088c1b94b0599720c1c17d8b0499732c7c1808cb8af635e842a483d509d95ebe0f893c6af5b067438d8324af57157435557a9837a053abd3c3892f4d065e0cb8020a2cb0c048b257a787961522bd2c58309754b860ce92e0af47143427357a18e261c5c2a456358f5658d2b34c00f2cd15e7e2c086c50a915e760208475228500f601e91429113222446e579b802e053abccc45f000511c62389216af2f09948c257958cc20acabc9c7ad06e95e462e583c6894356e49ac84a0af1f140c19e921caf1b0d8c3618790a2cf084c0379166af0b0184bc2578b86a61d8abc4c5b30b5a) (ReplayFast.packedGroup 6 0x3f3a946c7930f2e49e44b94fcf81aa18549464db5842608844b1895712de03540379282999300742a28fce925b5fc44ae492b817624ccbf881b692530d444ae40bb836e3dcc4948707041a283c05d89a51376035492988ab133a479c456892b2ffa24ea495c389071606140c189af11034b844cf40bb8e0e02ec05781a1003a004c0658019010239440398071126902ee4958707015e08342788a0f017628644a2833f0f3201c4ae981e5110102ee10680bb067e035405784f107120e2c3cc91e71102228c3fc81b31b2a01c44a592e1128102ee45587b313d225541f7862524c650342c98a3b0f3e0c0405d492b8e0e02bc0d0801d0026032c10684f1141e14ec2a2860d12563c642f88a1901aa36d2495c0af142a4eb451b4929a77606da383c707125a1ecc00e8545125209fc94981f1236124a6383892d12230d04bfc4707afe2244410884f10f46149445187f911b61c1c49787b11232332448f892906560dd2494c38b07124b844958185042213c40d893b1125133263d1821109e2060c19981b1199224a64988511125204c44874cc98be2502a383c707123e0d643d184f12fe224441088a0f124e149445188db0ff222a4450861505220dec66489131156247435b86b5126222e4286870912551c1e3d184f12fe224441088a0f124e149445486150e0e332448988ab2afe2472664c5a529c51c1e1c5838925c224ac18684f10e021c1c38289310f5a0d1466496392b81332648e87a30422149445288e5107e0dec48796512bba3324ad782e7025615d42cc9336ad0324444c2892a9ee706dcbf88f72a96b1e7c3d18a3492d312f44b44f73836e3dcc00e8013019551b64ae93e312d54fe605793aca3ff07b43ba8376a3ab13dc51951678b4a459a882c01d0a8a1e04388827f055143de1c4838b2969438e30a92f89ee70e141c483fb003a15147b98fcf8f6657d413f93c703e24a4a7b9c53b0a8a286a7b0c61b23cd286e9dd860c8843140c27a896c836f06dc312842092d31b04a3641cb870e0e2c35a86b313b64f8c5004161af1a1b044ed8a0102c249f429141b7934610841c4838523fe249450789fb036e0fec053801d00260e2c06581a1130a281c50d8a0d1f9e27fc42f84f3039625a47b08f7308aa44127e7c0a7141e27ec06a8385071647547e78a0b0d321d8c0e5849292d3086c06a8523114e44ec07a932b00ca0d4c4b44a1b930a281c0538a0f13f6086c06a838507161e6450d84f50e022204453806500e644ec4c0940d1416438c9958969250a5b240e58677092627fa871c385070e43dc1d890e2836f086c2f48609134628343cc8a1b1146236c0db8961130a281c27a939906564fe2aa4c14b09254fe64b083f32d82217a0dbc503036d286e8f393f9143551a64c28a06a3ff0fbc8ff41b784361e6429288a30ff20e241c5833f2ee606dc9448181140e1bf427753a58a1e144c50389ff0cf65dba8ffca0f13f6249410d80d523fe145c2878a0d140e4fe4453913b01f647fc2108925274a01cca068980a74b145c50689250436283c4fd850f140e4fe4453913b1146236c38087990a2627fc505867b2d925dbc4d1932b85124d428ffc4f123fd4b6e2788522a3ff258450789fb124a108410d801d0026268c06580af23fe5034505879f0a4a229c89d9350a3ff249400c8013130202040398e50a2470a2c5054421924a4754891415d82ba108424f51d580e2250a891c9251412283c4fd80d5221b086c07d90f9a276229cbab50f1866e502a510ca0707120e2c38797a2941f18bc5074a1f93d61c049708a069437281c4c28960941f0e1c1c480ef082126ae0fb81ef03a9217e42f89ab141e286c50f8a209cd3031c0ec4a218a8e006429d838500260e1c1c584c121fe43c486d90ab08a60ebc0419111221a16e43554a1f9436283c1c3838b143e1b04a3684bb03ee07bc89581d514421bb473490b5870e0e149f54ed7870e0e2431184109cd30064009940300fd288600c8385070e0e2c7348a2121f25a041d885b923fe4752734c385202d288e2dc86f2944300641c3838b08a643bc1d894691dd1287e50785470a760e141c586ab0992287687f90db08a6444250dc6090f561d8450787810ca20e141c39253241e503426490aa941f26141c2838909fe13cc51987ab0c120fec3b080c70e2224ac4d789f313be0d4450349ef84d649724efc7a730a926ae42f801f0026053c20c893300320e14009891100fe01c44d589df1dae115473649df88a2113473449ab870a0e2c7358ee908b63b4a4c2c193270d25a61c28387215a42d41d88eca90bf217c4b449478f02104242fc85f032628740c889ef06b207e40f68181141e24a410d8985135627fc1a88a2309ea4cac4a38a1f143649f493849ab90be07e45078929130a06440c087a7043627bc1ac89ab2ece216c4ef81ea941f26ac510885f032628740c889ef0a7600742a28385071209fc50789ff26960fec1a8860c941f0e141c4821d0f4e0cb495d89c9255e287c8978859119a0fec2f484152de618545074a2190be06444f781f9144227fc89187a7014e26144d5832d25b549769a892e92651288642f81f9018e24a44c2819113de0d640c0821b014e4e9450d81e893bf286c4a34985870e0e2406980d530a1217e4a3821710be49744f795c127c2277c1a889ff130a55243d38a20aa93))))) (q (q (q (ReplayFast.packedGroup 6 0x6da0b0c15b014e002c5048925017627142788db682b7002c5048925017627140b084f11b6e036c506815b0a1a281a0adc9250176002c504821b138a185c278929702b61e8c938932501b653742a69149114246f42bd857523a2173444c8a0d121a0dec28b918d12c21c148d741b7869627aa0b0c925043602ec4e2800b1412185cba085e925f1056e492821b001628243d180bb138a185c06984f124e2537493f88a722760ecc07d400b8176271449280d301b628341ae890d06f60e1c1c586330f5606dc26989ff039613c428b850d12c2281c106818509f2104c4fd92db114a228445388a910f61f1c89d8407080a05441cd839d07320f041df8a010a3a4f8c25d89db0d5a1dfc3c3816102b6282c3cf88b90e0a134442f80af0156002c46388070bf2167c33e838f0ab1217e1c2838b01ea0ec479044f987e2072e26989ff01b6283430481b70176271449280d306ba0e1c1c590f72e82281c0538413043613cc4fd81cb12c2148c0c28d2b11420cac43d87c72672101c0a883992d8d134e06d8a0d0c12249428890f72e82281c0538413043627ec0e58961030a13dc695832b03bf1a9c3b141cb814e249406d8a0d0176271400e854504fa268c1a5925d04d627aa06dc0db12c2250c28784f910be10645038943120a1e64492821b0a4a229445088ad0fe6134c4828799124a086c29288a72276228442291bd0176271406984f903be154c39680db03960d741bd8a090c2e17c42f58db7261a474407d88b50af6009402482e3234243ca4a1c4f91422241606d896109e213d4a3441df89f217a43cc80bb138a26043cc81df124a086c29288a50fe622b4450890509a721ec492821b01762714069879901b625840e5835d003215040098387071606dc28788b5140e104c4fd84052c9228049f1825313b6250c03f93432ffa01c417084d31cf1241627c885f941217c44d141df943e27fc27c85e90f32036c4b081cb017627141ae8385070e0e2c42f84191412185c482850f140e10544fd852103be229445088f71172223c43d91e30d5a4a94968832b140212ec4a1815103ee085c3e3954309a604a42304a1f81b6258428984f9142317a43cc80bb138a2606ba080a710be2494069821b2752149242fc0db018e258227cc79901b625840e584f9130a281c27a885f143e1cca42fc85f13fe13e406d8961070a0e2c33b954890bf112c06d896109f2261450384f5142228243cc81cb0a42228c46d87390656217a27cc1b7142228243cc80db12c2072c05d89c506ba0e1c1c584f10a1e144c50389ff1c3e4e943998a0b0cee1ebc79288a511421fcc44c88b509f228049f189db1286470c4c085b9224113e635687af01761aec27c89db13d60adc37985b924b13c96278879914222824292821b0832249270fc4f10f32287e47b88a90a41284650f80bb138a185c5084a1fae1a036c4b08985140e13d405d89c50c2e4a5a4abc21b252d072e1c4838b0e06287a06dc1b701b6282c3ca81cb017627141ae8389071608442818525114222a445c940f143d06de05d89c50c2e1874504841313f5036e482879901b606dc5038969140202ec4e2835d2cca05644a149058176271406980dd124a13f620a89fa836f036c4b48a010a061e6405d89c506ba0e1c1c4838b25c2141c4f584e7270e060c3c081f9082227ec06e919d1285036e1c4838b13fe036c97089eb066e0e2c1c492e113d6060c4a18131246d036e4ff85030422068438f801f070a004c1c3838b140e146406d8a0127c6276c4a1814f02ae04c47b28f5f0762584a06dc50304221e6494d93570a4902ee06d80bb036e0a3c50684fd13d61c0c4828957141225844d185f1251113f606d80bb036e0a3c506895714121e5c1c5838925c2281c4b084fd120a268c2f8939911ee332645491e6920b02ec0db80db051e28344b0833f134510a621091d512e5036e05d93c5144224141f781b712c2241450789fb030a13dc10885e9070a0e1c1c58523114222b466486091346282430a87a30c7216542cd80db21ae387c86784d108020e6445a880114021ab4b1b40db99920efc1e084f70422148c45287f3121a0e1c1c583b5075e43bc93f83f303ce036c792894302ee02c4a41842910c1332627b82110a46228444c85e9070a0e1c1c490d321da46bc1d7876f21fa18e43258a08920b06dc4b080bb070a0e2c66489ff0a225d0487b80a7140e106427b818514121e8c48281292e3d332666481b712c2140422580bb01c644140538385070e0e241c5810508320fc450484e70f4642ac50393f706561d843d484c89993112c05d818d302a0e141c3838b24a6097c13095671daa24ae26094af097506de05d841901760a3c4d1892b141a28242f88a0f13f6185429d85450c1a06dc508c4f12a49255e20c80ba925702ec00e854523f609fc494c18d25791c1e1c28389018e145c1fd41b7818e5d0205dc1b71ee602ec4948cc927761c1c2788a0f14225fc44b1897312de1e5c495933712ad24ae91389710f6224ac1ba4db584264d52508d7f1126524ae195919912b124a605d81b71ee61c1c278892b14221eb41a789291156283c6648db506ed28461c3838b125a4f8c4558cc9142225bc4c78a272eba49e40378159146a1e4c18492f49423283c94693ad12c628444c1975d22ce285a9d6d28d266e5fc44ab53378426) (ReplayFast.packedGroup 6 0x9f44cf81ed064d1b6639d9387085224ec33b86fd0af20cac3ba8799042e149445288a11146239446d87330bd21b6419e8375001520a61c3838b130e4f8c4be46d98f021bf44b8895b06ba205436d88b50db20c1c30b859300165ef44b74815870e0e2c35986b528d91cee3c086fd0efe1e641c38389071606040fb81f90976104440a8503126625c44ad896b12c6085c1ae81590d661cea40ac3870efe0e2c0fb84bb03da1dd437e86770af2197c005924f067a2294499897112d623941838d248cbf0cac1bb44218cee00742a284210cbe02ec00582d5059e09f439489ff064247fc19144218f320e1c1c4838b0a061084499897125c24e1c273821712be06040fb81f90efe1bf43c08359082212ec4b1896b02b21acc39d895b0176239c18394968e771874a4e4729870a0e241c585790dfa1c0c38086ff09ce27cc518896d12960d0439d812b215a42e485d950d0861197e1c4838b043a0cec9279285114622b437e870111b621742738729129505be0d786770a2604a44c2816f09ea20d4518894b2bda20d44c284f50f3202ec00589cd069a612c0ec81f90322029c06389f302b60cd4135882924ba28b476b8a1282df04a43cc816f0cbe493c292800b0436085c1a68e69121d197e4c28799114622b446d885d0cbe085c394800b069a612c0c889e10be2276c39b8335265a27d2394c33b11ce2604518465f930a252c3808737066a0cec4a0800b0322612a0b7c98502521e642a3853b0a8a1504b0089b9135e085c3808525250a2284453832b227607640538217018e24640b783072d5505be09480bb0016265cc25835d01a606040b780f4835f0ffc0d7814b0cbe20543948835930a13d44d74815930a1e6433b801d0a8a1ca427a8a311296085c40a83070176002c4e6834d309606444f9826b04fa3cba40ac3870716519cb218a2527c6278a394c2d51eb1197e4c287990cee00742a2865f066a0cec05d800b04fa612c0c889f312821c0427a82171e6214941428725ad6e228a32fc2cf130a151c29d801d0a8a15041c4838b2c0226e44d784f51ed63d9c7a58f4f0cc220d41838f31017609f21ffc47b128506be33b844b0716250c24181af06560b2c1ff84291ed63d2c08a85790e02527c32f4579af764a1410b893287ff1e641c3838907164e1c27381f70efe1bf425d82f12f7625ac4ae893312e205643598301042e458a0d7c799070e0e241c581af1ea63d446bf8f551eb2140c2108933270e139c10b818103ee07e43bf86fd0f0212ec208896b07fe258a0d7c7990cee0e141c38389071628042148f6b1ebe3d9c7b281af061a1c94499896d042e1c0429288a11146236c2bc87328e4b0e1c7b283891ece0e147af838b1ed61e6433b82110a4a229445088a311ca236c2bc87330eda1c0451883af0db115e66c587250b9615541678f4b04561ca42bb8579116906be1c284291ebe1e6433b801d0a8a281c4a0895f13e6085c0c2833d1c2202ec45182810ff2236c79881af102a2782503c429003a151419880bb05023cc418782cf1e9528061c4838b25c24e1c27381ed0eea281c1988a00940f257c19e8a0186ee002a4ffc33f066a257a4fdc661106927ae072841093c31ccc4edc7030e0227ca4e2c7a50c7d26b6289851112e5268e30b8a1493031c043cd873692c307f43c848df8aae195cbca883b11be522a419c6c305dd202e16f97951066202c1df494389fa483c4824835822a0c3c15a883523bd24962ab855321bd243622a9036920b0e141c395c8911b0b3c7ef488180fe13f242fc7b123911f7e98687de8e0f1e64ae9470584c2094233ec2b705de0bb43bf888c8ab31b0cbee44fd870a0e1c86e44f9941e2752269c38907161dd43d684e7146510063bf87750de90f063d496e0877f15f4b61439d9ed243847b884552205072e16a82d903b106d600e854504fa42f419581cb036a26ec34d86f3071f1dfc3ae41b584325d9c19c81b52622275c4e1834b12b506d61c38289050606d20e5c01d0a8a09f42a3853b0a8228ec4ea95ff29ce5d9c05789f7069625c20dbd3e3145105864f493e31455056e278850309ea5a0206dd2530016088c29188a110f602ec9e787770eea036c97289d713aa274c30a90cd0be2265a06dc523114e233405d80db13aa28ec51a89011371036e1cc94b50a7615042dd8523114e233400580bb070e0e2c1b980db02b64f8c5158a27139624044d6415b8656228444c80bb003215041c383890716094c133806502c2056c0db861d03962784af789e28397229c46688a907120e2c35a8301117225544a5894f0e06240444041b7927a4f644de415b830a60dc0ad916f01ba10048fe89d682c30d6c1ae89bc82b7151c29d85450a820e1c1c5815102e212ec4a440dba96a14ec2a085bb00320e141c383890716422426393e30976094c0a881f704ce13bc03292f5127a252c1ae80dd2cc9002e06d8a0d144202ec4e2816113f6037430e815b12c20844005835d070e0e2c0c284f70a46228443d92e50f8e0e640a88a01083212ec50486c12245058620a800a82b7002c27e80db141a002c0ad91fb13d5056e05d89c501ba187406d8a0d001610643838a090bd21e8c4d1826b26920a6a005c0db141a058487b8a0702b6029c05d800b1412271449280d3003a151410d8db701f213dc3ee8961237a474413e89a304d6)) (q (ReplayFast.packedGroup 6 0x1ab4aba46198db61b7435a896c8b3f085cab74579870e0e244f5456f808e1a9c023838507161444263848a8943006400984a08a2b1e7c70844f9808e4f1400544d3a4ce240a250c4c7110110a61ac835d1385108628490f687ff14541c2838b0d4e55221b6c511008d0a5e1d78f388477086cbf441b78a8e14ec2a28541070e0e2c35986b512924f8c49f41b1870a0e24acf41af8a0648d20d2c79930a65db20c4c21d030f1e64990836e82df185c14541618c3a59220afc5a72359036e4978a1701a613e2023c0db02c2011c0b7815f030e02ec00585030f32084429288a1108a062451889cd034a04a40d789f3261626ba0d7c341035e278c42082af05b506be1a082b705b5069628187990422149445187f9031627cc1a0801d0a8a0dcc1ba827d03da60720c5c3372481062628187990422149445187f9070a0e241c5850709264e1c2738129030207b43ba865f0361061e28187990422149445187f9070a0e241c595c7060e28c4970850713ee490c249415f8a061e641088525115a21740af93150015057e0c285030f32084429288a30ff20d9c05d818b06560d040af9773030d057e281879904221494380818506ce02ec45481a5031224640af84191365069628187990422149445188db0e021ce40c295d3114221149d88287268a247c20c89f483170d9c05d81850e02140c3cc82110a4a228c46d801d0a8a062c19f827d2ba61ce41438f9c83170d9c05d85030e021e640c28189030e140c3cc82110a4a22a41b380bb1232057c9a589b283130d9c05d89d506ba062406e80d3142e10544974189842214944568387071645bcbfe8159036e279a0c3c2110a4a22b44cb835d01a645bcbfe81592c11057e4cb835d0c2e22e435986b52c11036e0b080470a061e64108852511461fe4450889902de112c0c4894b0e0206148fe818709b2243c06d8e052c3e002c1958cb881b72544281821102be0cac19e800b082a4d2c06d894482bf140c3cc82110a4a228c46d95d30e7200ac047815f083217c44a74189870a0e241c592e10a0e25042498337030604a40d8415f920e140c3cc82110a4a228c46d81a106f6044c0d3813b0af21ce48b487e50fd219e42e58883115e1edc460842f0d62057c1cf84a12311061e28187990422149445187f9030a5dcc49d404782de0e141c58047030e24ca023c16f070a0e2c023818712e1011e02387f300d72294ac2404782c205bc023838707164f8c2638942808f011c180892d1b19011e10b8799070a0e2c035849309e2149445288e5008e60ac289895c80d704a40a5817902ae2572023c2170f320dec1c2838b107e011c035818902ae1ad417395af27da05e436d822b0222153c12d8575009204a4013917309261f942788809106222bc2928e23035e228430c940e83130e141c5895d030f052c289849280d7196433c86da808f20fc10b8385070e0e2c023817902ae25740a58f5b07623d8a023c2170f32112c1bd8385071604a4013849309e2149445088ad008e043c09e87e51062061c0d2818b031206bc485806b0f6d06be35a82e72d4e1b6a0c3c37b07120e2c970850b12be24244ae81872a124fb2023c89909e2009c225838907164a2c0d292e10a16257c40a895d281e1b7c17397fd27da0a5c2b78111008e096c11d813d0fda20420d2c385070e0e2c4f195af07660ed48654161834a26b41c4838b02c206140c18a3325c227e20b0c955042e28ec3cf81a509e2149445288e5107e1fcc0b7844b070a0e1c1c58161025204ac91284c7092e4f8c4f4830105ce60acad7859f035e195c1d983b50d0e432c6b088d482c3085c3cf84f10a4a228c3fc88a50fe605840bc81771ace0c04032832b13d213f423e82db056e26ec19989f8834b25540b08a3b042e05bc1c283870716122c24981292b0a22943f98179060252844f44161870e0e2c0ac815702c105be33b816f12aa28ec0d29585114a23940d783072fe2002a0d2c16f1476255433b897307fe1e7c10b83870716069405d800b13ae0d740ee88e9035e0c044f493e314560564ac288a106da599406680d301ba24c450c9129279d0db61ae8a3309a64e1c9e781811262034c3e341dd915256120d7c79f070e0e2c0d741a58f3e085c1c3838b060e06940d7c6db1a4a1ad40b041a591d223ac454885d1c220db4b31832f13f105be33b879902de0ffc0d280bb035e07744998815060e1b6c47488a92d7107761c4838b067a571c2818579060e1bf438084e7129506be1c4838b12e20cf428185790dfa1c042738a30834b112c0d7816f07fe10843cc867707120e2c36c84e7085206940059697249e229445188ad11ca236c42e81dd12e228c419e898083bb07744998815060e1b6a0eec33d03ba2604183894a834b0e2c1c484e7089610843cc86770e520cac39987770f6606944a8894b126624f44a787011c220cdc1ae8617114222d435986b512d624fa0d2c7b306560e2c1c484e70f32151c29d85450a82085c29288a10e760cdc0d295ff042e149445288e50f661ddc41a8d250dba1b6c35a896b12db168c4f2496b870e0e2c9f1966b13e1239e1c3838b137a4f8c4e548358eee0c040b88835138659ac4de48358eee0d748b780cd01ba44a44f6966b13b91cee4b8895b12da25bc40a835d0e025cea399c42112b2108433b8729065600742a2833706ee) (q (ReplayFast.packedGroup 6 0x230402386c30d421fa44fa83ff12de0cbcb7348c193ea227c51b47e98f5e288a30cc01f0c32002c17c87e88c331b7400f442180260064041801f008e4f04005821505f2036c30c8265084120d619696e68e7326cc4cb87a70c2e14a494a89c48843011c9e0800b120a1ce42108835133e26ec44fc3312dcd10860238969003a151413f93c100161084c188787257920d62a280472782002c29d860d003a151413f81051f5a5b9a39cc38707161ce426093e3133a06244f44421808e25a421098310d8627644ce89bd2576278a39cc0470db352bc1bd46198832007a0adc61702b50dee3d496e2850302bc1358f0281271ec41ba82c7309d007e92980db008e007400f80bb05f20a040498618850302ec10a8a0f0502277448e80d50db203ea140c047003a024e11f872903fe4bc200fc739003e0064009807f106a007406d8545050213f402386ed06f60e141c383890716098441982cd1cfe3a5474c8e931d2e3a8c73a8e630caa155c01780930ba622062be81132da120d600c801300fe42d240ac89d25d215ea39cc73900e2246a39cc071003a036c2a28281123e1ce4135891890071e043af4739870a0e1c7d083b11f3d10a61da8fc4803f007406d854505020064009807f0a8e007c1c28541070e0b14129873900162054214891f12362464135883510060b7c7bc83b11ef5200e1c283871f660ec47d8442981b61ce40058815008e00642a08253003e151c162801300fe0074214975d00e2256c0658881132d10a610980db0e72002c40a815700321504129801f0a8e0b14009807f00e2011c3d8801d0a8a0a04214883524f2007400980cb1006257c4cf8881815e393416f8e529007034c13589590306200a41ace8105be39ca40ac019003a1514140801300fe276430c891d137a20544ae80cb133a09ac0578e4e902b14ec2a28351044227a49e3899d0c1a279413585f11d151ce617c8619123a26f4399c89d0db344ec45393f481b71b6417c80db0e721ccc48e82150f4e4fcc453913b0c3203ea399c7390e651fa620c89e48e731b6492987a72d72011c15b8833047e610c0fb88ad10ba00742a2827d06420cac40f415b84660a7206dc6d906060be402380db141e056c06a89dd130608fc15b883282b7056c36c82f9123a1cce36c82f9083227943d282150a5222b442e899d29ca0dbc4ae91fb13d115e61a3821f018e47da2acc7110692144444f415b8db20be410a830301b6011c36182b72cda20cc11f899112261e6c20c838707164f8c02382b7106608fc1c492e113121b0cb3689910026263c0ad94d709fa130429486a111461bcc46d87752cd60cac9d8897882b714ec2a085be81b7011c39986c302b659b406d415b819a011c00e8545070e0e2406980d5138e610c15b857881b7011c39986c3070e0e2c9f181e5019a0e24970815b01b61ebc76b873901ba260c2ac85b90e7734c43794739808e1ebc4e6897b11ce13d42dc924f0de622843508899253227222bcc1f708221e0496a415b808e00744eb893101ba610c15b8a1903ee15e441940db8e66011c00e815b01b6274cc2182b701ba07dc4198a150af315e43c08db90651056e02386c3019a0e1c1c4891b02b648d406e832b124e251cb3540db8e660e2c1c492e10e72273427a841501b6493c45388cd1b5e265a39cc0dd0c2e0e2c1c492e1008e610c15b81f7106608cc20a8a1309ea493c91a88a1065646f4190826905311cce4de80d301ba247420a89dc8e531b0c17946dda782011a36cc00b06826014023465980160d14bc944a18d6a128227cc6b505f61b6a267c77f0ebd1286180962881b7036c4d189c6880b1e742d1916486db0c1c0dbc2152de906c63c384ba81eb107caeb4047808e13244a140db8c2a18744e94047870a06dc0238511071206c4a5a860907f6029c27c892f06da285c3b580db01762754069835d12a2084c2108a31070e0e2c25093e300e2279c07a81570fba44ec3e3887b114e1014267852286db06c420994b4836306dc4a884f9125e084c29488a7227606dc06d80bb13aa254427c892f0426011c4dc823b262202bc51a80a712e218240d840db836e151c29d85450a82036c1b695fe81b713e40db86d901b6196236cc1b709f224bc06a865986ae0d9c0db8951008e1084518838707161e9cab58d8d27c60ffc51496c512e115be0c6981489f306dc2a3853b0a8a1504aff81b712a2085c27c800b0f4e5ae41b6921a89f34f14023436d836e011c19c83ff12e106de023856f06da06dc27c84192b0a2294472838707164f8c3cf83850c32055c180859f02521ad436d8677308d1866038891c89f3011c1c3838b0ade4f8c1b681b727b21064209891d0f3e0e141c489dd0a2218241fd80d5014e3f1a0dbc047070e0e2c2b793e306da106448781b7127e186449a84f90b265abc9dd8d8c8c3316a417f96ae89f30e1c1c5856f27c60db420c8019002601fc32c88a72276243c10d854109f2283c129826689f3243c023838507122514288860901aa0fec05380f886db15bc023836d001613e420d86192dad197e1a7875e8cb35614aef890e8c3314ec1c3838903de07c4b44841089f313e41b6c36d070e0e2c2b793e306ce36341c3838b27c61e7c1c296b9114a239430c8677092604a432c893f2bf6253a32cc21d070e0e2c9f1879f2ade05440ab84bb12da) (ReplayFast.packedGroup 6 0x385c6fe89eb089613c47178557144a124c6c194f322ea37bc43088670222195c41888c9093254ac1808684944b155c6ec97c513d6112c2358e27144a0e4443388c905a656043978e0e944b5f1401680291ae25f246a747058b0a1c12511c419010927d6102820103ea07f44fa4a219aaa0ec470e4a1f9abe1cac6ad4a198b0a16fa50bc3ed03a528561f68d728cdf147428f866f1769284e1d88d36942313d45a74a0f8bb61d5c3064a0daf22001cbdf4a0b87da35da504c6570f81281e28e851b1bea534471c4a0194b613d452b49ff8b46169c5a949f98aa200bc1c849f7801a5e6a4facd551b1205d470149f3876a38fa4f8d4d11c0127b66d5813693d753dc6ec49e99c62133471a49e78296612a4f2c9d90de9278e3cc92f6857308fcab0822d045e0ae42a3c943130d0b8e2a3966b05e21dd417149e18c02181c2a449dd8a36063434d87a90e1e1d6c3c889db8c06182c4b649d98d3e1a3c2a449d786be1ecc33549d58cae154c39685cd0d0e23548a6883104e5274e0ba9432939b044c22a842e8f83155c22c872b0f8223824e5c0af27552726387958a938f1b0437a49c5841a02bc96c40f9843603e24e1c7a30c7d02ee1d480ba937b1fe4bb9482b84d620ac98549bb8ab618324dcc05f1c6d26ce3d192c48cbf1eb4353865e935f087c0638513135b25bc0e945e58146179413e49a58d3613124d1c0ed0041267e19c9234933b52f49024997830a0844593499184364a0a218c1130861263e2c2858300c6008231ed5cf0ca1161e2c3974c803f18f400f400b801660a234bc00b0d2d2626005984c930f002c9c4498580165ffa4c1c00b2b61260600597b692ff002cbd8497d80165e824bdc00b2f3d25e600597d4832f002c0cb497380165f5a4b8c00b2e8525be0059346827f002c09f452f801614ba302c00b0c0925b6005976092d7002cbb4496980164b9a4b1c00b2f112586005910092bf002ca75495d80162ce24adc00b2bcd2566005959a82ab002c0aa4955801643024a8c00b1b75253e005913e9297002c722494980164ffa4a3c00b18e1251600593929043002c4104943801647b24a0c00b269924fe0059366927b002c915493b8016484a49ac00b161124ce00591c49263002c8da492f801644da496c00b227123fe005912c8043002c01045498016152247dc5a3281117e639585f88faf23fc39587d70fb6232446386870a6223ea33fd481118619fa32dc65b2359249e25e86f486d708541b5491f83f6258244dc21111351c1e10887068cb31e6c32c491d8c2e271248dc217301d246638796ca92270874bdc490f8aba5c6241ad5b31069242e3d396b892131c3caf949078aae4fc215cc163057124163d396bc91d70d24b8548e78a0e58aa460c00b24a9227e0159220913b084491c489b8f324d92448c20b2c25054e115815290970d9c42546418416190241ac5df230520a610591dc8e7315542fa434b8f460d2a137c31104de0c4a171c1ef06ed09be13782e28dbb169431f46bb8f365db232cc331217918f6449923282f701bc0bd461985de0bb43bb889a8a8f1dfc3bb83412c720c922a2c39910f6224420387712ad9150625193728a7700bc2ab91da89fb0c9419085e319b9108637286eb0f21105e35f859087ff002c38a87192f1106b60d6924c871705ac366959d271d0e260ba8e9a870f1e949544385870a3b0c1d990ae870b0ec41d78ecc8697086c98b4235876641ea00cc07f04cd002e1c2800b070e39bc005838500320e1cbcb9672836b1e9cb7640f58762351a040ceb9075e3afa023c3b1076a423200fc6bb01e9004e32593ea8017494c009800b003e24ec0c489548027004c00f894f0c12011c2dc801d8f525a1432840138102002c10c80f10f4a18cc9fa96e7114e22b419588cd10ba004c2f494112de618f4307801d0a2e0fcc1c38389224a036e208841a803b105c50789a50672258a009c00b27ea22b442e88a722760864b7380f1008e1ea438f86d1003a151420d8a0f04fa004c7d68739132e164c0da889c802700742a2827d00164fd4453913b01e2004c05380cb29ce0d2c4cb89df1385020600f85470a7615142a080812c0102ee2c993ea8103011c3d4800b043a5b9c41a832b01b6020407191050d36600a040c00b0f4a5ae4456885d043a5b9c19580470f5200742a2827d01020d2c38884170c2e1a6cbfa92f88103007c4a0400b803e151c29d85450a825804040801f129e002c02393c1121e02ec49e823512824bac478893306a2255211ac081003e253c00580472782243c05d893d01a6185c3d886592262255491e89328103011c00587b1003e4f3c48780bb00160e2c9288013008e1ec49e780190102007c49e893500e6011c3d8801f236239d40f782350e5224fa1c5c0470f624f3c00c838500260e1c2dc807f27d5036e487801f803e036c023838b042e4f0400582f913b220d44ce438b871618cc00f80db008e14ec2a086c30dba002c10a830307fe16fc4bf837b113e26421ffc421070e0e141ff93ea882f265ca72895a87ff007c1c580db0dba002c10a85932b72229c46687a50c6600742a2827f26ea1ce4b73863f065a185c4e1438b803e1b7410b861905ba108400f80db003a151400583030f4e0e2c4c78829082e48040b0897b04fe4aba1c5c217008e13f41c3838b27c6130435086c30fd2)))) (q (q (ReplayFast.packedGroup 6 0x13040fe8e3f0a3e147409c94cf075e15443c18a39005e376403280f51bba112c23d846513f238bc713886110d6219c32a811311061fbc4649489093227348b9867f0d091e0e3c18dd890cb195444047f1a41e04e23c4c301077d07f60fe8dca8f0703d4a668ddc8ef714fc29c85be891b15f44574205830a60da09cc139091a1e0c6a380f51bba1dec28e8789040a131c23c86f31bf65f141d88dfc8f071234225813901ea37743bd87891a82376423c846508fa28b451386f32f8a379c3c186d11b96155c4e98dd48f07360c1d88d808a37195c16f952b10265222246c48d242a3762246c1390f121deca7b86f4827304e471f8a290a365f14a1e848c8a3704e471f80f51bba11ec242851a82731e0c09c87830a3a50f42608e1c8f0714743f883b50f051fc607a8ddd08f60ed46aa47838982355233fc20b0fe119beb0b85488a375f14246ca211c51080623c943c83fb03d41f48ddc83eb158c507413981ea377423d84851c3903d607a94d50cde03d471f89eb089613c451c8783027219fca7981f5092a390c4fa8df10726044432b948911aa20c415982df2f8e28ba0fac0f50f121dec09c86f32a6504e64f595230f0603d471f813904b228e433789eb0896147428f89f503ea387424689f905be218440483bf299e38a20fac0f50f12080409c823305e6540c07a877b0f121be451c866f0f0613c40fa81fd0a360fb41ec81d31ae627a40d48bb906022e023c1c0f5147227ac278851d0a361e0c43284952e6a043416a888890cb147443284c6911303d44f5844b1c7e1e0c6fd89f910d61fbc01795211bf1219607a89eb0ef61e2435086f28f0703d44f5877b0a3a1e243c18205840a08040fa81fd1c0519be44480f513d61dec28e8789142e19bc6a68d550f0711fca74466f81ea19bc09c8e3f142e53544328783035213c40fe81f5014e074c4f88dfb04b227ac22580030fca2024a8082cf1c2e27cc6f649f18a3a147ca80941f157a2ae41cc8e288f0719bc3c1941f14291e0e50b8dca8cdf03d443294d5142e38fc4f5844b09e208043c4866f1bf6124c71294f305e237b432b948911aa20c4512466f81ea38fc4f5844b13e219bc3c18a071416153c36b85030d11281e3c1866f13e2282c4f580f510ca38fc225854f0dae522400186890caa195c3f2872f0e5620c451583f7140d1e0e27881fd01ea53540fa80a703a61dec3c1851b07d61d6c55f466faa0203d443294d509e21e0c3bd81f503fa382c6fe83ed1ad6074c0d483eb0eb63824395866e93e303d443288dd0fda28d451989f107da35aa4f8c9eb0896147428d81a9005604dc50f811313e237a251ac8dd0fda03d443289eb0896147428d83ed1aee06a40158137143e044c6fb94d11c7528ce46e87ed11aa20c44f580f510ca112c00181a903560fb4515c0f510ca38fc10087891ada0b1c1788d69144b54ac16f9211145d285e07a8a17005e219250bc0f529aa27ac1c684f10ef614743c48a170de6131c24a4a1f93d6112ca7f4a1781ea219471f855113d6112c1c8886b0fde000c0d582cf29fe0b546f5448d93d613c424694f31be127ce16f83be911303d443280f513d61dec3c48129111227cc50b94590de5285e094888913e653cc0fa8201004e03d471f89eb0896081428e81fd098e37c4701811102760ed43f68e1d11ba540c7218657291127ce07a89eb0cfe27cc70d847f1c692226032812901ea38fc4f5841d0cfe04e412d8889099a285c35080f51c7e147426394f1076638a250bc0f513d627cc70c847f13d1222607a81390466146c1338ad28cff03d44f584f10ef614743c486f3098e123a07ac0f507d6483c6ec89eb01ea120450b867f1456356a33fca251bb227ac07a847f0902483c50b8a33143e222433f8a3507b2361233fca250caa37644f580f50a3a483c26386d10896354491f83e51a7619fc6994a3582ea0f646ff4a339c1628ec6c84a1f942e483c6ec89eb01ea120423f8a1f14561cac70581751b2128ae6c781751c11285e6ec89eb01ea11fc3bd878309e21d6c0fa848103fa146c50b8abe944b37644f580f50902483c233847f2f8a13c43c1877b0a3a147c7138d871c02354c0ba8a2b144a1d6c5958399166928ae6ec89eb01ea12042338d871c02483c6a9817508fe38ec0fa84f103fa146c38f872b157e513c71c48899bb227ac07a847f0ef61e0c27885e90eb61204be2851d0a36147c2668d131a4e0e647178d830caa358c44488fc944b0fac07a4a1390da220c68e40f593d628ac0a58dd9090603d47128dfb09e21e0c100877b0f12146c50982cd05a60bcc6cc8ded0ebe383416f872f199613dc5c340f5a41e37644f58a2b090628945198a2b01ea284e01f8261238103d65128a1301ea27ac6ec8a2b08d6289451a872f0aae27ac22582cd0762354c6a1958105be23544189794946b28ac51282d30762352a07aca25241e03d2515d20f145528c68ba8861106204445184a2b9b9627ac2788a2b092628945168a35076234d251ac0f529e628d408883b11a8528d651b8a3513d6112c3f28861027645d451dc1751abd28de4f5844b1a8637dc0ba8498946b20c44f5844b146628c632b8a312a5528ce1d88d5e9463155c8ba849910ce0c04a314a2d945a00bc0148d34945b36040138d4c945728a46ec4a259bb22894514c6ed144f54cc6ec4a25af8a) (q (ReplayFast.packedGroup 6 0x28bc38e4ebf898e3afc2644f738f5619427b8c2c7065206640ca895a9edf182c3018e429ed70654103811d06513da630386011b2138d600a8e3481eb1ecc1af80f526665a327b3d17d26e50c6e18d827a9ecb19ac901463d8f5e18f27b1c77712a93d7e4dc83aa9eb33d6450b819e9eb7087c0e947538e8e1d4a7aad45503e23d527acc10701fe081a7aad5f10a7a2852793ce430f050c5e3bf831705e13bee02c825092e300544b84e599df639641da8f269ea726e41d34f5180e229927a7c53f24053d2e361837a9e631ea45074f2f80824512792c9d90de53c8e25196909e4328fc17c8a5e97df0be45f74f1f93d60942781d35927dd3bee78f8f230766395a76bc04b0ae649d2544ca97148e0be45444ec58e2a15224b8c00d12e13b0e99986c90a913afe25284929d73132489084c0953f51146874a87950e2a7cadf8a449d6b13cc27f8d089d17085c5224e898cd6124a742c6972b9d3a0e8fa83fa9bd337a47794e8194623bea73ccefb076a446a739c12324051d4e3a987829cd314441fd4e4f802e604a0e4c1c90449393622f845d21b539162c383a89c871b2c36385489c7f065c2764e3d84fe38ee2a182c48bc317843c14e39ac22560a71bc3f1092910fec0c82a6887710ec21f84c09c6b006c0b64e318e8a1d443c146718ce21c72717c4a90f0538ae20983a89c5304fc3b04e27867e2c92712c6b905b5387e75a906f076241c270ec18d2c4d386e16f97708963017c2584e19a572131a477c3a72a7a12ac47782069c2f23fc4a480a49c232e6c1998cd698ff31fc17c8af89c1f1b5c8594e0da9da04f2705c959064d10a67418e0b08523a12705c3af07623a2200cc22d00313826b5f943c9c0b1ebc4ec8d9192da1bca1c2c3851b22429a701c37306ea07c49914a8f951e0cd45504e018ebe1dfc2c889308d9f12943674dffaa8a550a6fec3270e3219ba6fdcde70efe0dea6fcc7111bcd37de04c84fd04f1025e04b80ca9beb336419a8d0e9be307e40f8896b03a137be2b295269bdb1eac4b086509bd736343064de982ea3dba175c2331b2619b41758a2f0a91379e34d8ddd8f521d726ecc2770cdf08bc3374971802e25c26eac4bd26e5372e0fc81f103a936ee3bf87750de527d66dd833b06722ec24a0c0e306ca030c0c8960d13ea250402e892d160d36ee680833f172d36ae02b97851c793666a98833906762d526c7c55b0bb6363a6c8d0b7076a3b126c7c60d06ca0a842c285bb1b1b25b44994d8b8e92198a6c4c4ab074d361e01b931a9b0b160ca3746498c8619226c1d7f906ea1ec42dd4d81a2f2208a6bfc9d92b9d27cea6086f70ac625b2324c5af0ab619244f98548996b33d465a8301163135de3958731201935cebfc93c722f2040a6b8d17901952b9e56e8adb15c621f45734d6d94e229b417d8a7a9ad7412c8198f191a6240f26b4c92d097535860cb84ea9abf4f049e485c29ab725f42734d55802e516a432c38110c92c1e08e816c81fb333458380fc95df2bbc57c4cc199ea0be46604d538e520bcc2c085ba9aa33fd40d48f0690cb023c2e5855310c9353e13291068a57453ca3d442b899a14ac296947b229610aa216c86d11065e44003842c9a9b1b04b014d4b86fe0e0c80f4d339fda3e047fc82270afa3fec6998ff49a8f41043959046941b40847c5857d1419350e0c683548453518411487d29a830cc45ad44e589ca247a2fdc5cd0bf531b66368c5d185e21f461e4d3b92fa13b2693c72b1a4d34de2e583810aa619548c791889a6b364c1138de31b9e376c6f285331ba5147e4be851e87ff0d841ff87829a673fbc2998ff091030dfc4404d31822606a40158a130fca04f2695c6551ac5349e0d4802b2a2d28368229037205a3e2c8209047044e14ce2a985cb0702133432a88b30a6621d44438a0c910319542a9808f0056172c44043d1832e0f440524d2586be1ecc5034d1d8332332e0ca8020896312c49b0487f90fe479a638c32d2dd12e06ac291a9234d2d3e07480df08352ce6c1583b32b5d2cd6a6486729657085c03a93d690771e7c10d8073306919762dc87e92b9e1afc35e89e128190b8e15b834105c5013638482111206228444c91af0702061426c88a30ff22114452883f06b21e7c6ca8d6706260c4432e808f025e04ac0a9942122de222c026883b27da5e52584c55b2e412b4e3c189b92a69017602e8059040d273632a89cc957b11fca1e4a5b863a081a52bc035300d28ee38883450ebd28e68be9456946f027c1034a358e060cdcbdd4a33a09e406c1da83af1d42591481349d79e2e3c2c1da83af1ca2591478640f581ea275a4dcc0f51371161e07a8586884303d42104a2f81ea60b2516c0f5308928ae07a983a8e8703d43a14a2981ea50ea513c0f522b5289607a96788d7303d435c4a2181ea436250fc0f52e95285e07a967e8cd703d4335466381ea198a50ac0f51f81283e07a978c941703d47154a0781ea4f6a37dc0f50df519b607a866c93f303d49d749f581ea4ee2410c0f51041048e07a8122927f03d449f49f381ea4cba4f8c0f524ed23ce07a88f293d703d4906493381ea24ca4f4c0f522d5222607a919e8fe303d48ae479181ea45523c1c0f50f21081e07a82068cff04c498f451f81ea19aca8a451d92da1bd20fec0f513720ea209cc0f50e7a1d24301920d0a9103d63f88dd90a3a) (ReplayFast.packedGroup 6 0x14c2df97530e5214fc88586a105b22794901890ca2174054823936713ca480c8855367a08e40542aa844b29364784166886728ca3f7a9b2d833010949768c295c8921b24347a0478fa4ba30cc17e8ae089bf1e3c1ed851909be5a829adc1b515c1137e25384dea6b3015ca9a46f18efe1dd43785357868e08929a3d34728bd4d363c387810cea25429a5d00d1e6e117c7fe5349a40647329a3d7ad0935440e80282891e252f9e2269102887310e46ad4acb959e2f9c17c8bfc91b32b2c1988ad88fab506405a87d511b127964f292d5196e0bf458d53439ff63cd422f8fea89bf137c9415337a8321a1432a8fdca667411c80a845920814cbe29c860ca6472f345eb8ac717aa2f14b2d8b40a6434c845a049ff93fe2ef42d48b50a6432f5c44d8bc6a63f250c155531b9e1600ac79c53178b4e168c601530b9a1a226c66b52f79fe23c1c7f78ff51a623cd2974ce4312d14b6e0f781d087ff1ebc1ff467f841619fa09cc60b0271274e22b89d2932f13dc4cb4f558f2a4b6a43cc21510f1385610a8e14853f0a7c7aa4e1d8832387227cc7a109f114ee22f853a91f71e7447d4d578f42355a954c02d29f12576366895c97d32fa46df47158e2a4aa251dc7ad14754b9e3cf91d693d708cc4f552e1804e501a96dc3012cb121e630b8878a5b311a4a2550dba4a63152182c3052e053d7686d90e108ba3d72497c92f05e12ffe6078bff060e2b42845ce4305e5420e277846d1a753af6841908b07623af2663cd0116660be4663498f8b02160c26484c7125a12ec21b898e824304841034be99b26095c69f49e597d22b424c2c5ad0f5e26144f252d586060bdc58152d18f5e1bca962d3cd2e2a020c26389f10d0256a40cf52af886a1a02602cc0516492fbe5f78ad8a5530afc19152a5ac1624f2302c13f0c094a6e49684b6a53324f4869528d80f623fc49681230975456e297915a8e4b1e6439285248c0b1eac3b0947322b500762dc860500394a16bc2858325720e92026c4f700994a0e0848101040d3b0e761878293131ebc4c4527f98f20cc4623523fa47e2b8244dc337113546d612691b5049549de3128588a4eb30d462697cf1851030e05e80c30041499e26384c908d64f8a7bccf7915c1247e0c9891ea4bb0c0c17b8adca4b30cdc61f5255856e55a2929cb69067a31e2928c32f29214936388915aa4870c0c0da4c61a572313a26ac2150f420dc40ac8e150d66135463052418f021d8291fcaed06622b7a91ec141028e00827bccaed067a2aba48fc1fb123e06447bc5239898e1b34aa852378d9a12fa182c30518aa0c0c5754305860a554a8efc96f23bd35fe5e48ac705f22f12302c6050d7e0dea61bc61f0c4235fa351c6a3186d48ce119824d13d7364c4f54c37ac5a24f21b5cc3706d5335666a8333172d48ae7cf83b51cfd48960cb84e89a63114469851a3a3462d32910c1f7014a24ba90dc32d06720c1c55a51fd8e3647f2602cc0505fa32fa4a2ca0b12894856900904897d32ffc17c8be8a4271e440a752118a0213fc5aa520d82d655cc2a452019d3a0ecc81151ff8d9216428fec4ed09de11949014199814a25bc0cc8354a3e31a5c3ae4bbb89e62eea8f6c00d002a4d6c118432986aa0adc194438b8716131a8efcd1d06a90f5e29a853f0d550286050819707ad274e01389d28beb1cac2fa5167a2a20e9400684bd2285336e2f1827a9713336c8b38b89066a2e7a8eec5e30f0547563d78989280a194437991d18c3e27628e4c2791c6a28928e2d6e9180936264dc8d89040d46d629a946aa33f0b1c7bd50f584f609e429b800f04613bce77990f5222546761da8ea0a31f402474883b51ff946367cd8ff9050a3fa28c1cf071ff20a247f451739f5a594c8f8516b898e401217ac16b0d9a0bd28b3c32d06762e4a8b1cf0b05063e7a66dc339067e0ccc66d515d84f609e429e9666a2b71eac3ae51559b520a146f1514b9e2e0a0c7d551459e2e3c2c1d78f0ca27f3c5c144904ea2730fac9f55137821204140aa93d2852f3d1414b8f3aa263124c264512d9e824054894d0471fbe5ce451851239f16411c88dc51b1fbd094ebc18252a20b3e7c7858287203544062a8854d203543f62b685750ae60ea47c350f79f363fe41438f06a1e73f84826908f207143be1a494f494bf0c241808a5ea1db59c41aa50df813e55e286cc7b1238246c41a08093001e07c492292f09a4b5df42e0897b0b0634948e995a90975435e0388a66854f119ca1e40e786ca0aac1538a2701ce5dfa744d3850835126622f84988d9f198c74440f58f660d7c4be84eb0f0603d436750d38bce15223e7d4310f9d433e04f827ea19b156c7e050cb8ac246fa36fc79d0dbd43062ae8741143d0e76248839d03d142f604d8410a177156cbb2972f0ea21d1450f451f8a3e1e0a85cc6c10781251606f8944976f1fec28184f5176d42de3c387790de942d63668954a1571c5438c8982a14f60948be4ec58b065e0a444c3610f0622247624145828a0082847d36f29725082846c7150651204e40988fc9f631dfc7d8508798f62bcc1808c929d83421c76083b1211d4226b6a8126a0f71eaca6f50718a065aea7e3c165024d3f161358cd69ee33dc41aa4fc1945e18327d9c41519e52e0e36b8301199e2e0c51a8cae8637178c18d4fb18bce390a7c0d44709253dee38d95889ef3))) (q (ReplayFast.packedGroup 6 0x457cbfc835f0c6642148f582d317093ee67dc85f6970b3fac7fc8f07262e2d1ca638b84a3d743dc18d8e2f2ce542163d984132362088420c94fb22a259ca5c2c5cd1fde17947cd42ff85fe0c2417e8cb1170a226c6684eb7815e212e4258b7d156e0c045ce4407872e26145458cad0fba44ec43d88a727ea4fccaef876b271a101c67a4bf3836a29c211ad085046a3ada5a3c02d0bed2d16a3e965494bf0bbc1768e4303fe176491049ef869e28fc1a0834f14be2d1405789ef168e226c5f94b4596a60c045a24b4b94e229ec1838a40968f4d443ee913b10f6229c5a592e523ce2f8a5a1c25524d92a4e5a1826b168d27be1a7834113dd2a3e547833b152546062c88888960f0b6c08e895a94b72c1c52d4a5f94be299a549caa1065a2a4a656c21b26224d44646948d19312ace1c18a4382264b822e2d6e917910bfe52182ff23d62c545618af90b8a2cda521cb0b1566290c65680af0e0d28f610d821114790cd619f8335168d302e1998cea97230cfc19a8b908e73460439c4a118a0628424f7cbe317f629a44f78c0aa83b5184592833516192d2e5a592e516852ffe5ff971716360c2467f48df85be237a9fcc6a12879482e74982571f09464e31289869de3157ca0e4eefa8fa1e3c7474e49807e56d2602c01728b12fbe2d38c74944730145f78a229c830b1c8be471d8bc61c724c2d7851c9112c625884108d07440c82246598b06104216bc98527f23bc437b91e50cee1a8434d868f23262b1c5e68bd7042e13fcae688a5115a2254447885d0cb22f2416b94930f1e441c76a83970d0605d40b8920b02623bbc773849d16822f3c8538e408d07118420e917126e6105472446598dee1a6c5eb86a1179a2b1c33b97eb2eba2f145a08157146a22445e3868328f90b5e5e4869b17ae2b1c52e8ff3071219643c782d7178e1b0cb3551939de24fe437b983d23ca607c6eb89851cf6441c118800d26061ec48c9878f30124dcc76a4ef1930a3bc41828ff29de34ab49fc898528b62b1c5e98bd50f46168cac190991de22284abb947d05c64f141478bc717ae2f0cbef86172c622f3aa2dd2ad27f2261473d9107232651a42d38ef128fa0a3ca2d546995d20c2463a546792ea25dc5a08bd71ec22f1aa2dd4951da94fe695691070ac2519c2df52ad930a1064a3e8e9aa1b34364c0243899fe60e247a051298f464ab2794d47d1d1d2616a2d89851e52441c7f990cb2f9a44a27cbca070a913aee16991289c934ae41d28e490b160bca73dcebb27f23e5c73d4acf8c5e2b3a4c2d1072e9e51a47f985ad130a150c86597cd13c244a67a08f13202a4114144900505aa0b1c8945469ae9e15842e094678b064372a32c6c107554fe612c82571de13e5e12e82571f2d38ae20c94fb1c552b3e07782ac955b144c0a584948d8b150c362888904fd28fe51f8aad15b24fe456752c38b0a4b0aa31d2b922be5ebc476546186760cb458b545ba20e5d3aa2cc015033e0172558cab511e22ac2a2ad01b1ffa0a24785544f9d2651167518e6314623a32a1dd1cb04ae3dfaa19d63b104d50c62b491bea14715442aa90a29ccb00a40178e64a843157437186e90d363f02794c5610b86442c79489baa82315742de540b8be22cfaa04cde70efe0f02a03c1f905594ffe08e82c48d131e44b0346838682217a296c6890a5a1a0a9f8c859119a4f920a6c03f046105160a681448bfb205c2fe97528b1b45c440b84b3096a16342fe53e58be218ea9edc93d2c954f5630b92f8a79317c459053b981c657c29d8c47d2f51332e191832504ea332a5ddc50109fe2eea9d7c1b518a54cbe2a1932ea75b343427a8d06a7571e649324b718c2e18545b8493b823a24ea48fc91f03a127d64fa8c67189a0cf45b052db83ee4b6a01bd487006d4ea60cb84eea6d749f408e82da9f631e1c7d84c3baaee0bf461d4121a0363d1c7f28a3120a5047608e81209c234dac70896f6a74b18842c8527d8f161df437945a98b5249f29c9c563145e1cf430653899e72113479f5387a02a3d0422d9040a6df5b6482852a9a5523e6a98dc7a90de517862ee85e08faf11743eb5317a63600bc0168efc93032604ae75303941e3c7a962c3630d8628ba2d4c5a9262e342a93ed317180149763b79302a3db1ea46c84f2992da0f02793c7a90ebd37360f884109aff0d8c7934bef86060bdc585487996fe2e5c55d8bad10f22dca5f2cf29034e3db2486c18d0e8500de01b97f106be243404293c1279e32e41118777068200d49624a2397de301201bd107241e00da0c0cd7b1b7a020e22f8a30806f00d404180571afe535c01b80530e523734042928303021054b898a2314ae1e3cae7897123da46ec8b98fad058e0b4c92e959115961e8cb748acd17ca2f64ac1821706b6055c06e927ca30b4a448fa87649aff00d40418057006a470473749478d86251a3c7c78f1afd00de4869713230a5c3c01b93d529ae014c9b7923911d94dbea0f82a7040250f422583d91a6546168c288ed098e4f9495c51859446170c8c28e6e921b441c4865367aa9e564cbf1536587b240b2486c90d2e2602149e680f119720a3c1a082791e26411480a8fa7005a0a1ca3087db10d60b4c16a973923c1497612c8f7f9efe3e14795853b1f25442e29e85370b7d2436b898a232e2a49742e186d11fe64d947899045202a00d4bcb856129ae) (q (ReplayFast.packedGroup 6 0xd8c30392c50ac624f42a4841708263622303c7af0d861bcc33486f912f21a74260460593ca018c0118e5d083230dc8ea87af0c12181c30084131b221a8434782d504ce288c3c7918f0676181449c8acb13ae2b32302cbe90c09279603187af00464754bfc82d51ed11afe35f946493af1e6449bc07124c9247e19d93b291e72bb4b078c5691b301c410d92812b051c7655782f916b11b960da8c568c3756b4852872f213d18162f4867704aa39ec5a18a2313ca392421086e50dfa13fc3928209123e5a5a2fbc33b1589171e18f871c8a7747bc61380fa8a3f5ba4570436f836a2f220b1ccdd01cf17941fd402380c6039c39483630b5a4ae43d7836f0d861bd426081632d4620cc2d982b70576258c49e88f3141e25f401182c906aa144c17f402380c6039c1b1836f0b5a1ca40f781f725723d7c3d786c30dea130422588330576258c96285e10b6607fc49e851f141e178c29d88f30b8e0adc2dc8633004647048df92f322e6519a011d20b0d9e47048df8fad004617dc9df453b8c66387c69983f121ed0dbe2dc86ed05ad039e03185b90832039c1af8be91bae1bb41b7832b1b7e24e41af8d3f2dd21b121b7cbe906be16e420c8dbf1272192c3c2836106be379c511860500e22b3446c8dc281cf018c323864b0b720b5c513861b06de14ec37383ff126e0cac073878f19b6472cbe68e191f7205d4b748acc92733c8453049378c36018c20c86470b72192c16b8a270dce0ffc29d836f01ce336c87b8eee86df018c32385b905ae1b9c1ff86ed0f5e0dba438d00d20161cac80346cf9f06095c748416982d238ba362c071159914ee03185b90f5e106431997f923625d749dd8341255a07c437386ed22be191c325878319b6186cbe682c70d8a1b3ca3e946724163a8c746853b1cc51b3e20c91cb28763ee40ba8413147d1b1603185b9083243dc794461b80c616e486546059a9235743968d5886df4704be680111c490bfe25e86cf271503d674e90230762405a031c6c5083218cc0318267255a131c95c88ed27765764bfc834101ea1b140318267255a131c95c88ed2ff2518c1b787b3236207b4aec93bb27d60e5c25182fe87a73c5c1da8e5085ff106447683410bd20cac20983dd07de27bc27482fe86df1b140318267255a131c95c88ed2ff20d04aec93bb28c6106431997bd0c42188cb3093eb146638ac4eb836f01eb2d1407a8c3b0c350dbe8dd91cb050e04861da8f9e80c71b14692935300c60f4c26392b90c9608b4a1c84c9098e0dbc19582d3058e0b54b7492a50c0a132422584191516131c2098121289e01c458c8b2301aa577c45088a7237a44ec07c80af050e212c994851315e6391c75f8d448c0b193c26384c90b5e0fc475f849311125b5421a91dd2326181230cc095217918160538419151616bc20983df195a4a6489d813f114e18621b7c419151613243028619114e22b489d885d06de029c05796bf10950dbe10d931101ee03e403880cd22be2bcc1b78afa8c33086c9fa8529080f1e6454f43d380c61b141e9943921ba104c94243d380c61b1486e8f8b0c960f4c80282d307123d0480a82c705aa3f7c82397392b290f4e82284190512104cbbb840680c7192c03140f594f629041808a6c80c703d46a584c72572132430c8d25278e07c40f781ed04124d4cbfc82d32bb216bc2c986c5083218cc9dd8341058e0b548448e070c3601c4952849708961ecc1af863310e2018c510895b0a920f4c2e383fb08ca24dc7698e771db2386c7534937926e2d1c7408e70926f392c7298a311cc121c61cb84a30772124c43884f1114e148a30dc93915d624dc5578aed15be186caef4e819d023aca6a5d7f905a61b1416382d52259186632580f52ff21b1430c8eba8e731ce44704619899203d4bfc82d32e3a1b141a082c705aa112c2098121289e1864c068d4b20ab3c2c1438f9e9a97352c1438f2d14623e626a5cefd14623c1230cc44b0bca457413c83fb011211946a58fbf1f0a404c5218f3881eb34949e381ed26a65fe416995d90b5e1b1420c82d529f64eec16384130c320ea486e864707e203d4b9990551f7e511282ad0171f6e2afa7dfc3b11e7640a45188fd89a4b1b1495684c7257223b49dd97f90f6646c41a081ef0ac234942634fb99e8e3cb41438efc9f6f3a4c0ba8f389d833a740ba8f429c3345cc16382d528752d1620c92ad1c322d12362ce5d0c961b1275ecf071f360a0c7f446c58d8a3972717c0ed2d59387e7f58e8f1ff25acc7f74d45a70a457cbbb978109752e165308a4f067a29a2362cb851a8a387c323864f0d8a3fcc6df84c7244247aa70fc6c523062e146a2c4191a89381e5208a7b244e29b26a2ce8f13f72fcc038935a8d8b1b1416982d51fe6132426383f10926128cb3946c5a1964d4c2d78b850c9e191c7f984c725721b1430284c70992191c32785af0b26104c1ef83f11c5e22248ee89fb1d82387c75e923f0e6231e49138c3c93f718cc2258d450c8e193c8a88e2b0946005c0a586b91c0e3ee47db905520de41fc4fd907c9f7339947dc4e07a12241647df909513f641da6a2cdc91c0e42146a251dda87e47746d24e2f8d5a12a47608e1f1d7a1cc462b957518f11b168c68dbf01321b142a496730bc638ba910d3852eee59ca5c2cb851cb942160148fb8970b3fcc26384c90896191c3d991b103e2) (ReplayFast.packedGroup 6 0x169c69750b3a03a3a8c1da90509da33b4485983b5218d477628b8762a33b1ddcc134ddd8f3e37725c5ce1121c62e2a4a2d5672a8a087c4a2952ca17f467480d4f5788fa12041fd4f1da75e168c9b04eff8bc609f20a3c21f03ae05040a3931097cb3c7477f8be49e3b3d5c78e81a9217d37763d18c749b431dc4ac646f19b421bc44ed8ddc973b481c687833f173905b63a8874523b9017e02f816c857b006c15e94f4a7175ba45ae5361836a3152620d61518a52e2e620936117160cb45ca536186660ce46694e73894e39ca6bbc72f1aee414a9a9d04b0e5a41322e3c66d0b8e1e0a939d2731e71496692c8c56a64f00940158e629e033c047878f11044e14ca2a6c5530a9a414211ec57504794c464a481bc8ebb1de43c0875ca4eb49d45e652f38b0e0eaa87dd0fb16a506066df81811bc94b4628c80a107f54b160da85a8a55b0f7c6ad52a5afce45f28b6c3ed27d54286bc293eaa13f140427f8b6aa0af52948b64fbba0ae3eec85089d5213d4a6e0308020a50b57e4abd8950a503185462550e98dda170a620cc4b16be0cbc6204e5992623c9a71ed6e9189910a62148384863b027c08e831d1c7910a621482831cb112ee66284baa0b7416c75050e7afca4a04874855321cd4a062a6854f21d51c568ab8714a4e73d141da8e62918b154c4625255a1ba508cba75253aa6a4faa910d3bf01ea1cac76f4db389ee36ca908d0852a4d3e067c082da97df09ec29e95868ed354bc3b48bee9d9b00a4766520b8efe1dd49c94b8786722e1a903d25306760ce45e04e3b862a38ecaf04717a80247d413f871709cd1c5638a85489f9b3f3488a89d520d11f5e2a987d68c6b18d4ad54e8b843a3a2a605c50317ad2e465c88c0b178142be3cc852897f72a6c27a8aa0976b0cb419d8bfa97672ed427a8bb2a0e341c4b43505b9cfe3a4475189d51d193f0e85790e920b63f0c4ea90e6a40b08fc9c251dd8c063b0a745c21b1d1503ae15580eb23b947f681a904d099a40fa8f8c5171e4d113622c844d207d47ae801845320194776665843ea1930df41bf90c896032c0458c4e1f945e387a0a1d125028546fe3c1859112f946b681c845320992d1e5a38518a1ab25b49684cc1a1aa33028d1c1192761275614289d482bf1e8c0af4e15860e38528cac343264d464e3cd976aa2cf0d14a53429f83f20a7a151c5df0545135618384d48d6f1e6435b4199802a0662477c05711dd09be3b6826e8fbf1e8c3ef4f59820e3d624a0c0bd1281385e03d8e16a10725f4841515f8b06459a860c74d21813c963d88d909bfb1b0c7924b398f3e2ce2299c44f0a6537666ec8dfc9ae710646b949dd8a1a27728aec34924a92eee3d491f097572eec5d5512d8c22184c45750fb89ee305a696c8c90a592ee66968bc109ea2ee286ac3072af931fe63f8c92a1a30dd4c11837282f70c240bd4e1983ee07fc70c50c3865a2e3285ec8032c4d42b6155843f03f24812852c1ad109542560da8c24a1235cbc997800a92df25bc0eb41439f5a05240a180209a5b140c27b8d2ca11b17644dd491396ba2d9c4898a509c1f383c85750858bb655a4983507f857a261a092c125239928f610b8a3c85470a8caf8507d847e4ae282cc53f0d8e58ea124d3a704921e1c4b44cc58eee33126e2c02d1b89390e721895e9f5b063c0524f699e123cdc80090071a62400a02cc8170eca01627afd02907663a8a7a9ce631e8a0ecc79d4f298caa195c7ee4f21926a0a940fc908c9ddf40a41d79050968f065c5a34ee7acd250d494d4d458eee35149b04edfa0525d247514e219c423d4a1e9c3d31e15092e12594569db30ebc7544ebb89163aec224424ba522092a1d3d74501d603bc1d342c3926a0b0c4604ed3ae5a4122125c24b2f0a14d4ad04ecb88de512a50fc73d0e92287a75dd6a509293ace77a84531dcd3a9e0fc84109d0348448d148c191820a9273dcc1f0a062d4a73bc79f0db53986809901d089e405a729d72b08a25cc2725c24305423632717c1bd13ed389e9b9917128ad16260d68e2684974a44bc289352e6e0a9202cd4950496162402c84109c572cfc2818ac29c53185c45c4e27836a2e6c5b892f89c4b1e7c3cc87a31a5d387e70f8782934703a44d148038ef2200a267c777099d2f6e30b861517b506f60e281bd040d387e4f586309c3302944964e07940e49ca656c9310ebd2f9e3359206963b3b2c85683b521852c369f48c1c943b2874586845919592c365f390e095ff1ddc6a2401f95fe2c3458f801f163935762d291ac9ab3064c2744d4b87ba036a6a4c7150642250ca034d458efe1e1c7614d25a61a5d5a66ec21b261933163bf87870f163b0a656c44f21a92cd659a94469877317462583311881309e76f90fb21a20ecc8744be9aa1608c25a3c97d09dd2d1661292e518952d0e0ce97ad057a47f2565c2d9147d272e10d89ca947f0b4c3b1443da76a10f42a44a3782224b821dfcf85077e403a519c3b11ca128c67488a2d9ffa0ec47ff4a2192621d724f7c7ab1c512796280949293af027451b49398022557a39cca1726f917de39c85f7156d1ce619c8e26846b1b5c2a789d28103328c1358ce0808f08d402380808d3b116439587388c0f331417c8cfe8c0b0c041838cb6827f04fc8ca4063894a28b2011c0630046181441987af0d861bcc334872903fe1be40f781f72572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c9c0840d0fe12d66019968a96af3bd487083b522292d062ed933f2bd52b9e2ae86ed08f62874bd54aaf811e541c99a931c94af00dc72e4a218f5216c42db8a20871f1ddc1c74a518e961cfc34d8a070b7928763a5873f0cc63e5a4ffcedf08be3cec1d88e6293c71ee41d049a5883248b40428022926f14bcb93436b95ce0dac43e49358d4e2692467c75b0e761c34385898290770fcc0ec444d9cc211348d647439ff23c1c9548fea8e7736ec3ad471d930a4f8a336d42d266a5262324c7b324c512c60ff84b0887f268c21f89688bff112c2ff46438c2a185c64c45ffa406287226dc155006d10fe3c3945308210db610d9134858707645f281b6857b1eac2ae873d0bfe190c6c58f968547061491841959fea3cd47838feb1fa6233c7fd4127824e10fc3128e88824f15940938035008606541638349004637bc7904195824e010c01f80350aca008c0ca8d4905b6549c349894321590656093822d008600d40118e0307e600fc2b282d7032a06b40ec867d059e0afc49a9527063e3c9c47685c313fe3fda0cac365032a0afc4a189350bb6549c3a1851113b62bfc26141959a920b6c3aa9526824f15941b282c3024e1de43c0894306da0a8c34982bf06921d7c9f08ccb0a2207dc71782da824f159416195b506ca261c1558195057a07fc9f08def0c920b4c09384db13c2193433544db930e159416182bd032a56d49f08def0b5e136a324c5650586176c4c3819527c237bc32484db9c9e099a1b6c6252c4d0c5e52b82d681d715946eb920f21ba160c325946f0b7e09847f980eb062e0db43ab86e30dd23f021b6d0151e82411c0419116862f483c325856521ba160ca378dd7200a508485b8deb0bb60c5a075c56505a600fc16c82cd200a42dc20080eb24220c5e7d3828307e63c4a0dbcaaf062e2d9c1b68b6b0f32085cac188ad10ba136c0db8b41123650ec5ab828f16b906de1b68b6b0f320c5c5b39583115a217438e8b5d0cda06da38ec4db062e2d9c10b93c1051e2da40b78b568cdb0db45b587992b0622b442e8b5d2716513c38e832b06622da43618b5b0cfa59ac38c82470eea42ac6fe44db89b6085c528836d16d61e64ac188a7227601c4a3088a1108a199493280fb16be07949029291271a1c741348b5d0f6257d41ba8b5b06564c2226dca5100e20db45b58799062e2d9cac188a7119a44ec452886f1682169c26d8db50c764bbc1dd91e1019e371218bc36d16d61064528873b062e2d0403786658f32278c0f392ec862f0c5c5b4873b0cda2d8c20c8a5106da2dac49b866516b2055c4f14665a81a1b043d78a0f25721fa4332824713c11cee18b8b690cda2d8c36087af06da2dac3cc8217126e560c45188db0e7616e43f494c10cee12f45b0909f281a17a4392976f0e062d948cd8b5a8e770c5c5b48b4124861cea336c31716d21064528836d16d605643368b4100de490caf4873b96ba0bf40498b588cdb0c5c5b485b9092e1ebc33686ad0e765302336c15906da2dac3cc82170a52229444a84132ada2d7a18bc41914a20db45b58799042e0c5c5b181590d6614a4450866d168220ec183830116ba2d6445582e316ae2d6ca07861d08262d7a41dc799042e14a49ce88a48cdb01bc18495e8862f1064528836d16d60c5c3668b5902ae0c044f143178832294418b8d4116b90c5e49b835f0f661e0c37e86d1083229441b68b6b0f32085c29488a1108a20ec5a092272ff24f1c5ac832b03de38cc8be92b92d920c5c157866d048e2d845ad89e123425ef42098b6522a257949d1483b86da2dac3cc82170a52228444c806f06125754af48b5903c61b441b68b6b10760e5c9f1938f083a56a45b28c732515383645381e7227603ea489c657022238321b6c93728b64eec5ae890b115a21749218b4128c62d9c489836d0e3a2da4a2c8f30a8c7518c00e8b68a8c74eec5c08b5ca8c344d45ab44db94a201bc10b8b670f465d5c9eb930d1f9e169c45088a7072e2d5c5af962f113244ec3b2876f1b6a0ef41e481e516ca13cc26d545ba78a10645b387a32b0622b442e8217126e2d74a1d8b41289e2da43d497630e3a283ca2cc70b0e1a260c7a5544fa34e2d72a1dc30306e14e763f9815927394eae01b8e9aa57f00dc16b4d41842601c43d083072ebe4afa2a2c0d523de15143ee4937955e3504528943b00e22d9c311893716be4eac5b54d4188322d9c10b87a30f02183c3c395b925f2229c2f488cd0c7e164ca278b6927822d749c581b506561c746fd966b1a822daaa27c77917024f3c5ae543b8f46183cbab88a1114e21ec89d88cd0c7e50ec5ab862f16be4994a22c3b31b4d50ee10b80d325f924de10b84190c46187c3108a5116be035449b8b690d2e50ec5a0806f01f644ec45396470a4550ee3c387e8926f1064528879f126d508e3cf879918f1501e03c803690871e8cae844d3842e134c0bc466985de19a42a4430b90860c2a48ed6df12394c2e9858b9aa8031064be94d698d8235a24bdd7e10ab65d944bd97a490fb312c6128c3310fa313a514c225145149063bc9240a7eb021416b53e98ab63634bb253b184c20994011405f8956017a9d7c51703b14e9e6108c330e6629b29c9c4a323fd4e365578b5916d201c49ec5311a8fa1da474f5207aace042c0718a24a2275a6c80d4fcd9f9a444a7e5d0671f9644444ea910ea18f) (ReplayFast.packedGroup 6 0x176c86f943702da35fc71a928280bf03ac1f785652a4e0f740fa90bd0bb60fcca1b805f09aa28a413d44d5806e01e403d84cf02124f449a0920f0dee4ee4388895927c259b4b0b893b250634742a4825f059a164485284af25ed03ae2b2805f0d92549c9a085db277207d415081ed03de1c1413e93070bca421400d82bf0e22242420a83eb07de1524793974f1d8a3aec2ff80eb09a91c162ed805f05ae549c70e94370ade090c20a83eb27d25e14ae446c9a86e017c2b295271c3a0d24a7a801507d61c1486e42a187e6042a02fc9411bde25ac01b8821278a5a5c02f82a107d6483c1f9871f01c60d940fa85db0bd210546d5860b07de47b43a789d5098e38c436484a71716400c7848ffd2f864032514c03704be15ba4eac3650bb6090c7259785001613242638435097525ee9628ff692d70fac410805f1b1e243620a90a0904337bc2b7805e8d930424071836504ea256447f928d2506047c3c897ca8b1311f4b34405f9bde4c1c1a485891042182c2ed827d279a07d43649307013e006ca1b90851006131c4ae82bf0a92097c263920f23fe017c9414821a60e1b240fa87111041162698387110d9207d42c4882186923c9a2c4d3070692421416681f50d92250499f94370bca176caf89307147620841f58b4103de162426384c90926429425180468b13131c26496970bd2156c85d897b039a11ac852858890434c1c2ed827d013e57023a7ccc512da131a364d64f286e24343a785db0f0e1b2441049419bde25048fd9306928337bc4b5835301c637bc10f81f50bb64f44401981112820aaa4b5c5171bdd07d66f785630bb607d4349854883eb158c29f87490e7a27ac46081f5059e484249fc26705ad2306071931e9043182c4988ec2896b12dc25a858b07511fee19581d913e9135662c8ae5189a30a463284d518bd1f8e07d87e3138503e6a0a80f88fe315845b1473992621fc2382c60b0c0635147184659a35625fa27eca2705ad0c861ed876485d71a6417f4253a2fa0bac95c41b983fe0bc477d4095925a12ea03ed5db26e60bba02ed34d082100e6798803905b20b3402e9657012e24e49be94fb012a026c03e814f090206e425e9179064236ec27e83f304a513f69b992f310661ec4514432180ba24e401c8f3100fa053c0dc84bd26fa0254a7d8097059a0b4cbe686e704c260141778a2884a7573c6dd84110bce106c01190d50f5e08bc98141c18b721bbc2d88cad1a8106e60dc805d26fa00e403e968b1272053c23e8481059a0b4c16c8253013653ec912844b012a025cb2b8321014e131c24b917d09fa106c1f997250e7207047678b1d1d8e3b443958bb90caa1fec69687c10b463b320e0c739159e070438286588e7315840e647058e0a3f0c39c8fe7061e433473c8ce48e731ce418789d5211e442239cd0651d6241ac83686551f2d196632c81cd0e0a3df47de8fd11f92386c7da47058b461c1430d87fb1f751c1636b8b831cf22cf232cc56124563eaa27ec41b00b208bc9a6824b0821094e0dc805d29f600e403e8939029e120416680230826131cbc2917d00461c149f541b980ba00e46b8407d80ba53ec01c807f00ba0b4c16c81b900fa0fb479883f10916094c37b85b1300a089439c975521b9094e02e807d07da094c011841327624282129c3f303720fb416c83f100ba0b4c166807d045e112c9be809b012a00e404b9657064204a4b92841b039a094c7648b571f9a13f43cf85a30dae2cf499d8aaa89fb2e4463c42539d922d5c3978fca839b586c32c85ba83832ee45c88c2d18ea36dc53d407d80fa0b5a0dcc05d028359a49be4081a8ae094a02ec1b9059a0b4c84f84fd1bee01740e682d907e65e2c0a5943d23e64ccc4388ce11a02319c196808080bb052c0dc81cd059a0b4c16c8f31127e1584be6826124de4ec402e81411a8213242d88e5882835e2c6bb405d828207040dc8f31007225ac02e8821118135de8f9920f1bee13f47ce905b10e321c46bb9352a0b7416c7fe900d200e020422c8c66a0b742b40388a8f14f93e7674e905b1d46116474940819f3a3ff4806900708b2020249fc039028203040108f31037207044dc893f22d9059e0b382ec927f06e40a081c11e62030449f4e79a19a1cc473c90eaa19b3bdc88c83b521c942b6a0e923ea13f070479881b902820b34169803900ba0304010405d80ba5974bec8986a0f31dd471f5077a6e64faa1c2c26704960e1283ac3ed004541be240943c9f4f49f4a1c4f9780521f02798c3f11bb6029c1f68d3905b21e143be82d30ebe36fca1f8d9306c20d8c6f28dbd1b52370c16f830f0e5e32ca790c037004539861f693b09c1f488c6e1461b8c3641e483a872b20ed37460168dd09bff04446fec1ab1bd7116c048c02f0121287e2b182bd143d35062ad972f1a8216ea0a3cdff2a8a559c0a34dc58006496ca0c4d8b9b4a433c0e84d75a46a2a5a6a4c08f285d350637786e721992ff66518d2304762a92566c41917fa2b32696ce0f20dd34768e48b6b1a3a296cc0d4ccb832e111a1abc35b06ae30ca64ccd1d23f12ed65da954a97fb30045fe821721c52dae71a89d696d319546ba4b678d36456a510ca211bf52bfe89d913489672bfc2594b65a2ea34b44334b6384c228625b0c58316bf1574a3a4b5d834e06da5adc5c3245a008a389c5830236509c25184430a72)) (q (ReplayFast.packedGroup 6 0x6045154a278302289a512c18114491ae60c086b8942f060450b466b830219aa331c1810cc528560c08a14941706045054a078302281a4fcc18113f1048e0c0812291eb060447a49f1830227c25d5c18123d124ce0c0893293d306044f4479183021e423c1c1810f05081e0c08206972306146d94b8983225eca13ec27d048627625becbab09ee14042818d1e96f70abc33b91329663031c9f34b298a0608448f391b903650d9622d836481cf50a40734b0388fe4c12580c1ff2d612bbe10992fc95935de498f4ab5835a45cc0db4139830204e2557cb89155d2aae5558b8920092aae0db8aab20092ace1e48764824f097c0934aaf836e2aae9289258918b250c95e48bb9d4205d47a344fd830213f2426c20b2b6d212614585a31b4113e617384f9055e19dc16d478b8d261a942a44785897a4a923bec4bd0d824e8a391c6c1124d0b0600882c1125d1ba642591828dc704446f546978e5628a2336c3c90821181e1ed84108c0b1194339457584aa00dc1f243f78e5a23121f2c3e52e12097412b8f8e87cb39d474f82592e110da60c0855b0dd21b8c2d88a2f0d2e3f021b2c4591e910c7e18f8cda86c72d440578bd286c3252cae7435f86ba38a2187d62f258e2edc07a42c584c2432a149cea1209e414c81e82351e8d0a368199001050a3e8a136c26d0c0a2c0c17d8b1a84db181c598420382ea06a400141fb8702023ca8d41f399822c0459441d587b210420c0c1811b7d07460d4866c830306040ea8d7a830306040e88de124de375a0eac18103a237849078d3f1b2605d40ea8dd7054e50f46e9844b156507561b181d506be50e46c9823306c2080c1b28089297636a4a20826d15dd07560ea8de503a237840c0877d0f161b4437a926f1af6483c10082a7287a34fc6ed8dd30896009c0ba89d31716154c2668de307c6373a0eac1d11bc2060402194771bad07460e88dbd059e07446de82cd1af651246e98d930aea06046f2854f0dae2da422b88dd0fda0b1c6e194b71aca0fd41f283f71a6907460c081d126be0744798859303020d840f981fb06be379493e86d705a650f46e193d3244507466c982df030235ec0ea81d11bca1c8c28d41d59af6364c12c8593051907460c0941f1bad06066c9836103e607ec1b1835f1b9206046df81d11a7235946de8f31287e0b7c6bd8da91092379416a8dc3061e32ac618915506720cec5bd8cb30eaa0752146c23306c6099c5648d3e83a3029c6df8d9306c207cc0fd836306be0a3414982c5059e0b546de81d11b862aac16f8b7d065a2dea162cd7b014e36fc0c085931b92364c1b081f303f60d7c6f2927d0dae117c28d8dbd058e074470742939b7e06042c98d9306c20d8c1af82cd05b20b4c6de8de524fa370c16f86d719620cb465e428d8302164c6df836306be0a346bd82d91f4d0a360948dbf030237246c9828d05aa0b1c6f288491b790a3605381f303f60a4a139c6b51ced060613981811b92364c1b0836306ca370c6d4945f1b9e4c1ca1f827b04f2378c6b2854300360b146de828d05be36fa149c1d1155606da146c28906c20d8c1af8c3118660cbc1988aae84e70604139884d1bc2370c6bd8dbf0f0a0d841b1835f241e34fc0ba9441215a5b6c1b488bb051a50e40db869b23e10a366c982931bc6370c1b081f303f60a0c1468d65302e2ad245dc36106ca2b6c1968af0909b06041668f311b260d841b18dc31aca36f4141830f109a36fa139c269030217a445d8f3122e60b641668dc31bca09cc6de4aab955635ea45dc1811af6370c6df88bb1b7a512469c82cf1ba645ec6f248bb84d217a46e191551b260d841b1830f109b0b7c618418185a60b1c6e482d50301212622f851a908f393c0a74727822204d22e4c585286508e649e862520b249da0f5c4a328f1068e1c181132a8d022e22f802f06fa195c08885cd23c2126404887270e422184433820b034620c4464952b2a7250640ab93450d6a21244268847107e07ac45d82e90116172411c48bd8aaa37f205cc2890b96023c45e933501712e2e08990569707195c9354b4380562d0a5b1c3fb0826126a5a1c027005e395a5a0cf5d1c9a116c8884b1d8aa628a2462c5cd0a622312567c5551ba12aae0d38dc28b9b154c343925f23c109ce39685530b9a526445f914d1062195c139448d86fe123252dc33f2b4520f6ac288a511ca1e7cadf86b52ff64f62415d1bd107a469236ecc0717be2d4460e882b17ed12c62f28a2519b659842588782853b185c14e45d38f3a1b72299c44b2cde47321cac037283e3d249078f450a9e528c79f8655072a11e47a1844b04be3cac11385750a663d1c1f183f71e7a3bf400485d31e5a017c0938d808a6714cc1ec8f3c9453044432b94ee93e705d409a49efa26e00da4eac64b13e525ae2aa918889f70854a1d42a389f60a8a4a0c3611ed510e629f84389277192c4f749098abe457a47cceff11f103ae27f80ea89631e1c2584345868a5fda449c3812191017e20c805e85ff0bfc24a44dfa6b2137a0ccc00f03311f7e10d87de90430d8452d406380c63d921e8c01507a110e629c84388ea34d745a147458bee3de226bc70109ea135a382c41900be455c917860c8d93136444993ee8bff15241e7929889ab26149c741f582aa55120b6c5b9186d03ae10b930e80bf03ac2b2952700be43bc0c687510e8a) (q (ReplayFast.packedGroup 6 0x29cc0db814b085a29dc27a9565249e0cac45284eb907e239427c442d8602571c0db82170d6a531453981930a1617d42759257085a107453a8f03249d17d638d963d14dd10b6ae381b70a16064c2759257083a29d46ab93ef0e5e5b3c44b41d197ea2ffc0e8920f08574ec42b08b5a83a3172c2c186470c9e17a4319855f24de0fb46a7841322a24e04bc29777001a005400b8497094612a458191430f06222422593191852074421685f5099a51ec2158877301a3ee444397c08beb023c2e585f50fa61f6c43688c7078e3e94a4091fc8beb3e940128287285a06a479f442d8c663c442e585e9099a10b445f85f9301a154c2fa45f98bf23c6a0e8c5e9239639442158eed1cd63a1c2a9872b00560742215c5cb099a10ac216917e985312a4251849712d21ae481c8fe1209a3e3470d8ff497ff160c209953d2f0a41d4323864f0bd2104c8a8800d17ea0fec2af8b032286112c20c8583270212a43c1897d12622224251849722a2005c00a97772f0a164c2f48eff130a1ae46148bff205e31cc39595d92872424a614d80d20563e247f78e1b1fb5304653e807115d92ffe61e8a7d18f22bb4a11916497eb0f64be8980100452f9e2c18d4d270107ae23481ea97bb3d9c125447788ee50d25ddc55d2e792ebe50f873d13d12bd64a5855d2eca2bd42a44b7384c248b22c3c5630e92180c2c38548961f5e149f14b078cce254257ac5d713d111c623e866b17ce11c425284dd0f05287620a8cf492d752ac8a3896a903b5df440e97ab0aba42c450e4a8384da3fca4ebc9db06f524ce723959703b123ee289850f254a13022dec55d0dda16f235dc4cf06f50dc605e8a8315ea084c1b888fb13ae323c17c830318fa2f743618b07193e2c3c2c985b10b6e1aec65189330c1e58ba35dcb0f0b262c1c64f80bd1506275c6478c2927e21aea587c9d7191e23ec57a82f918fa0dc47a58ca3031230a2583cc2913ae323c1b88af511f60be463e830317ba16e47a581891945275e9dd83710f62328c4eb927916e6328c64f80bd15064b8c61449d7abb22dcc3cc8af5017a2a0c97780af185123ee05e837115062bd40388665194605f4bab8c9f003a0214747417d80e2084c45288a70fe644ec0be81e715dd173620e96d2880b48cc2ba437199422bd405e8a8300e2084c1b88c9709921e7c29493d9114a31f444a95bd09aa32721b8c413193e32842d180bd15061e7c9f988a7119a2294472886f04362bd4264807130720eec1cb8371080a32749c78c7c86e302f454185a30f3e152c47d865518524f9497785cd0c7507762c98574817b02f40ee837113ae2c1c6088b0f06720cb45a691fb17e92c3e20c8c0d15a208545ff92c0960f2b440c3c215030d275e20c81dd13ae490c59749d783ba08741b889d725aa5c5c18185a7160e2ccc9f89192960f1b0cb368c71161d275e0ee84fb97fe5bd21b8c1dd017a2f3420c8c630f4a2b945ff84fa817b07746418371017924a64ec862d8bc610821b8c62d06e21064494824313ae50f472e49d78aba16ec3768ff292531064c0a8267121e3fca3aed43d2e9d18b61b8941b241e038cc208e6e86e30d9cb7482b9047e09b419d869b198d02f664181dd017a5ba211fcc3505f22b9205ec367065602f4c0a875d0c5a18a44fa823f032219ba11fc36713ea087c07182a5302a18a41958ef925e242b46c5952d13ae04a403281510f4e38e205ec32b01c608cc121823f04820dc449480bd04be54b2494c21f247a2c1a1b8c32b06ce27d4676871106e20ce461a8ae51252017c13b8bbb2b7e31921b8c36713ea33b4388832b08322eb455d8b7f0f4a085417c83711252215c02f8277107e2eec9f68bae99db0d9cb77833921851d760719815054a017c3ae4cb79d0a32aa641cc2903ba5ba4638833b0672320c65191fb16e52ffe42d88a9121507760ee8cff16364f0420c8cfd042e2ffc20a8ced0c2a438cadc962f0be222942c98d01112a3d2c65b92df19f21b041bd4bff83ba33fc9e08c4c91d317c494b41dd83ba10641478c9f044630a4bf893c506e62dcc65183410be2226c64141dd8da22c6c20c8c8f19fa1e742d18bff057232dcad781dd11d12ffe20c8bff0b86132484c4cff99fe0a3c6504dc9ad2e48a26e1c693027136fea1c8eb715152b261218ac89b7b154cac04db79d1e3fdc1d98fec9b6706dc107820d14e112c67a486d71e8906060c084b09b5306049ff4d1d830234726d0c18124250bae0c082ea96d706045b54d418302350239cc1810e71287e0c08a1e828f06040a341c183020702389c1810e25275e0c089d6943b060450e4ae783022b9a15ec181057929460c08a50896706042594d9383024fa2344c1810d11363e0c092069b1b060470f49458302251218ec181063936260c08e728b8f06042e34d7f830246fa6bdc1811c4135de0c08e0697cf06045f34d65830238ba0dec1810379018e0c0806285ff060417f4b0783022c1a6a2c1811ec930160c08c04823b060408e4d3f83023f0269cc181241517860c085e09a6b06047184d2d83024a3268fc181250533960c08ec299c306046c4475383021d4a660c181218132f60c08f589967060485d4cb183023912656c1811e3d32ae0c08d8c95a7060456948ef830223ba0fec18103f927760c089dc937306044dc45878302161a210c181084128be0c08a2e9457) (ReplayFast.packedGroup 6 0xe243a284ef85aa4012165c6a10d36189c2ef85d50bba1de49e787810f0e5514ab383fb0c7a1464277864f0596602c16a8aaa85970b2c59a464f85e21354222463d85aa051a2dcc0c7128916d620c96950afe27622d7c4190b5e4fe4b4945af87d60f642af87870ef21064b49920f0dea0fa46d183ed2a8a4f049378f5b0f0210542d78943054e19d416382bf155e3da22d7c7870ef21064b49920f0dea0fa46d183ed278255149378f5b0afe18c42ef878121da2ad22cbd6e918a51396b4b8f9489131d4c44b42c19c8e561c47d40c98192030416044858912121c2424489890e0fcc31e44878012432a242c3f313121ebc8e8865085830b04010446d8de636ec361923288a31ae416d444f80121bda1fac05108210f8600484190e36006209fd78504cd04debc280188013398400481370c964ec4907943d090e122409f841905a60e6e3418e9b10e23042161c2d5058507460e582d5214904de0048f412762483ca1e844b071207442428473208240dc1f681131d36009c78981a9026e1f94509936483a300247a093b1241e3a6c01382611f163fcc1c4943d0896192c82285b90832411c2a981d1208222fc3958a4d167e28a436a93f31fbe2bb445382c707da104c89d90052d7e06b49958ab883a3112c1fa83e108da3c4c81690370702023c521417994f605e45364009a762002413285b50b7216bc22783e90c9e191c1f683d903a20e6c937943d04c211fc2288f43205e3c547c69039209a408c013886488a339b472d8ee11dee3ba473e88811db9113e004864b07d2412a004c3ed00110bb60ba813a80131144004844f0c9613c433b813f05da49bc2da85b90b5e193c32383d908260e6c6ad88cf09ca3fc40ba84c7157e1c74b1195d9068e165c3a684f51609165e5928aed13be2c5a272c5b92b4a002408984510caa0bb4227802708ba10bc44587ef00e204ea1cdc4670b2e1392004c4f10b6a16bc40183ed119e112c32584f108a219dc09f926f0b6a16e42d783d90826356c79f8f471dfa3cf432a81d10e56154c2e584cd00123cec1cd8d1288a349bc49d84511e9124ee467844f089611fc23383d907da09840138f1b207e40d47fd8f9303520e0c089808f02ea089c02489ec889f0fb493782650c96113c7388e5f07b23b8c1538d311dd5113e22882651ca2113c1538e98889f49bc731926f089e20ee089802b035234c409e87ed11ba20ec3958dbc90770f64772445188fe233a176c83b09e249bc2da85b90c9616bca1e826108fe04fc20c893b09e20fb41ec8d5b08a22fec50081d91c8e0cac16382ed151655aa49dc4f1083257641ec8d5b08a22802467c5b9099120ee27885b50b5e200e23391430022193c32384e580c635145158d3b094a1392228c50309ee2aa2227c44f08a23d221e7c3cf1ab51d3659f8e2b09ea10f459b458984ca16223a0c03122f206fc08189f11aaa00822c4d41f0dda15744d245719fea3fac7fc8fd31fe23cd47f48555022a37f2285cfd720263e14405900e89f31bb448797e12a262b9a205c40b23650af639e8749057a35da0f0c02314a100f601e850b05b250c42c4403d8a1600f43aa875705b220ea0ebc4eb04da3fd40f08fef0ae23fc204cc0c112a901563a687410f0500f628586a70a2e200c01e8f7306a624ea01ec51706a64ce4467803d1c6613e428b8353267259b440193772852142c35289ab12be1c342f3809b0192255201ec50b0d3602641a8943903ae00f4467851706a60b6401d82cf1b9603044eb924500aa0434b7c90731e9a420484d9097218a37f202ac95b00aa4a6c02349d7a976231e0f08f351fd63fd422d8c4283af075c28540998a1602640ebc7111711026628b83532672142c04c82d9059e26ac17840998a161a6c1a880992dd20cb40da81d72d9a487a0ebcb8115f9026601e88cf0a161a6c1a9851703ae0d44463823313ae463404c82d91b9652ea4ebc0a701fa2a2c11d87a301f2033477c9086918f1a6c0538e8b150e231c07e826d2b7208ec3d188a701f244ec06a80f700ca32d44eb918518fe31ecadf8af293af2eec13382d909d615049c3403d919e142c352803c919f145c0e5850a918f5be47f948878d261a944a8480386a64a1a285c5172f160d4c41d978b06a6142a38dc05704cd142e40184cf118e0d4428583f3224a180c30583dd08221c6c98d83f32256052c4af8886918f075c20d850b0f5622fcb1f94de917f192c09f48978f52233a444c5650015221e26483eb10ef4ccc541471b8c0618242c18d928bf335248ac45f5926e283a285c5f5029600dc16b850b2fde275c264450b8a160d4cbe693ae8beb142c2c4c353275d142e1a9926d23b913e6060923c83af031c0eb44eb9ca64e24b9541d786a6087c28b912503ae136ca964127824e5c4a1b2cf5d16820d947b644d3839e1622174c4c727e905e63cf8a41042e055c180817905d2229448184f109a629f41a881b724d213dc5398a770e1e197a269c90309e21ad4a6291e709ea29cc0db8a77085b064c4f342e98d6a0c040ab879f0fe620fc47293dd05d256bcbfd80650466164c1338a5c82f30c040ab821714e210b453e84d309f21fcc2758179036e06acab144f994e2229448544eb8602055c3f9883f11ca05e4094835309f1134e18081572aca493c269832b114a04a4275442d8d6a0c0410b94c52b8e)))) (q (q (ReplayFast.packedGroup 6 0x441c5ad42538576601412a803707ca094c9dd83412c3a095401b83e50ac21ec48d881f1279e106c14185be857709548da8255006e0b5c1bc81f1300a0d043d882bb05520bc416a8dbb195a003400a8be885e35dd451380152efd0aeec02834104aa205c8c287b124ee0932141c583140e19b48e9425384aa0aea126d3cf0835072e62d8ae3060e312a04cd2b9048e094a00cd5d9013210642428b4b049a0bc401e85c7057200642f482832b4e0d7406985d715c2315c61f81cb0f2a1c0c4168407082630ec30e928f117208cc3598c60880f23dc62b87030f2a0d7439a86d31172187420345d7860e175a141d5d9090a026412682f1007a171c15c82828033026401e95d90b8e00642ebd0ad0a3d006601e95d9090a171c126823905e20ae404c801904ce08cc141841916960c1c61280d3039620b494784078826312a0e5c41903962d2a141c41916962bac63c8c55185a49fc109879b225e034c42d81cb8fc22bba00cd4051c66106490c80188133093411c82f10396171c15c84190c52193ca02863d1c660264b4e8287080e09e4007807f04720bc40e586290c9e0264a02828305ba06842eb84b112660fa485986d7201218c4334c45f2031026611c864f05e20934a02822d0131193e1f982830396193c806823920a218a412682f10b8e0ae498396eb05ba10640d0969d045a08bc2eb82c70962297c7f3802b243204447518175026a1f944189795076640fc2a090288c9f093411c82f10396171c15c9307050618a416e841903421b5c80483f32d3a08b411785d7058e12c47f18a5f00560444a95921910723a7c3f689f28c633a7c163802717063f8a141c1cb047218a412682f10b8e0ae43188407050a0a0cb4e83f30c7b414c36b904e8c634c1ca14969d227e0a2436b90528c53171c24295d9007a18a4856832d1be918a6126823905e2121420c822d0bae18a4163917d0292131c00c807f26e653f2314c24d090a0bc4314916b045a030485a46299e6e5764242824d05e2076496d84f122d61b34b4c8e9102ea48d459145d7890a0bc40a582cd05a645f426290048b8f0bc411c85c72e4e58922e3c19105e209341a396250cfa175c123866e880f3eac36b8fae85e3104c24295d9080e193432281cb049a08e41f983ef07d6171c33589e105e23ae443b42f182962ab475f84c705e2097c9c945c7889a55241364407abb2121420c803d1d160eb42948407114e019489d84132bb2121420c8239280a2a2c12681f326a2029c178440788322a2c932841303e50eb63d3840685e3099cbc2822d045e4faca7e83e92286120472395508397121412695d9047210641d682f11516072c3288793082607cc06a80f9014e499403282672f0a0b5470493ea83970fcc1f781ca85e30b641788239280a1b2c36389e0865b0cec196830719d50bc612682cf045a0b54178892f01824b6a1d6c3ad09fb1a54354893c875b0b6427e83ad090a576401e826d039615a4a2583ed09d513f620c8239049a121430f86210c4613f21d6c6210c3e188c312824d090a576411c84190ad21524aaa83ad04f650e416a864507e245ca27ec3ad0ad224f21d6c7871c6614e434a895d0cd2130c1d6904320420ecc90c8e9a890b08e4242853f0a8614e47024485890a0fcc11c87af09fa0fbc29e85350396364227ec9e1090b08e48ea442b8b1e4faa160c3eb0045093612680370577441c011424f806e4faa126c037220e08e420990a08473002411c80370bbe10aa11cc009006e177c011858508324fd4373824d0b66002401b85df0046093c49e82bb0471093e00480370bbe008c2c282c1049e00348e042c18832002401b85df004616142d987af141e25f49fa86e7007a0b042e382a9090a0b1c6f842c1801210649fa86e707fe1ebc5078629006e177c01185852fb606e415485e31b4a0b02126c24d24ee4b0cbbd84fd07fe4e6a314c0092f99177e00491068bbb5fc447645b582b2572a122c24705dd052612281668187087c99e80c303b205244b745af98fe5234a28454582b2084c03885448aff42ac8f2452f8a5e289a272c60b0c0632da205c05f25790c8602880531ac90c3e45088a7108a44ec18981e501f5041e190841a809715fc3bc8787241e10642d78107031a012c07f85610b764f3c37a830f081a54d4b488f232b0e555c1f88017092e1c8c956844d197a2df44fa830d200e0b1c879430f8f0e1de420c8561020e4f3c0c68d3f00960f7c2d7860f241e164c06383f12d2e102c1878aae88175a5c90785932c5e10649108275add23432025c4150f0e1de42bf84190ac2041cb0e8255279e063469f85b5241e559c11695450b5e1e0407882750342087caac89452a5a051c56988350816252419582d31126043498b804b1f72472c87b81752d1e1f3c03b404ba62e03c471e89ff201e3a4c7858f9f009608a221dc3b11e7509d63c387790afe10642b085bb020e1bd4b0e93cf031a34fc90795450b6a16bc3c0860f0b2609d431891b30bbe0fec87684f122e60c9c2728aaf0b2d09d63bc93cf031a08b4ab395450c52038c152894304ea19bcb2e8aaf2a6a28c213ac7810f0e0b1c6a1867504ea3c8ca21843b004116d620c87f0859759dc4e141078b5e483c20c890f2d2a16d42ee86a10596041c07f80c70d1117762da84190ef24f3c9079695121e16bc34d82cb018e) (q (ReplayFast.packedGroup 6 0x208c9cb82cd05b200dc132822f087a1fa45ac8057064227dc85e805d0d12202a02ec05100ae005c00a972f0c1a1c542ec83cf00ba067ca5f89f090170b6401b8265045e51fc4a28e008fd351fc01b97f9001210f45ac8255045e0b64166894f272e45e472783e10c12193411289f110721dfc1918aaf1fd2400c7ff8fd510163e0a21ed39705b200dc02b8015029600f401984c9098252bc6b487e9045e5cbc997843d242d252680f8f872052237c7ec4823a2f2049c41149458eee1324235971b272d23c68ba91d92f31149eaef913d06d9142665994e11a821b9c69a406388d2018a27fd69d1e0d115e2578f4f2ea90d1622b8b8a86874974b7d433397aa0d0c1998e7b183e2d4c1a28c1b0832299c1a5c9cb23ce07944de88a2868b0ccc60f834316a624b45ea433397aa0ccc1a5884318360d0c5a9821109fe13c487d92c91812438c29485e9115a0d1442e94e5180513fe1a58c1b06862d4c27f8a67015e251445b44ff86660d2c4218c1b06862d4c10884ff115a149227fc85d29ca5fcc601433386862d4c5fc8bd5066613fcb748c0289ff4f145ea834316a6299c057834b10864bbc56b442d8e1e142432f434b8832299c1a18b5317aa02bc108841318124d4489d88a7069643ec291434b8832299c1a18b5317aa02bc2098c0926a244ec42c86090f561c3c28687610656207c1a78c0286870d0c6018bd5007a062460f43438686576460d434392920d0c5f08b3114ce0d2c27884ff09ea303c2168c1686972f548cc832b23e50d0e5ea85f111e224045fc88d103220d0c454834b14ce500c56b84f1042e149a1a5c6170696255c05384f12329252601e8c1e928b435c56b493b815e4bba499cf5115a924be03a8a48925b0cfc10885030be223a43b792889233250cb4f4031806210646b8422d845a00d416b4715ae5e549c38a490f87e65ad247ec617053123ee808902b08a640d247bcf671065238e0f88d4a919f1ea44ed878283ab075420d48bf86824d5a45cc6c312d1224e2638ff2820700540068103280e06fc4f846798cf222ba445c1112a8d220675e82d521ee3af4169888107d60b1c0ca488187de43da175c7a905d521deb918bf30832314a0bec17d27e521961bd94af2fd9211e34c8511112d20ee34d8a208f431e843ce8c52836324b401089a3074606c42084839a30235fc0cf414f87da50f4802846708f212041ec8f6882332edc2d18bb8822f211c0a78119022e347a0aac155280516262c490e88ea31bac3a592d8800b20c440482df04b22e8c002823c87eb015c1fa474d88360f3420841d59346075202dc465284e14fcac3942500b635921eac74d2ddd0c8623e8320874b128ca68937f288e0e9416383d50ea11e562c195868e93158437fc5830b751aee2259733242e113225fc6930e920fac39e860b0c0625442a4813919ca2ebc20b86a7097e5722092c12505b51abe25484a309261a9c2b187b51a7d078e30b8c2482e3078c0b88d668d131a6435d46798d5e1bfc33c8795116a238a0e1cab3083506ee0dd81c3040d14de29e85370b750f8e3d392ee863f085c3cf8529114a2254add87f30d664b4c1d9958c86370c6c51342bf8dde177c93783eb07d20fb42af943d008608c490787f1057e012c4a293cf302a289c33a835519b62ad215fc3e907b2157c1538043046216c46ad943d0896177c3f8920f0dde1bb4368926f07d60fb42c9841b270a0afc513867519b60c7c1638689034249e497b88391f72472cc068d6b02ea0f8c2a982871b8a3e6241cce8b287a112c153883910ca22ec038890525de398c74e883b1d311a2697b86891f72472cc068d6b02ea154c55f89d320711a266398ec110710c7eb11831f05b50afe34489510c4e0b1c15f827b2c462ad2432ca6b253e29e241ccae91482536c56d4835944e20be50385ba90071ea448c47e3ab4e30b21f1d26f08ce11e477e8f111e2a1954089920f1e0e39440ba802702762e2c3f684cd11ba3c3c47e83e31e31074e91e81d28f9f044c1c1808f2a3a358a3b9c21f13591d366768cd48cc734e43a486630b0d1cd65ce90da8b833664a9445bb8b8200242dd439b8bbe170c907855f001216ec2c196930c360fb41ec83e90e6a0e6cb608ef103b11cd61b98dcd08350e6e1f480092fc20fac3b1855f0b76544cb49861b07da010c1cd800907d61d8c2c283ed0abe49bc3da82db140e0c7c83f8ac8863f0c7c55a461b87da157c2c98419241e559c2e185bb2fc2544c2c285830b02390c460944307d60fa4021943d07b210544a295512f061cd43b18cb92d2e1c6c8c1861b18d91cd620c82d30e6a0d3c9e790790d951cd6b4b8ff30e3703f489481f28d970e2455f90408d8f3ec41774695976a5504aa54689a16e119c9a64683804e2c7233ad0ab144d19be40488311b5a4e7a128cc0504a1193ea3e8e908c5318a4318c00908324fd2314c7af24c618044ea461d967e2be44788b148bf31dd48e345d784361f8a22ec45d1ff60fa41f683d91e0e3fbc79a94c31fea171e6988ff088bb0fa433b83ed07d63cd42e391831e0e3fd47fc82c70056117439581a90aa6244c7e945c787b20fb41f585c707d24bdc153909a8b8f0fa47fd855307da3cd47838ff51fde00ac0d4872b0bf116fe31b882f0ee5121616a8f48880f160c1f2cb5f00124aaa178d4291b1d0aee1a48df88507) (ReplayFast.packedGroup 6 0xc0c17c8c7717a630e419886c3188a5554b35867d045e1c64123854882d706dc0b585010a06318c63b85591c22165a0b5cc53009a31a491a82f7292501360268ae880d74e0c9e5404d809a01acbf88c5280d701ac5c08c7480d70134bae8c530f4e490c5e9806b14f201c49b18733187241f4615406b809a5d7462981b50b2e5004aed8360809b06dc0268c7700d6314c0b58c3905f2571a0b5c04d18ee06dc0358c53262a216c428816b041631d410784bd0efa05ea107c04d18ee06dc0358c53262a215446d8853108a216c3fe8c632bb6083a105c04d18ee06dc0358c53262a216c454882882f745c42e68c6e80d7013463b81b700d6318c0bd8c751052228442288a511ca20fc3f98799041630e49f695af0d6a60ac119859300ca5fec1338bd2841713f48be417b8d821a843d8892680d706dc0268c770a06082c0758131114a228c3f987f9031631140db8131009a31dc10582e3068230e40ab8f5502ee31d442f807114f101360db804d00d64eec629406b8d361ea4035872318c501ae4f2924b05f23114aed8c38809b31d42b881b71bba0134225813125ce229445687f310ba469c62987ad069e05f461c92b9278a0ddc53c81ed02f62f4c03588ab18de1c3c28692cd1b1a20320bec301109901ae265917d0ce65862026c20b092e318c0358c3902fa1fccac288a7115a44ec42e91a718a60b8c21693c5188a31bc53c804d25de01c407d81a7254105f642b88a5234e1454629842d18dd01ae353830102fa01ac18087f3107e21341738129055e0b6c1a788768ae31b0463a85711702314a2b8c6cd18721b043bf8777036e14ee1a78c750602055c6ee926918c61a9cc01420f836e31dc2828c530f3631041078c4506aa1c0c0c593fd16f61cda27ec2af056e4ff4622436186ce3844622803d066231da17bce1118820cac62982f703ee2ba4a6582f918ea610c61c42f78e22314cae0961718720bdc17d8bd318ea20ec34d8361119d109e59d940b15d50cbe4b686f885470a8c278832f179248d428685c0865f0a8c28682a3065e141c5e6432f865e2b1c0db8bd723ce228c3fc821109e204c40c58bc705c62f140ab947d11210cbe15181b7042213c420c8ac717a626cc45187f9278a2f5c2838bcd0262062c5e3834105c6217c99142a3836e2f44213832f14ba2b1c151851117990a8e20c8bd30f4604c48eb88a51142228c456889511321fe442e82a32c3e2f3c195934108322f4c5e4836f11a61e3caed8bc6865f13c40db84fd065e2f4c93888a7227614ea2a2c89103ce264229dcbcd01e22b1ca3e8aef08c3079c44842a385461db42da432f884e13c43048461179248d45e481b706560cbc5e389610e22493437d8de70cee1ab41998dc90b2637b2230c1b7084e13f45e685450c122f440c2821109e215c42308ac70a46228445188990ff20a8c9bc8d67179e1074195861f06661e7c31189610a75188e366838f178a19dc33f453b89e2148c453913b114a21bc30487ab01e21e0c39f86230c92104ca3e853a8c472f342c9947d0992021475983ba8c3f0cac3608b672eb111862a282110ece1c242688525178e22948b3888f0cee11822b8c571132e1dbc9ca8413179515c61088767235e226445085228a8b04c456344fd8a22109e5e881b717ae14642b884fd179e25d42788ac704221e6429288a111325b4c21388a72276228c46d88a50fe606143808b2725de05642a28aef00e202ac068817703f6069c9cc457189fa08442788a5d261e22b442e9315179200dc9e084c705ad13f63cc821109e20fc41ed8525114e44ec27e8571082a187c52e457184221e6429288ad11422264b69841d030a15c230fd47d01f515c656397fd0e3a2f1227ec2110f321494456885d262a2f2427e8bcb01aa037452e93e7178513f61088799082a104c52e8bd301a62f0c3b2839709fa0ccc3b498392de25174079872d27ed13f625e93f4894f140c7b080af0365121eb4c80368813347c25384c087f33bf478d845f1e150f9e82886691e890c9e505923c855b03340f291910559080e20483fa83fb23743f6820283af0a245ae41c7af662aba0dfc11105be19ba065c72b2f0d025e33982da8063121c01d841900620fb40df80870196025c1f987912e4e5ef48768327155e45e48c741bf834210641ef83ed090e00e431983f307e200647f58fef1ff23cd47fa802f2146172c6f5869d02223fec1678fd28183406479c901d1f0a146c7eb403187da106432280c1006200f40df86252c42187c310848700720b6c1f8973310e2071c9bf84930032463463341c7845e006452b40c1806206fc99686252c42187c31087810f0e00ec20c80390ad250c416789d9127a13f433380c107e200642b840c1a76e0f9ca5880c107f225540eb4031890e1064a7d803124a506fe3f481c70c4618842438419007606fc0fe874127d51fa6243841929f60fb43a092528f23121cb9387ab1ee6243c16a83f11b450a0e2b0828282c7106c9c281628f0b5c94264473b88325a0c70e4249801a0922246c785271d115e3ce8d5c87a3089c246400f801e0f4208fc11f08ad1c5634c880288ff11fcbda431d83f20c720cfc1ff033d121616984848383156c0e04689806e4c4231bc79126d518d631b863480fb0adc03e443d88be2d921e7c7a90e750c760f6831c833f07bc6c4405d85a6))) (q (ReplayFast.packedGroup 6 0x1b0469d86bf002e0b5422482d307120e72005d1b103e24f3c2b2818f0a7a150c2ea86010a6e28bc0058d4b127e01841d584ad1c4d063e2b28a1b0c96104c01197851da904360c7820b0219063e3d8832e821b1ec428e4007855a1fbc001845f005e1c9c0038fe704be04d40868455042609e40f09061031e52141b0418f9d560e341da90650046063a0f0c02f0fde1c9c10980030896115409a810d04be001c22f8fe704f2608426e94790cce0b540f58ead03c20cd41da9068866b161440e917d0bf907867568569071a0ed4834833503c25eaa19ad3db13d107ae2b4982109ba51e433381eb0ea212943c1893d031e0d8a13cd0671d5e418c0f583b120b9001e16787ef0006001c094965e800f1fbc0018129071a4734156825f005e1fbc09a80070006112c10987db088a128c13c838d21964faa13cc45f066a414c1638278866b0fbc82642ad84be00da13cd00d1e360a2498e425f805e1fbc001845f0e4e04a41c6834d055a097c7f391cd08be112c22284a31ddd097e1568335069a00bc3f78135021a000c22a844b04261c9c1678fdd05aa608416797ad04be3f54c1097ad1f3209e401e81b7050a3f843aa8fe484f315a496c98052159097ea3c84a50ad200d412f86670a8e07acc10945f2cc209e466d8d7f002a1d4471f42ad805e1fbc001872705590cd61a6802f0fde000c22f8727071a0d445ab8407076a0cd2203c2cf20d10d463f78003005e1c9c09a834d06a2043422a82cf06c207ac1b1c3631db23ac21b1c3b1076a417a1b0ceab076a41921a8c45508be112c0948fe706a23ddc1da8eec86a30e3422284a3184d0d36132802f0fde1c9c109800308be00241568261069a0ec422f8129071a0d447f390290ac21e542c18d53074a47321a8c40709f20b3c82e434d9d4613e41678eae866b0b3c75642ad871a04a444697388427116c001420d90963fca105c20b00125cbca37868f15e9082e0048369143d05f61ef841081d7082c56a817d181a013410980eb066619ec48f939118020b8c5fb40eb842601341058ad502fa30341a88a6501d6247c4518c010ff25d741718b51066a0832109c04d04162b540be8c0d06a229941098333055a5644bae8b5101d60cfc8dc820c855b084c199804d055a082c38f8351069a54ec01b89331d210d36026820b15aa05f4606975d14b62d42109cbeb04160d445328ad5042605f460683011db50ab6195820b06a22994156834d06822d441b18bf703061c1a156c32b041605f460693b31801083628280af02fd082e1058c01183a00f41b0420ba77630720d2c20d23ce46e4253417d95aa082c60e81a523ce228c3fc88a511ca1fcc1bb82ad06661e641a88a65043626344c584a717ee0b8c1a08beb0d6a2104180817d16f61b6a1bbc1a5055a082c60e8c0126ce571a0d2c20b183a0d44532804d06ee06946004377afe22d42156c2ad041630741a88a6504360ddc07d913b114e42ba1bbc35112650ab6105804d06a2299460e834b16a20ddc28981e701a603545ef8c070c5e107c27a8c1525920f2497d81c317ee356437e8397083a10cc6099373093a213c156441f86a22994105804d183a0d2c5a88377246a5d74600434b8a060d2a1bbd75d2a75082e1a88a6506ee1ea49dd8c01009a00f45a8836306722e4440f8c1510b61c3c38a87e1256e233c9a8820b180d0dde56a884306a22994977803d06c50d461a88c01197201341a88c01083e0ddc20a828f06821b7220fc35118020d341a88cb918010dde1a893c518010d461a88361add22d4419c8bd286a300f460e821f06a2303406385132dd20cac19891f717ed0c9e47a832686a30d445a8924917a50d461a8891f17a50d4601e8c1c86430c849cb431f847e31320c7c47b0aba29440c74309806e193a17bcd3120750bbe3d8912085a3361caa8429580fe0fd420d42478bca59ec1fa4207840e048c665420f883207cc87180fc831f1bb41eb85bc82f71604a37416b88322bdc6488307194904e626783ef071d0136574804d18d205ac359813918ee05ec63180eb1c2a19ec25088a518a630e444a82e327de16d4622841d18de28d40db92790a1e17e20bdc13918ee05ac3cf804d18d21acc57482171362083c629817b09e2144c2838903036e31bc45288a10e02061436487f3112a239444c95bb259e2ce461c82e3188a28d444d940f0aee34da0bdc247041e314c09c8c7702d61e7c0268c690d662ba40ac8301061230e45e982e311563114615835902f606dc4148503030622848b78845281e0a549a2417b93ce49e41a69751031e3d8a09cc16b15d205ec09c8c63041e314c1238301061230e45e9834f0cbe077c7b791cf0e1a182c0f7895e848f05ac574804d063e31a2107c16b17022ba209cc17b02d61b44574804d18d2112c70a84c318a61eb41a7820f06a21c3c0db853b0ebe1d846e08c390d2604e47b782d105dd083e574816b009a31a470a8c530da2112c261817b18de3dd420f84f3188a43fc2208a3a82f70134634816b0d662ba410b84f10a2214344818c6318de229444a85b482d705ec63b8c75277605aa105c8e712a105ee63a817b036e05ac57482170f32479c28188a1114621143fc88db0416060c19b870327fa28d444d81b3268a19048b486570d0a230c8c3420b8f6257d4622417baeba05ae5748c5302d6165c0da832b007a) (q (ReplayFast.packedGroup 6 0x162c0fb80a1283e530c25b40a18b161054a6781f7006e04140fa805700f6065c189853d014214d420c90a886271464237847b096d071e20a853d006e01ec082810900ae106422593052e5e0b6416a8973038e065c96841c7806e01ec225853f241e14d435582d90212041402b82d512e64f04080841519c247940e39004861f1ea41ce42fd8a6e09ea15ec92f01d5066e387819a8567006c2ae8537285611cc25942a1857a5cba13fc7a30c2e18fc965962e83c758bcb7481e284f32c94570892d156d07665ed962e82c746dc1e240ff8a6e1c344f4409b81364ef2062c61504f1018e06a80f88037006c05382d5018a082c004806309f211fc37683e50992120c2c285372c46058c55a401b81fe006c062800916c21bb4031855d2c3614dc20d841103fe12ec26340ff818a00245b0847f07be3c2c78682651465006e33386ed08d2157496c80c500122d8410580630a6e586c27c8cc101fe0a843399821282e267400d81d904fe2ad2150c41b07923a9c96640ff80c61bb4234855d25b203fcad4982081ff00f449c40c588fe1624376855d16b5018e20c86ed00c6170a05fd439118d018e90786ed07ca018c06280bf01fe263a031c4190dda13e42ae961b0a6e082c5b0920f2ace551455e82d505b20b3c1fd8cb92112131cb7c87b500c612ea13cc79d0c7d09c6361882683c3144491b87528347002479040ef8c96191c3d58009126e17d42978629241e27a43ad882707d2008a056c0ef04325d741fa81e1147a5d5c453913b01f6079c10c83f52eae229c89d836716365d7407780ad03460dc413887a301ee4bd40578b4d05fa2dfc595839703861232138ca3d179a0a84bab88a5114e1fcc437913b119a03ec07b81e7019e03440bb81b7134e26a4055812b0f6e169cafe886123c20eea0d1ca3d01a65d5c453913b03c203ea056c0ef07ea5d7451e8219015a0dc41388279034509c63d18d251699068e5e687a31a4902b607783f504321e8c1b38b1b2eba28f43d88291015a06dc5e68c5f054226a44d381592eae54fc93288a51142229c17e8c590fe6211489d8c350c5e05dc07d80f705c6283c097812b03ca033c06881a718861bf43df87bd06220c4c41b9141056614c413840ad81de0fd410c87a306ce2c6cbae8a3d0f6209e44b28967169a2ea403781592eae54fc93288a51142229c17e8ba10fe62254422913b16fe18bc0bb80fb01ee0b8c50781e5019e03440568b8d0dfa068caa3849f02221dc418881d725f109e61fa821904f24acc195980484f303bc1fa975d06ce2c6c10c93bb1d0243e493d40ef87ea08643d1836716365d7451e80ef04f20dd41b8980511560cac1a7834112760c3a1bac7a306ce2c6c1ae80d30476317c4d489a72eae4e840c18c4306821f7a13cc21906ce2c6c1fa827906e2034cbab88a722762bba13cc6c10f6209e420d430f98860dd463342798c5e4a4413c93850f06178c4ec82610de503be3d887a306ce2c6c0db84070d8201c49f99265264a2e841b880ef0c5e6014154878306560d0413486fd061e2e32203c1b717525d5c11d88a5114e0dc444a88cd300a22ac1a7834116fe2ec496e8daf072e18548c28ba087eb29ccbae8a5527762a944968218873b42dc37a8401119e2fb20c2c18501a627121bac7030306479c49692891652465c45088a3134e26a461a85eb0bda534c42287f911b61adc8a093fb0c260ac445943618d361c441a496ff1bcd08661ba8cfd04320d821bac37504322eb41a88aa3069601321bad3bb1a450866597803d1a465fc467e879b06a22a8c10c9583115a21748c98c6286cb1ad41808e7686c7086cac18e0d1c710d461a893c51a4601341a880bd06c65d7442f8bad0682479caf18cde86c70d440268b2f017a34842648ff30602330c17197f119be2eb4af191e686a30d8c01e836306a202f40268b2f19fa0854691919310a646f41b28cdf0f1a105468843658a1e15e21b1ccfd06c301345d683392dd10d460268cfd1a360d445d6833909ee48d21a8cd1b009a33f41a883610af2337a1b0d2bb01790d460268cfd09e2145c691833b24690d363d4869b107607a4b7f4335aaf6250a197c2172c5d0ab63b3876f0c7d0a866cf8ae484f3090c9c24155818e01e403d84db020205543b989f91c2d097e1d7901e8427293c2818a6883df17c445d41eb8abe1bfa0f4c70d0e16260c6dd41e183c201d40398a4683c3298c0388ad0831f467c1aa40dba41e4372005d3bb031e036c20992bf0016063c06d85652c4e18342ec83f5082a604a0c7c18f257d06564a88d4a831f5cbc3d9864b0a6a0fac9e381ef0016106472786211ae65fe41f7853d1222390c35c82d51afa0b4c82383651e820654821911b1f15036e95f83eb01b651bc005953d2b9104361d495c881b7036c2b185b70ded036e1bc81f127821ec4005810d0bb217543008a2f305e036a005c3eb00161ecc3d687790eee063c2b281eb07de07a40f041eb831e0fac00587ad0f665cbca37893f0aca549c3bc8cb906e607b40f883f308364a746a5824b26e60184853895a83d30b54b8041e1ae5e51bc49f952703c232e49e18223054207e40ff959714290786b97946f127e549c0f082d3059a0dcc5ee88e283c348241b2838903d1063e1f587b1001746c40f881ed279e0dd42b2800b021a14f42a185d90baa180451783ef1a96) (ReplayFast.packedGroup 6 0x13444097f1023a02e605c980c823b105401b807900f6483c20c83eb07de0f74b978e3f2a7a2edca9b40c38832483c082809f023a105405080c301fa261408f96eb20424e3cb9f411f8246131a061c419241e041404f811d082a028401b807900f6042408f80c309fe168c8a591bb20a240241f582d307de0b1cb6e40c38186085c10e8b22824735f495c40c3a41e0424082803700f601e4050809f082a106408e811f02021e8c29488a1237a048c0f9820f223e17c4b748d7d153e0a9406185af0f1a3362091c7a326ea190c97c911f2dd235f46498cf525720584682411fa8724dd44c287a30fc6185c08f8aeb18b6560c10b80dd02c2228463591bd02b64ae208fd6eb05160e2c93389ad2d2d04764408f1d1fed043642493608187027c01b89592b8902e636b91ba81672fbc512409f813e0f641f4805f014200dc03c807b241e50f405996eb0dee02e4912848f05a61d8c0618bb9208102e605980a1021a027ca1e844b1afa0f6402f810508ea11747899047208a40b47c58f410a3602e47ef82c7029d043690790428167027ca1e844b0ad635f41ec83e9082a017c050803700f201ec08281010212483c07882a7023a3d5c6998773072a04346b5854d01663c5c8248d27207502cea1e844b21fa02ca086c0a1020a413478d90351a6240fa059cd6b01663c0478a40b381660b1c0eb814e81671b5c2a7933711ba1fb43ec889f1f1a146c7f0409f882a017c13480a1006e01e403d8255020a0404084920f21ce04341ed81510166407480d9019202235f47f590fd202a047408f901308ca027a08fd00f0dae3e14113808f0b960e046e38655100e22cc45887c910ea1eec1df87ff078e52ac2d582e10c2e4ca426885be8167483c059904300be054408f80b30142483c87381090202041401b807b00f204341ed8123005a0e4443187bb10ce232443587db082a028401b807904aa483c0788d7d2dd643f42d59045205a52cc2f8852c8247028482340b38142483c0848101006e01ec20a811d01663bba08ecdab11dd02ce90781090202041401b807b00f2028408680b308ca0544016805f21ce047c1c88867119204741c586d11be6097c81d411da41e04240808105006e01ec03c80a1021a02cc232847d00be054401690e7023e0e444308883023a1b442638497024627342588f34824740ec36b8ff0823b483c0848101020a00dc03d80790142043405984650a26017c1ed8e6902a200b4873811f0722219c464811d098e048c1b993cf0eee56740b29337051e38ea091c735266e1a1432986551b520c54801411d897a2dac010811d266d02ce0a8802d0142017c90790e7023e0e4443388c910d61f6c0848101020a00dc03d8079021a13c420a841901e202f410c84c9098252bc14886170da24f044778d2d011202d405981a12d2e3bbc474852c823f05440848101020a00dc03d80790142043402f844b023e027c8e68da1247a134c0918197051247aa091d05308a640f204fc037020204240918409013e23fa0cbc419009a00dc22584c90da2130401683db09e2028403d81010212483c07891cd11f636840de975b095618547378d7d059a25241d782ca823f112c0a8920f02120404082803700f601e4050810d00be1054b9c8da1037a5fc40e795c9200a533c08f84d50fa20a247f986f72871054601b841500f604140808109241e45146d588ef1e25043620a805f07f60434051849b09c21c5a086c41507f6028c24d80210246358205fcf071fea06a43a140a182a202840a8810d006e01ec0828101021200f435393bb260a36841678197038e07d4262917d05aa48bc8b980be83eb071c0cb8109007a00dc03d81010d4e3684082815105aa45cc16141c7832e04340a8818d2776041416787590e7e1d2c8b98d7d07b61a9436385e72872339449a8ff2832f04340a886930d4a00dc082807b0d4e4c1490780791afa23042f283fb0e7e1d2c20a84c9196257220a8c2cf0212054401e803700f604043538da10eae017c03c8c9927760fbc2b183eb021a04146be8a5f03a23af405f415180be158c086803700f201ec08284191afa0b3c16c82d507de1c149048a5f135e32e48528aaf1fd1043601b807b020a040408484190d361a7c34793c10d42065c08685e900be231420a83ef07ba05546d08d7d059e0b5439d9729106606b4210938710f1043634d80a185aa04340a88415006e01e4080810907520284670415182a20434264869f295e130401b8105032e01e403d8101021234b40e3896f07f636840fb41c789921baca5784c1006e01e403d81050212483c6be82d912e6146426f8d7e821b00dc0828cb9082a05440cb807900f60404084920f021a1a7c34791e5038e45cc6be82cf05b22304419934712e634741fd85192752081c25795c8838f065c9078ff32b921054a9e8985038e0c7a086c037082a05440cb8079241e0f5c0864151832e00dc03d81050202042435486a105aa27bc0fa815108ee048c76588ff07f607de0518ab483eb0b544f7810519721a8423d8483098e06b4c0486e9036d05460cb92a305aa27bc01b8cb90d4201e41cb8415299e45c425a8151200a5a5c03284190e6a1d149e598391999065e084819705aa0dca0cbc2d5006e01ec2b3941f2286041403c83e902124d7c4d686a1029e2f945578d7d0cfa0832050c415299e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4406e926d07de34d4ab38d53029a3e0206ec511144e1c3c56591c100220baa04bc18d0d3610643f887a908da102c28883ce81031ea40c6869b01ba04e43c1870f04aa0dec9e2803d2d2e164c20c808108321dec02086bb01fe11c404b40ffaf9a473206ec255278a1ea40c6869b00820d4cb4b80dd1e960dec6dd91210aea0b4c35e846d195a0a4400b93490179037602084190b26289c3bd870f0e8e1aec040c0bd253e0862020c0dd01023cbc29c83eb07da0f647ab8041001e5514ab380ff2d16485c10f832681ff003c1f6956701ba0fac1ec80811eae1304a578f2f0a6a10544958b01075254b44fb408181fe441c04080dd157a0a9ca1e83e907da0f641f58415001e5514ab385b904ce13a4bc2815518e6485205ccc950be23242040c0ff0172441c06e8abd054e50f41f483ed07b20fac20a800f08325514ab392f70b72099c274978502aa020491c9551053e1ddc08593cf04121c6c08c921481030fac1f480dd001e0fb4ab380ff157a105488382672f0a0554a1e85b907b20a9c97b8081278206f414485f71ca205d477e41bda20e4f041f583e901ba003c1f6956701fe2af420a82672f0a055415383d92a8a13a4a1e85b92dd241c490a40ff8ad6441c06e8abd07d20fac02580ff0c3502e61f68881220e037455e82a701020fac20a800f23963ee48dd980d04ce02e42a689d307665e1480f419999e6062468b4197add22c920b9d6e9250258ba0aacbed079e554207fc0ff057d052e03a935a823b132c50884f716a903767f9814b001e037420a819881bb003c08e804307da559c1f483d9082a10642c9815502e607ac06e9443032e093465c93c50eea38fc16986ca832f1064b4b871a82e7003c0a580432856112c1f683e902aa157c025954501020f641f5841508324f042d880ff1a761fc43508197071205ca0cbc55f2f3a2f9c506417388321d1455f923515c24f24592414b801e0b5a099c1d901d5047608e855f07da003c20c87f12ace354a08ec11d1b3a50f208ec3ed001e04742af853701ba559c845411d882a261400794fc81030fac20a800f023a04cc0b98197029602040de89851de506f6b4b8415041d0666133978529f902060a5813307da10540078419044609340ed956702161ddc070819909722614040893e83330fb400795452ace088c0a5813307d635ec7794197a87a003c2dc4173801e052c1f5811d02661bdc9af8de923ca0fa41f683d92a8a13b47ad910f2fda2afa0a5c56b0295059620c983f1a1a4f7c683415badd22b320a5c133023a0fac0078f2f054e2af414940ff8b62225c07f8caa8267052c099811d07d20fb41ec83eb001e55140aa816502b650f20b2c4c72089056e825855f0b62211c69d8abf117649bc8224155aa8a16e47788f5a829750f41c983eb029607ac159861a829712f482241338b26357c099841901d618ec46888a9082a242c566413384aa441a091c4192e0904761f58ff8821f185430b8c9a82131e943d08c54820b168c2d38332820301c41b140dd8abe2dca061d43513ee2d1a050c6d30daa1b5c8a9409f811a1f0ca6940898cae00146bc407b8d8a298203cc45f07ed013e20c804d177e0ce4686400f8142013c90780371b76573c9e0809f0832105400783eb119e0f741f7972f01860554a9e8aaf06aa5812007c4150142013c90780371b761bdc9e0809f00f201ec082810101e2042408780dd128e2614044800f091a1304225811d1c165afc557900b1e12053c9b88ffc823b477c0cc832907b6052c3b9410fa41e00dc0278109014236ec37b93c1013e01e403d810522e6477c1698f71023a347a084c84710c9037620c804d009e4f0409187a306ae1054080809f0142483cae782a90dee041403280f111e6056c08496e9189626845708c250c2a0374ac1821710fa055c97c88a1097a38e40a891bd0f8e313478d8faf251e043c099823704510426050804f241e00dc6dd93c1013e04140808109065618dc705887111fe2abc1ed8fac82b70284027920f006e36ec9e0809f18665ba419583311c1630c20a8c7a30e421cac39685212dd222844548c4b186630948de835f05c24a3a091c4150202027c050920f009e573c15486f72782041403280f111023fdc7838ffb1f363fe404681230f521b94ba3872d07d23fa47f58db105a614cc9b841239b76448475c955d18da1cb41b5411d8ee60f6c4d78e190981030e04f8037020a040408489591282385a027c037082a027c03d81050832030c9e793c30f260474027804d1676329468a9583042e22840b091bd10f634a43c6933119ce0ef44ac8e191a3d013e06193cf0eea1e4c01b93c5241e105404f807900f6106402783eb07de0f74b97812302aa38fca9e81192a6d013e082809f021200dc20a80c3278a4f0c9e78793023a013c44093c306e64f1458882d30c3a3ee40b986432b064be445085f1237a32a468c878d19d5013e32183730656095463c8c2d136e2bac62d832f2b06166c45097f1162246f4422887b036e311c94792e50306503c027826e823b4f3c3ba8793278a027c0508105241e03c4b7584ff0992112c08e85a31f5641447fb808d024618f48dd937120320fa424090490fae12c2091d20f006e027c03c807b0bd20fbc1ee863b2092055471f88d1157e047e4549582823b028490793cf0eea4f1404f81050832) (ReplayFast.packedGroup 6 0x1c04b69844b016204a4bdd841d0cee12440878b0f05e9043e20c841519e6048c0078d03098e54fc1cc88f723b63aa2085c41901e2013c063804b017224b4281899f01d605cc8f388a50fe6470c65d841519e622540a38cd72d2e1e64007819d2bb60b5c20c8d0309820564283840281cb10640758123001e05947bd805f1d4102e620c80e5173617c405c40e5ad2e105407285f1027d013e02580c70216043c027814d158a490c5cf414d818e012c085810f2d2e03c420c89050a52229c45688cd10ba53942d389c30c2a105467b410f8b824712085c0f10096031c20c822306f20a3c08580eb16aa2f8c1088617161a58ba085c28f04460de4063841902162efc5628b791782085c0a6410b851e088c1bc841902162bec59e8b3f02fe115c17188cb10562c2a085c28f04460de4085828f04460de420c8d2f02a220f41718cce8217084420c8e250a52229c466810b082a043a085c4191c4a18fc2e990c681e3012c0638419009a06dc10880f117ae042c62b822306f20a3c63c8c2f029b169494f410ba4862bb2078c0f1018e06dc8f388ad10ba4c5488e841502a903c602580c7036e479c456885d262a229c46688a311b61fe445088450a06084420c804d0f46042c19b870303164ff48f18129055e19dc16d8355044603c2085c419009a2f1c61f822306f20a3c62384571845012e06384190096088c9e7837919720a3c58887930656053402681b70422056c0788c2302de311a078d1e71146236c3fc88a1108a22a42818211001e03c41ac889b232e2ca4381818303164ff4053808d23c600ac088810b016a03343e987c7229a20c4a698ba305ca0d7a0adc21108320134617816f18f105360258cb9279e1e4c007822316220a3c1788379018e05340b08ac516f2056c5c9416184460de41478b1102a232e4108817f02c2322c0b78cea82ff084457d816f0c390586108816082b709ac0ad4161882a043c0ad826b051632a20adc00f1cfe3e6c0ba82d31e59054620c8d2f167a329c6749585114246f420a878d1a2d053620c811f029a2b040a38b12829b10640a68b75171e2ef4ac288a1237a10543c68ba4829b140c0a68147828e226a0a6c041001e10646739227082a32bc4c280f5071643720a3d1e711461fe428192a7050e465a08fc92d1562047c20a8b70823f36bc08f88d080fb22041f98ff8809701f40639697009602e420a813f828e04fc0c481b6828f051cb74833921c62e9a0a3d0e318b904fe281833d068502e6b4b8415017204fc49690e319ed04fe8718c4a8173438c5ca404b8832241403e80c7009a013c0b99583030e4c2c4508b9b237a0cfc0b2841519e6012c648932904d2063ca64407d818e04fc03e80b881cb061c0b940b988320134482804f02e6061cac18b9b0172228445188a7067e140c20a91bd0ff2233467980e510fe4ca41de828727ee05fc68383510a0e4b1a027c419009e09d203ec419120a04fc063800f00fa17c40a382790172560c20a8617114233dc19791bd26d24a3a0a3c07d0be21064482813f018e056cac196e911420a1419c91bd16f210549948ba680fb04fc06396970082003c0a38c2f18ae2bb430b8b810dca5ba4b178c7911e62abc2c986c300fa4faa0a3c0c7036e1064482813f2d2e010400791e70a06228445691bd10f6217498a8279184a185c20a962f0516312c5a2859318aa05849478397075e3b5462782331b6212f495c8147189a04c4231413f882a05340a885f10097031c0b982b90082003c20c8905030e2e6c65d91e7114a22844728845027e164c02595af257a605468582692f0a4d1486e867519ad04fe020800f027e4faa0b9c4190e8a2b040d78b2082a3053415c80c702a2056e3a2819682a310540639697008210640ad81512dd20be45c34151818e5a5c020800f0832343467b8a9f0c2a58bc2c9815082b724140da8d0d19ee32fc30a95c32c5e0ed47f5414d8572053447986e4829b10540a68155818e06dc20c804d2d2e01040078c4b0a061854a71828b0b2631540a8c0dd2e9d053606381b7262a332442d40e59202039466b41478832054402640e592021e340cc40e1897a534206fc4151919031e063800f2a5a038406f8155029a48f40a3832b01ca106402697f10b72147c1c484c901ba164c10b817282ab087c00783f32a5a55141f780df01c2074a0a6c14d043e0684020800f018e051c1a38d8f23960b4c16a8fb9301a05d40ad901b222605520adc8f120a9055620c80f100060ed43f3904f0f9a523c3f88f90829b031c007952d01c65fc40a68881083201349ad90950c2e0554020800f008e0e5c10b81b52b72228443d8415168905562c9832e829b087c007814d05e20d1c0638146829b003caac41398082003c72e413380824faa052cb4f0149037606e800f0082243206ed3c101020104007857504ce04cc06e83f3082a056c19581470b8104ce020800f082a04cc1b793eb130a1e3a099c41901d6010400785f1238a0a246cc80c707a5037685f904e8103003c34d87a9278a020406e813304ce0dec6dd813906560534aae94ae829b17a420a815a82671a6c0c68a27083207a49e2803d2d2e03742b785930102105409940ff882a4e0206ec18d083203742c285610e710376020800f0db2025e25e9076810309540c6869b0082003c20c8081012e15d451386e70ac2)) (q (ReplayFast.packedGroup 6 0x5ce482191231e8105267c38f3b2052146c7ec4147a0860464820413f8dae1cac21e413984e21722035ce8b26c22fcc9ad89fb2b0a229c89d806a826f0c0c9304133a0361cb480e412780265012091c69b139101661ee8058823f3e447c9872b1f19043e82790510e564122085d6410fe903fe2f5867881e31c3438c835481cb001c43540e3a58e23e466d92fe81c35a5cb748b9b01bf18ec94a95b881bb023c089936d28f5036600780388177086c05d93a72bbe0bec4538aff1849031e7f28f05050e3e62062c32b1d1616bc545943901a60db43ee913b237a229c42c881f0a4e14a43b583ad05360d241358cd8817f1064042800900264754018801308320214004940522f200d46be83e100fe02fcbfc93c72bb21eccbde82d303da031402995c9098e567434083fb2b524582062c01308320214004940522f200d403f8053008a35f49d282d107b20fa42b5943d21061b847a08f13205a3e2c351904112f200ac1138abf03522ee43298bb30f9e152a05fc01308320214004940522f200d46be83e100fe014c4b480bf003236fc78982d1228902fe20c80850012004ca0280351afa0f8403f805311263fcc34084c905a25674ad4846b08962d8c05f8f34817b004c8ea40bb98aa29ec3998c2c8173053cb0240b192b60b1c0a44081ad2e4be2009c01307d6020432595c880270fbc1f5864b010254dc20c8013024e36041f783f300ba0fac32580811cde0fac325808100320a5c05c80b1228a06a40db914b20120b54163936e817335f405c81b70352451205cd1631ffa0b541639733018102c6040864b07d615946be8019052e00d432684190aa20ebc8a281a90dc618047ec80b1059e0b1c6c897f92149004e1f58012816f1cf44f540138102004a058d17925d10206209978501020b0204bc00904cd0206209803700ae1064aad813680bf2a3455082f91499013e4f4941080974fac51390dc808f125407084928083025cba7400f8096011cb7c804b278a011c34d804f0082003c20c85c300be58ca023c0470162013c025834f031a0104007841905ae02042e180b711da078476940b78096013c00782d70102132420c85c3069e4b14288909c8163013c0258047069e003c20c82d70102170c26380b1059245f4476897a8163010402584f1009e003c16b80810992131c24984a30096013c00782d7010210642e1813280bf039476a404780964f140278041001e106416b80810b86131c26480b100be0fbc9368e490d5e011c21483048163013c025800f05ae02043c2404f809e02c406f8269018e0374b4b80b7017256e40da88491142324c8de9329143902e6027804b031a038c15c82ab248a04e205bc04f0162037420c81b51a162c843cf9583114a239405c82b9027202dc65d40b9914246f406e8419009e06d406f826919224ca47d9404f8162037c02f80dd0096031c0208419017203f402782b923ea3844a1496e91a16335c5cd8b21030648ec7348218817302c406380dd2d2e012c0c68041001e106405c80e305720aac1208243082a02ec38d40b981be02c413480c701ba5a5cadc80b911420b748de85af265210540f940b9809e02f405880df04d2031c06e969704aa0314adc88a1237a185c13f828b05360a6491180d9047a5ba4185880e809f012c05880df00be063407880e305720aac12180b9248a013a05cc2770f160d2426480b9063a3762078c04b069202c406f805f01e25be43c240f181be179402580b1018e0374b4b8419009e164c29b93b922ba08bc0e6871a817b02c406f8269018e0374b4b8419009a0424adc80bd114a2b8462a88e50b4656bc61982b904fe309205ec419009a02c406f826901ba242c45091bd017a131c078943905724ae43f1823311f903c605880f0817b3fcc05880df04d20374a1c82b90fc64ca420a81ca8163037c02f804b0d36225c278883b065602c404083c10d5a164c07f90b904d2031c06e969708325ba420a884713ba20947ca827f0c2a02f46698cef16322e543fb8cf081ff1ea41b040e5882a261206fc04b01be02043d4869b0162271c020800f01fe437206fc04b031a4af406f80e5036a031c06e9697109204e46498593253d039607280df001e3e6c025818d257a03740208419036a342c5908c911cba489c13585371976457466b40df81ca012c0c692bd01ba031c020800f0832037c0b580fd11d63844b748cd704d63e7c73f83b1082a26147d040df81ca012c0c692bd01ba031c08585af11d603160628af119020c1c64440c5ad2e56e445388cd18e2324c2d180c501bd042e30b80e50096031c06e96970e3e0104007810b061a0d24ae288eb2a8a0f7c9ea962f07e60a342f78593245617ec1c2410b8c2e5a5c085816f19b258bc135922a82175a5c08585a324362472085d2232dd10396025818d257a031c06e9697083201340db80f128721f8c47595b90c2e22b442e828b01c903c606e80c72d2e1064086804c81cb311c4698c5481bb4eec02540b98ec611f416d40b181ba013e020800f2e9d012e078804f0162012c65c828f0f32031c1a0811e809702c4147822306f2012c007841901d6357c65c82d70aea131c72091b48163013c063804b01e202e48f388a1113222943f9892d0a06267c20c814719ae05cc075833f0f3201048e18cbb056e105407285f30216341c41293f7040a) (q (ReplayFast.packedGroup 6 0xfcc1ee83fd07de004c082824f1fee377c80c904920623c5c206808f0cc64144483886110da0f142e785d10141026611b809928ad090600293ea847b18bcb3a4099846e02649b942398ab6004c5848a190ef6063c39481ff0329081e0c780e9040d08de00282668453004c3244227ab0a2294472883f0f3e0c040ab82e704e62dec2cf422587b21d940c74223847214620bcc35d01a62002007c00f02f101ae007806a80f7003c03d421f801e0af204dc00f013508760078320815b003c0564195801e0652109c00f0425083e0078308841b003c14a4209801e22fa103c00f0e99041e00781068387003c0e14141801e0502102c00f0e8107de0078c1083eb003c6a541f3801e36ca0f0c00f05d1076e0078e8883b3003c6ba41d7801e2ff20eac00f0d11074e0078bfa83a3003c74541cf801e54620e6c00f1271072e0078b4a8393003c5c241c7801e2fca0dec00f29f506c600781c8835f003c9de419d801e595a0ccc00f28f9065e007958e810f003c043418f801e106a0c6c00f044906260078a48830f003c53f417f801e245a0bec00f122905ce007892282df003c490416b801e29720b3c00f14c105960078a7282c3003c53e4159801e29020aac00f14e105460078a7a8293003c548411d801e29ba08cc00f14d5040e0078a8081fb003c54a40dd801e2932062c00f154902ee0078a968173003c54e40b1801e292a044c00f14a502160078a5880ff003c542405f801e291202ec00f1531015e0078aa080a7003c5534051801e2a6a023c657102654aa022c2b7104100e608e8a11183100d634c830e800b0114007800526be1174a618abd010a09941ec83e907da50f401c8569017e00d403f80571c9e45e46be841b03aa10fc3bc8781303e254427381d10d22410493c8118808b00142b4800f017e00d403f805700a602141328e4f22f235f4ae4804508d2106c02384c702aa1a3420b97a70529011e0d883cb09750116007808504ca00d403f80572b920114a9b800505b20a5c7378039017e09546be82cf008e13ac10c859b05aa142c1d78fd91bfe3ffa023c00f000a393c3339821000a15a400780bf006a106c4a883c9052901160028569001e02fc01a807f00ae014c0234039800a15a400780bf006a01fc02b8053010a099401c95c9008a011e20d847b01622c1c4954045801e02141328035000a01fc02b803905b240640228d7d2092017413290492032011c82783dd00a1011e2aa8f45256a011a02ec2d905aa0fcc8048f45209e06ac2aa80478dc6011a028c2652062412480c95c9204a0dfc7c78227001e45141fd802d011e01747a292b508b6222c023c2cf1fc500e601a800f00fe015c0428265204a0dfc6be8f8f044e001402283eb07da0fa41ec935f29863c5c827904920623d1481d802b0b960372002c051006a003c03f8057010a099400290251afa3e3c2be9051028e02fc022841b098e13241fe849707421ee44308047203245d401c8f4508fa4122023c051028e003c05f803500fe015c727856b008e075201cd175120e3d1401c8f1680a300d4007807f00ae0214132800520a202fc0288e4f22f2573c05c8971016254dc80c841b02fa352c8a2904f1c5a091c7d54005801e02fc01a807f00ae02141328e4f000a40a402f95cf017202c4a9b800f006a01fc02b900f12e202fc028808504ca45e420d817d1a96022202fc035001e01fc02b8005205202fc028808504ca393c8bc805f12e202c4811841b03aa05f46a5900f011345148138e2d048e3e8202fc00f028e02141178047801e02fc01a807f00ae014c20d9689098d00160a3800f017e00d403f805700a60214002841b008e131c02f822f2d11017e002800f028e02141178150808f003c05f841b028e00d403f8057010a099472795cf01721ec4c0280b1052a3ae416983c905fd00161d78147001e02fc01a807f00ae02141328e4f22f235f400288b92b9e105c05880b92a6e3fac044805f00ba1594b9980c11512011c20d84930cb2138c14a405fa03a3fac1e7901b0e56017a05cd5cf03a902261328dbb075e3fac02b804504ca0954044810305a60b1c0a44089aa6e0ebc80e854f1f0a1b442b98ffd1e4e1cbc04488f31fae0b34b99852d11aa235c40487bb1c4608ec2d540b1801e02fc01a807f00a2015c303841a800b0ebc0a3800f017e00d403f8057010a35f403281591fd6407436b80b1000a106c1f883ef07164e14062945501750016132805300ae3fac80e854f0dae3e140079537000a1c7c01e808929f63f5c8a282c71b7e133c2434005a03a153c7f586d71f0a003c05c81671fae03f4a1c8005011223542f8941920360174acc40b9858e3ff43978d0f167e34bc63c87a526c60cb415b8cd08163051c01a800f00fe015c029808504ca393c8bc8d7d151629ec0b3848701620adc1c584cf151e02e20add03f209a34c481a4147801e02fc01a807f00ae02141328e4f2b921bdc2b5943d028e056600783d90ad602fc01a807f00ae014c72791791afa106c74481d5087e5a2444980fd151650e411d85ae828f0fa41f586f7083607543bc89511b4649e4473814682ab189c315898082a3003c05f841b006a01fc02b808504ca35f414a83cb0e9e3c942c884c709924abc2a4414fa5721ca426340bb801e019405d8d6c82935ccc060914526de0ebc0a4414d9fe6) (ReplayFast.packedGroup 6 0x4afc4e3801d001604941a4832b0d361ea40f48897216e283c27896e9003d041e55d8b2d163613dc90e409f81a2027a077c01d00e24eac083801d007a065c7f9800b00e21a6c368871f01de225c37b84f10b26148c452886f077610f40a38ef4820f049419596e9003a002c038803d032e1a6ca2693ab089e1bdc5cd8593112e08ec9898b6f072e041a077c00b024a0cac34d889709e2148c45288a30fe61fe40b88176803b04940a1844b003a03bc0a494af00a90526077844b007a04941a796970692002c195869b0f52052402685c51392169ca1e814f1e9606140f1414f824a1a6c373877b0ea61aea0a4c0ef0a5e41ea077c03d024a0d3cb4b834900160cac34d87a90f02368c0a482a3029e18940778f4b0809053e02681c1031e4a440bd4149824a183c3c3803d069e5a5c0b6837b009a164cb17401d828604941a4800b0d36052444b801d029e06ecb7241c1aa3e076cb3041bb801608041698261031e4e14b3083f1032b44147dc845f3019053e0a1844b02921a6c0f48a2710c905260a4844b295e1a6c3d4814f0de506160c781db102e46120a7c77b0f52002c34d81251392112ca57814f287a1aea0a7d61d0ea5050e0a1814981de02f20a1c143007a04941a796970692002c195869b0f52063c4e48149097a063403f8181029e01342e2817b8b4e078a0a7c18f097a01fc01b800b0656053c1bb8185239605ec1f690cb008207720c2c073043d05ee74f90cb2395053eb4b96e92b72229c89d88cd029e2fc45a4816725d62f620a7c15f16de2bcc93d81028293086471e96e902172e5c05d810b2565050e0a181250d36002c44b834f0656144471e41438d36002c44b865d09e204941a7803d0656144410c81d92dd24acc5cb4125869a049434d8dbb2b9e233c6fd41258ac21a6c0a1800b2e4a1d8c85887a902921b9c3c18711300a2864b90818f03b60fc41f4820707b64c64208917303fe1ca493a97cd024a11420a4c69b0f52053c0a1910b029250220a7c69b0de105262ad851c81c34d54075405580aa038206fc01301bd00d62888034821318cc0844145800a0a0a08bc11717cd050e0098b668073082c01c4015802a092208bc90903d50436009865081db004c99740e980265c9a073c0131bdd022e2a9808a81c7170c0ea40e19a6a122206fc97d0bfd02de98380e68143004c5b1409988d61c4a040c0710cc900ce019811680f30a2403c407f874e4612030c0dd00e62b6202cc4f72565014e0568c4c809f398c21d8f388073004c69c894b009e27a4150400b80b2014c00980391376176c0c7929107d63504005932f2e5e2bd41f7933300fe122cbaa806080ff074400985e904324f541b8406180b2004c0c7840f00a60fcc1f783eb007226ec2ed932f2e5e2bd48468d41092a01840dd93b502860e8c75d406180260fbc02980391a820fac997972f15ea1254169805307d6004c997972f00722bd46a083ef092a51bc4dd85db0802002c1668323155501660298013007226ec2ed818f25220fac6a0800b265e5cbc57a855b28de164c2f4819507de07fc999807f2ea63aec10c83710c2e074431c4039800a014c01c801300c2158cb138d390842549c02c893f26e66024125406180b2014c03080131bde39241668bdd046d0186002805307e60f7400983ef2e5e016401c86f71b760fac0308541094608dc1d5800d2b690186b99849309ce02b43fd96e919f6340427a8ed28073016402980132e5e00e4207967c8073016402980130072018400587b5046e004cb26856521220262030c3eb00260fbc02c8039046e4dcc25480532e5e561c2a08061265e22245d582cf059a44c201cc05300264cbcb978889257e014c0098059292a15d41f983dd07de03ac1f5818f2e5e17a401b95870102041476983d30072084c07192c91f564c840578a928103053c2ee8e5c80ff004c0ca81f912fd01661f5824080a700f4009818f00a601fcb548d8503ea03a40d7946f0b0a05ec0ff82f303f24b3407681db0c0657c4659979300b2082ca8983ef07d61aec0408ebd04da05148524081809a07cca1c810c80ff001489c8013031e016411b8dc30c06182c9b9858f1c2633142a4807f0f0602048ce8541086a0216002875c8103180c3058059046e4dcc6628e13007a0fbc6e18013031e01fc3c187ad1a6a163c029937f07ba0fcc1f5844d059a611c7b492f707aa59b4136407f846e01849b9895d0479014e02c87a900a608dc305860309ca02dc8f6405380b2004c1b481e90b2600f42f488cf0c1e028402981f30c720132029c0a100b2004c1b481e9119e183c01e85e90102028402c801306d207a4467818f0c5e0fbc18781c10656180c4c18593007a004c0c785e900a64b2407096e91922341c05c84f70309014e009827b010a01fc02983c90872086428092471f8a3ea203fcc91190e277c03f4085973602144ef8b8e81430164009836907de0c3c1a781c080a7004c050814900a609ac27b8fa88143004c05783f305023c5427b8ce280b300f4009818f0c160fbc02c87a913b6028498d830f0a12538401b8239106a6014388870f00262c243bd8a190b26004c2f483eb2ce61aec12380eb2dfa037a123c6cf07aa5f347c040a18d161cf42c384be80b3004c301860b031e170c050857500b20fac12793730b1e4832050c0130b86063c075833307d6)))) (q (q (ReplayFast.packedGroup 6 0x23744418869018e405c8088f391a56404a063d175040a013a02ac0550066002c01e8da3035e186405e40558066002c3b1834f007a06bc02a84ab031a285a02ac03300161d8c163917d1b4600f40d7934f28ae2fb4021814107824afc0a6822f0dfd010e019800b035200140ef83490d4e368c5f6844b007a1c7c16982c70386010c88380a100aa09841f680c705fa261c18c84371f8d031e0088fb9018e07a4c0686832395070e24a8493017a128c8c280b7038218640d741c19f72031c88290f7010660320d4c0330352070435380d907da12520d4c1a90383007426341a98e3e002c019844b0d4e077c085c011208e3c4c82082d3058e154c7a08fdf005606a448940338a2202f401e83f1277613c40e0803303ae14340e1832b246a042a0e1c00b00220494264910283831a6c1ed874b0e7e221c1f496f9045a07040e1974e8067002c01e81eb13ee0fa401981f3024a0e3c264803f1dce49520f9c2d303d70fa4b9c801d099107a687b8fb902ea00148e541e38a665ce20f0d291017907762c98233046d031603880c483b73a8c73191751d25041608280ea83831574417400980120702070c00901c1014e004805283b3002411240a580120292056c0090159075e004821881d7002407541d58012109a0e1c00904190136004804c837700240e141b98012076a0d1c0090fe1067e00481d681c700240714197801216a20c7c009275906260048d52830b0024ac9417b801224120bcc0092a9905c6004818882db00246484167801233ca05cc0090171056e0048b9a82a70024685414f80122b020a5c0091a0d05260048ca482730024643411780122dd2087c0091299043600489d081d300244e740df80122c8206dc0091679032e0048d0c80eb00241f5801101963c5478780db157a3c6c695888510ea01d41e140db9e26032e06d802707d600440748d3101962af406f40cba06a154c06540e981b640bc0479041287a2af422580a10012044c1c187f11fea4b847c640df9a6240b206dc0051d3a39446988e96814303a400283eb00221534a1e844b021a028483783ed08ce036c78d8e511e2208d477e40db800a41bc1f480df07b20fac00880db0dae043a06dd06f01b63d22087d3270e56043c79e8f3f0b961954a3d914f224d043e39580cb0a5a07f474c40dfa09a3a747a182352071028637b96eb000a0fb47899047287a0fac00883e901be41046a3847501420e247a0803d03522b0a086c3e9287a3fd47f9906f07da0f642338f351e0e171c7f740f187fa02f2074cff7208650f41f580110a9a001474f90510896120423c84671e8a043c824903b02ea009c5148d6f1fc60b1c80440dfa0821cac81b865508960f647f9902d224e172c29540db87d20f64153815a817f24c486940bd8012063a050c3892dd61bdc59f4099800a398a04bc3ed231d01ee7fa8fe91e6a3f4c7f58111117901d61fe818e80470a2472840179e2239441d883d300b63c32008c011000a3a82009d0ab064900460088013203641bc822401380120194008838d00520ed49df9045209e006c04c9053207a155c22986550722219c46494710e9100468228f47000a3a847fc8175004e00441538abd040240f4829904b068a13341ec9032802300247a38ff9000a42fc827801b20a64efc3ca858320363a840ba85610fe212640418d5302263f941d2903c8013004c002801100121eccbfc8017028a441c16380e90452008c8be92328027002488384130012004400988ed130a001401193eb00bf15845b940138012001400880131d1d005e008800903c1004e009807500e6025cb91805e802706d403d4011817e02f40098009017a004400b9805058e04e200bc00921b100463d78011002e0432018c01d2fd9005e61b80118c8e18c490780110027177c01140118bbe00242d686e70a5e0ffc2d98a2712fa036c33881b9027200c494980a1044600c42d685b3144e25f400486e70a5e0ffc06d8671037204e494980a10036004400b920f0da2004c225847d0a26063498b825105ba4efc76f804f0aa64cdc46a88dd106221a4a9588e11fad036e2d685b3144e25f437383ff0a5e005c3d780310012004c2f085e307f64b0c24684c10a2603c45579173041d0046018920f0b6616b43d78009002619ac4b1801101b61b9c51385e1004625f42f183fb08ca1814961819f2fb5036e008801701b5004631887af0cd6258c2d985ad144e119c2f1942b0022037a00bc5b30b5a104c3d7915127025e1400b86c10f0625f408b866b0946111c0d184730de9045ebc2920f022e008a0a3c16700ea017a093c3051d1e052c1b740b181a203ea04bc07500e602c200cd011076a3a5a004c005012e002400c984929f90066002809730920524002800901d2051c9f58db70086049c58183e9054e0064b1a920109ce2ee436b8f5e8293001404b800930020f649f541278012049c32e8abd2981037e06f8446828f104c0a38009017e025cbc293eb07da3c5a0a3c009046e5e1405f800929fa0024b838009242a00249f5800907b20a9c837903105ee3d4a0a1c0371d1d041e1158661100903be1698e90813f022c1638ea4806b140c93888a311b61fe44508845115a1e641ac90f127fa060c0d98703232e02a439b865702a605e404f87c6803f007401a801d00160494077803d06561a6c3d489c9020e) (q (ReplayFast.packedGroup 6 0xb142b087490f2a160c80681890da2154c4e982db074a400a022c025008a006c16285610e921e542c18189024a0fb416d83a5239a0fc40dc88710926067a022c02500220a14002803b07da01147318e9f1cfe3a4c8c5808703420fc474e813f0dc63a8c1678e8c808b0094008828507da001401d80491f56021c1f8804480930094008828507da00141f88045033a0482022c03d23e649cc76981750e6242b403a806101b60644133823b0b1e376457d4025804a0114024800d808e003408540498022011c0028289001a463a022c0250012011c008920f0e920114a2a802380460ec478682891ffd011600d839a804b0154004802500be011c00d8005008a4c5c02d804904ae0b1c7bf405b858e016a024c00900be01e4163804880f3011c00d82c707621d247ec80831dbd01260ba8f0b1fae3e140df80490f961f9403b80af0e4d009600280450012011c16a80a1004a0f9c8e682c700b601e413383b507661504807407984ba041202dc0651d250096012805b058e019202dc05b004a01e4008407b858e3f8a03cc0a116860b1c08591e110d61fbca7f83b51fc5019674680831d450096008854d01423a4c80c8f0b203a009416386d71fae506446e82d30fda3ce40ba94fe80b705d402a80051d260b1c746808305aa3a8a022c09900aa00240328017a4e61d24027400d957a0282004c009001a0b54c02400d800a0024023801105aa45cc16791830ad21a6c00d8017220e601c00680450aea20cc07585f1144501163478047003624642158928802f011c00491730036099c00b809d014601149428178808b45cc02380091252163c20880bc802f36e4316827c801300cc0238045002e016c002800880b7005c1699804801360141bc820900124fac1779373074e08dc87a807a801302f4c028379041207c40238009015a12f403f805b016e01ea02dc04708ca1584163807b269a0c6a004c0bd03c65ccc0ca80090c0d005e0238017008b0afc0504017800a004400b82c728aa008c16683b1008a3b7c0278fff00f23c32022c011002e0b1c0119183059a011c02284bd03c6010c0eb81ef018901168b98047074e17941fd80bd081e1304b5f8507031a5c4405989b90089005e008805b002e3fec78d8fe7051208ac806848505a60444087901d1e3600b42aa817500ea02bc0488135023e1f9202dc04700aa15ac79782da802f1b440088047002e51548828feb1fae0b4c79c93170222016c04780bf018223746be87ed05da3a4a02dc2d31e723fac78585530da2011c90786ef1d2605d403a80af018e37141a39733034602f40dc81b10301005e3688011008e026c90780dd08b2114c22f80e500b60cac144801705b5016e90780ef00b6078c79d405b85a6400c02d8ffe81df0e5c1d880ef009d03960b8973281bb154c02380bf11ba21a48f083910052394205fc553017d026e2a986d1008e023c04d8867119202fea0c852d266e17c439581d708ca3f8204dd1e10215011e0a7804701ba3c4a023c04705a6026a023c14f241e0e24789809b208e3d04993800b008e249480a9739017e03941c8414f800a026c16a80a12e9d026e881809a8283002ca2a410b800a0f4a047c5e9011e0504047810b08b205c40a78163043a0b4c01141719e2a0b4c144900682c7023c2f483b5227e0b4c804414f9e260a241699004811f042c002808f08be49ca047c10b07f20a249a582c7000a5ccc1f3854d1e723a4c7eb822b0cae04441ed83f9262e40440f183810b96023c76b900e8047008c748414185a6515208fd733203a0df401681e307b640a4a569034821f0014751410b800a42ca079c0332e7255c402140dd862e082c008828909dd031e56285f1029d02fe01980af00ea026e005801080eb03742f8817080ab0014023c3d907d2004401982d50142157ca1e82c705a6112c0238389054e0afc97b85bb0ada01542428f431e7a3bf479f85531e52365a02ac07502ea3a62023d43d0896441c16a80a104c20b4c163859307b20fa40088055008e5d1c7fd8f071aa23f4c2a993271225011e00883e907b20b54050859305a6441c130943d08960154163809b1d3a3a347518e7505be011a04dc3e907b2004416a80a10b260b4c8838261287a112c02a8075058e009c04d90391fc2413423385531a8e28a204dc01107d20f6416a80a10b260b4c8838261287a112c02a82c7013617c408f872b021e40d47f380bf1e35026e1f483d900220b54050859305a6441c130943d0896015403a82c70066036c4a985ef013640d47f38f1b1f2602fe0478a368137009c2258a291fba119c0854055858e00cc2428f431e663cf477e8e631e56154c39586572a22172c04780dd01b62354079886d07a2058a021cb330be2075a019c043287a00cc0058acb001600cc02a807b1d06002c9dd8033007a0d243889339057606b48c1966b109501ee8b982d5058e070202ac0430066002c008803d039a050402a869b0d4a1a4ca1882cf05aa06740d7809b277601ec99c9241033602fc22384eb048a09b202ac03300161d8c01e8043028207340de801100aa0b1c0d7809b0076066c22181a9018e0eac8bb85350b06163c133823083535ccc81f8f4923fa407481a8fe70cc2543421840c7808600f40e68055001600cc0a081af0336110c04d8763058e0044b9981d70bde1c7c794868711aa) (ReplayFast.packedGroup 6 0x1440bd802d2d2e01848388525114e233489d88a111322294437805500ba57f42d380730776478400088612a1e4b3a019c051005a5a5c02a803300aa018c0168b9f02f65a5c03090710a4a229c02888cd1f9e0e5c0bd8cf70eca0ef402d8996805f01440bd802d2d2e01848388525114e44ec02a802f173e340402b8b2480b7169c156402f805a01840bd969720e21494453913b00aa01440178b9919f6015c58f403380e64f5a017c05102f600b4030907100aa000c01796970a4a056c453913b00ce0172017c17b005a5a5c03090710a4a228444c92cf07020144453913b114a1fcc02f86d100aa00bc0eb8b1b13fa01bc6da88b703ce05dc0d3803327bd00be0bd802d2d2e018483885251142226496783bd00a2229c89d887b00aa015c06f930d00b62c640178af280b74994a228d9a80af01bc2a2846101c10146016808902f65a5c03090710a4a228444c805100ae4b3c1de80b9114e233402a80bd02be040c017c765072e016c9eb402d8342018402a8003005a063c0e98eb52eae169c03988a5114e4434437913b119a033c1dd805d159e57f2016c1a100c205ec02a80030a422294453886f112a44ec466806d029634240288a03140a169c032821b00e63f3c017805d2c5e44349eb83bb0ee2184c067802d1ba24c74a6c87d302ba278a036c1d102f61484453913b03420154001800102aa017603980f6800305ec29088a72276228444c88a510de015400180010172032c039870123de03ec0b380cd03ca034c0678b2709b205b41de862f08220e5c1dc83b70b4225ac6e884530e4900060bd8521114e2334450889900be015400185a702be57f4b17861500ce05cc0b780570002040c07e80650fa621b489694ab09ae1074212842300ba02ec9c284bd0b19019e2d3962f0c22185429088a7119a0ab4452886f00e644341dd81e5019e2c9c98e8873282501962ce85ed0c75018602d806080c705ec0658057192a3374bab406180ca05ec03392650436018c02a8529114e44ec07d80cd00da056c5ca93d70c5e0182036c065032606e405e850f03764b5c2a093aa80cb019c10d806302f6015403680bd0a524bec4538781227603ec06680d30cda01940b6406d82b62dbc069910c80cf05ec02a80b900ce040c48d804680cf015405c85a703a2019c980406382f6015410880630172015c8f388a7119a169c980815f072e06ec081406382f6499410880550a52229c89d80fb01a6018c0658cf7192a0f243b28065872e169c980406380ca018a033c3970375019602a85a70011018e281817b042214a4453913b01f6034c066926500c64c04030c39700c1018e30794dd02ce18bc0b640618cda02f202fc03700aa017c05c8153030a01cc747405f800631543cf81d1032e000c294962f114a1dc447283050dbd016e02a8073028d01160c187970a06011202ac0031791013eafc83348093080c05e404780060562022c03502562272021c617105a23442bd81dd0c7d00ee93888a311b61fe4450884504361e8c38181b321e2062c8cb93fd066e45a48f180ab0222534c158881b10321fb4464813b0d0a00e601c95be806b49c445187f9043600d4097818a80731ad41ad92711146236c45288e5107e1fcc45087a306020b9cc1595dd06ca56bc32b811100da1664a828811101e1fb44648837027a1a1c15a863521e100ce2f585ed24e2228c46d87f91142226443d961f1b2a1c04b6992cf005604ac05491e316d2195446a886d110622bc3db94a9085e0e7c6d3402f80ce02c2013c7a50c2e20542bd825d0cb5009600180e2804719cc8e640178c2e140ca6e400d800650e2004c0030099001e398872f20a5000e002800305a6000c16c8007014203640058011001a0a248c740078006036400580090022011c907926f0e920b4c01181408007000c01980070bd2039c03e4007800a001c001801707da0094b3993430e921b447f58ffb00221554732839110ce0fc446497470a590096002801707da000c72e4017802200140038003001200941c68017004e0f4c8598289050e463c01783b51a7a027a017c011050e377c045807a804f001400187492ce500960018feb00aa460a003c00305aa001c8c1803b00220014022801b16063972003c00300660fac0768feb0072001474783b51fed000e0058005004a0fb40038fb7000e009400182d5058e004401783f1004d00be0328e62804f05d40148f491e6628247a14007804a000c16a83ed00860b1c008804907e25ccc0138555005e0e4443587ef000e53fc09d81a11d1a044c0de8fbf076a3f74a128fe2804f40747eb8e93202e154c013869680930b540088e631e723d2479980290cae1f041f88f428087009400182d507da0044b9c80330092483c1c48e3700850126019802500060b541f682c700225bac37b814d03aa35f41c44003804a00440018045800a0b5c1c4803307da5d3c80290dd0ac21d242c18d83215a17dc2bf81912f6603ca001c025008a00148b68005008a009405380110036432c162825507da013c1ef83f12e6603d476f88710006076c74a8e911d2639d4430886b035610f44048789000d000eb478175145a009c0d580030fca1f9c3f587ed10da1f3443388dd00ee154c39691750d0e14b43cf80f900c6404429880cf078901160228005004a025c0228f37000a004474880250036))) (q (ReplayFast.packedGroup 6 0x62c9bd80ff025e1f4c01040078002000cc02832b2eba06dc3d886d1000a57d49dd811d02c21c0cbdd889b0aa600240018005005a1c0c2818183008e1e8c8f392b12f76228445188450ff20c449a2818b0c82023409787d4800b001c01280030012000400393bb002a0004002837303da006c014805500a209a401380490002000cbf881b7000e004c8cb800c800b00040018011000e5fc40db800506820b4c16a8013002e00a400080032fe206dc0038013001619ec823401780065bac1c48593002d004600480010006001c9dd8011002b2bb463c87a30029004e0018013066e311a008c0010012000c00880072fe206dc00284c90036112c014801d06e6015402881ed04d206741308027009200640388e911cce0cdc2d18c46803b000400180072fe206dc19583410026002e00180090a06002c56e803b15bd002e00180090a0600e4618899b133200fa003c00100065fc40db821127760014c02809306820b4c16a8253000e002c5768c3d18920d6c0ab81830712000400480030f461ec4bab801f11421f1c06a8c5d0056014c1308dd51d710066001919715bd002e000809304a6001c00d800b0002601416a83410f62448400c401b80121e5c00f401980ba02f200ad227003e00a461e4013800600244da89b7188e0114575400d95be089c618400b83460162000c00d0002004c16b40018026003400880030002001c00d8047001606d4b7481270f1e0cac00e86c3002a006485680c90065006e0068003000204dc18181c68033003400087452dd1004e01b800d801a164c0018013017a016402b92448027074494f804c801b004c7f98013001a3674042400d846e08cc00680230069004e001801900d6004c00cc2370036009c01a800328720064017892900bd00be00d8035000650e400c82371b760014017943d1baa016a017c00328720044020802f03c6012a011c003009a04240e5804301a61f841318aef15d5006e001804d046e006c01186a109820014a1e82cf007a4faa011c003009a006c05e92850062004411b8dbb01420014027832b05b6018475c879300c6019497d802280cb000c026801f02c9018e00181b713ea1d14098927280c308dc05080050081013e00180110082012c0f18e3c8027000c01880128033013c00c40178522005a02fc1e10031017603f801880b7076400c40598372006200ac0150031015e902801880ab434400c4053a30a0062028ce03003101266ec8018807b0a4451c403585720062015d385003100a64558018804f090c00c402181a6035c05a401b80060424035801f0395002e0048617005a001c069800b070e5bd40a1825b10a646f414e400b81a6185c013825704b2175a003c00b006e000c0038029004203ac0db82a302d625d44bb8bd70332302c3d192ef0202029c094812b034e395401a95f68017000c0b58037000e0084bae80710035001e01480210056000410a80eb00920c1c1998007039200f48d492c0800f000400385c12439001e075800b00021e9474086a102025ba40d5800716a90126000821509f603aa01ec90b000100ae0108029005600045c08333065603ac00087a500061a540b5936302020f8c5e28129014e00ce96d98428057000c2e24029804a007600e92be8043000c563401faeae22a40214019803e012400c8341003e0124c028056803f007c0288054803f007c0018009132a264c08c802b0051007e1b38003023206dc00f978f185d00660148019277600ca00cc003004208841bc8018804306dc0108009066e26544c98045023100860108c8900b20144010c0211916014c578402180161ea40918021007a2db2010c1250656061c0108c2280a7061c0298b6d0696308a029c139030e27044df975d190200ae0d087a302020f8c46c80032dd2029c01580cf01a20cacb5f94d9025a0dc2028c05127760122028c05100a5016602b8019192a2e0457d4057a776015600c8033800630ba010c13900b2321200cc02100325fc40194053800630b2019c03319265ba419d8c2c806700cc0248051970200a2024c003184900cebf8801980322ddc08b87990b464fcc45388cd27ca06da00cc01900065e3c6124019803200cc9718adb132a264c611803f866e0112019c0e9021a069409c401986820b8c00c814925c630b200cc00300322b6a016c21b042e011a014c00315b500860018118803704140a28e9e802f011c0048adb002e06da00cc2271841004e0e3935b01021b92008c005002641bc9f5801101b200b2008c2cd01b2001400580110026000c1f483d327d602f41ed83fd0042006474f90191fc640ec818802904560454bad806903f50066009800507d24fac05e802107fa0f6c06c83d3059a002c00880032202006400d83810b9652ac4b583b50f8a165474c81071d19008623e966e803702f41fe800b22020364008800320223c2c8a482d305b204cc7fe40138036068c0dc847d059a158401f821d07b60fc405e84c109920b4c8d181690dde049411885b10186071491e80a50026060200dc00b000a068c01f856124de036402480bd07f60f2c1e68021098e1b44260846b00360b341698871006659cc76f8e931cea3a6446f8e8c804305a404a811b004100ce00181f7003628fa017c23f00a500b600580488003000c0aa805f003e000c0308c51001203c4019802f0896) (q (ReplayFast.packedGroup 1 0x3c014861706ba011c0a8802d0f4605f40bf97f127760b8c0db8161023a073c41485030e06060c44d8a351142228c45a92b10bda1fe435686b10da6) (ReplayFast.packedGroup 0 0x38025000200240018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37178 : (runProg 6 (evenMask 217) (s37178,get4 s37178 0) p37178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h48 h76 h82 h86 h88 h90 h92 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37178 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R (R Z7514 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4532,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1990,Z5265,Z1990,Z1990⟩,⟨(R u102 Z2782 102),(R Z6472 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z190 u100 100),Z3686,(R (R Z7647 u44 44) u92 92),(R Z190 u100 100)⟩,⟨(R Z1075 u81 81),Z4802,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2177,Z5443,Z2177,Z2177⟩,⟨(R Z2987 u26 26),Z6780,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 Z386 104),Z3883,(R Z7835 u44 44),(R u104 Z386 104)⟩,⟨Z1404,(R Z4983 u76 76),Z1404,Z1404⟩,⟨(R u48 Z2361 48),Z5737,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3127 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,Z4212,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5122,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6132,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3528,(R (R (R Z7534 u24 24) u44 44) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z787 79),Z4668,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2087,(R Z5314 u86 86),Z2087,Z2087⟩,⟨(R u127 Z2837 127),Z6556,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3758,(R Z7684 u92 92),(R u65 Z238 65)⟩,⟨Z1168,Z4858,Z1168,Z1168⟩,⟨(R (R Z2214 u44 44) u47 47),Z5492,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u90 Z3007 90),(R (R Z6804 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4005,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1494,(R Z5009 u76 76),Z1494,Z1494⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z5850,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3182,Z6995,Z3182,Z3182⟩⟩,⟨⟨Z671,(R Z4271 u86 86),Z671,Z671⟩,⟨Z1791,Z5165,Z1791,Z1791⟩,⟨(R u36 Z2663 36),(R Z6276 u44 44),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨(R u63 Z3271 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R (R (R Z7557 u24 24) u44 44) u88 88),(R u65 Z70 65)⟩,⟨Z949,(R (R Z4735 u76 76) u86 86),Z949,Z949⟩,⟨Z2130,(R Z5355 u86 86),Z2130,Z2130⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6684 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z282 102),Z3813,(R Z7724 u44 44),(R u102 Z282 102)⟩,⟨Z1273,(R Z4918 u76 76),Z1273,Z1273⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5630,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3050 127),(R Z6827 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4076 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1527 90),(R Z5057 u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2532 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3210,(R (R (R Z7090 u24 24) u44 44) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z708,Z4323,Z708,Z708⟩,⟨Z1886,Z5192,Z1886,Z1886⟩,⟨(R Z2697 u100 100),(R (R (R Z6356 u24 24) u88 88) u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3324,Z7444,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R Z7618 u44 44),(R u65 Z130 65)⟩,⟨(R u82 Z1000 82),Z4773,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2159 u44 44),(R Z5398 u86 86),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2932 49),Z6730,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,(R Z7762 u44 44),(R u79 Z331 79)⟩,⟨Z1350,(R (R Z4941 u76 76) u86 86),Z1350,Z1350⟩,⟨Z2338,Z5692,Z2338,Z2338⟩,⟨(R Z3097 u44 44),Z6859,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4148,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5081 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6032,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3227,Z7135,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z728 15),Z4448,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1955 102),Z5220,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2743 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3397,(R (R Z7497 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R (R Z7519 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z758,Z4544,Z758,Z758⟩,⟨(R u104 Z2004 104),Z5290,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2793 102),(R Z6488 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z194,Z3704,(R (R Z7655 u44 44) u92 92),Z194⟩,⟨Z1096,Z4831,Z1096,Z1096⟩,⟨Z2182,Z5452,Z2182,Z2182⟩,⟨(R Z2991 u26 26),Z6790,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u104 Z397 104),Z3902,Z7840,(R u104 Z397 104)⟩,⟨Z1414,(R Z4989 u76 76),Z1414,Z1414⟩,⟨Z2380,Z5746,Z2380,Z2380⟩,⟨(R u63 Z3140 63),(R (R Z6948 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4236,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5127,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6152 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3258 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,(R (R Z7538 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4688,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2102,(R Z5320 u86 86),Z2102,Z2102⟩,⟨(R u127 Z2847 127),(R Z6584 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z3762,Z7691,Z249⟩,⟨(R Z1179 u88 88),Z4897,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2223,Z5508,Z2223,Z2223⟩,⟨(R u90 Z3011 90),Z6809,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,⟨Z1499,(R Z5034 u76 76),Z1499,Z1499⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z5860,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3189,(R Z7027 u44 44),Z3189,Z3189⟩⟩,⟨⟨Z689,(R Z4287 u86 86),Z689,Z689⟩,⟨(R Z1814 u100 100),Z5172,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2667 36),(R (R Z6294 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨(R u127 Z3291 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R (R Z7561 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z960,(R Z4748 u76 76),Z960,Z960⟩,⟨Z2135,(R Z5362 u86 86),Z2135,Z2135⟩,⟨Z2896,Z6712,Z2896,Z2896⟩⟩,⟨⟨(R u102 Z291 102),Z3823,Z7733,(R u102 Z291 102)⟩,⟨(R u90 Z1320 90),(R Z4924 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5642,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3061 127),(R Z6834 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z503,(R Z4100 u76 76),Z503,Z503⟩,⟨(R u90 Z1533 90),Z5062,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5986,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3214,(R (R Z7094 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z713,Z4344,Z713,Z713⟩,⟨(R u102 Z1899 102),(R Z5197 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2701 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3328,Z7476,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3639,(R Z7624 u44 44),(R u36 Z148 36)⟩,⟨Z1023,Z4783,Z1023,Z1023⟩,⟨Z2165,(R Z5405 u86 86),Z2165,Z2165⟩,⟨(R u113 Z2947 113),Z6738,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,Z7767,(R u79 Z341 79)⟩,⟨Z1366,(R (R Z4949 u76 76) u86 86),Z1366,Z1366⟩,⟨Z2343,Z5706,Z2343,Z2343⟩,⟨Z3108,Z6870,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),Z4164,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1618,(R Z5086 u86 86),Z1618,Z1618⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6052,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3233 63),(R Z7158 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4468,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5240,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2753,(R Z6404 u92 92),Z2753,Z2753⟩,⟨Z3415,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7523 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4628,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2029,Z5297,Z2029,Z2029⟩,⟨(R u63 Z2808 63),Z6520,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R Z7665 u92 92),(R u1 Z206 1)⟩,⟨Z1129,Z4846,Z1129,Z1129⟩,⟨Z2186,Z5461,Z2186,Z2186⟩,⟨Z2997,(R (R Z6795 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z414 1),Z3980,(R Z7845 u44 44),(R u1 Z414 1)⟩,⟨Z1470,(R Z4997 u76 76),Z1470,Z1470⟩,⟨(R u102 Z2391 102),Z5820,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3154 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4252,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),Z5136,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2645,Z6168,Z2645,Z2645⟩,⟨(R u127 Z3263 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,(R (R Z7543 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z4704,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2108,(R Z5340 u86 86),Z2108,Z2108⟩,⟨Z2855,(R Z6612 u44 44),Z2855,Z2855⟩⟩,⟨⟨Z264,Z3767,Z7695,Z264⟩,⟨Z1248,(R Z4906 u76 76),Z1248,Z1248⟩,⟨Z2235,Z5596,Z2235,Z2235⟩,⟨(R u63 Z3023 63),Z6815,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z472,Z4048,Z472,Z472⟩,⟨Z1504,(R Z5040 u76 76),Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R Z5934 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3197,Z7078,Z3197,Z3197⟩⟩,⟨⟨Z694,(R Z4301 u86 86),Z694,Z694⟩,⟨(R u36 Z1822 36),Z5177,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2682,Z6326,Z2682,Z2682⟩,⟨(R u127 Z3297 127),Z7413,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R (R Z7565 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z967 u81 81),(R Z4752 u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2143,(R Z5368 u86 86),Z2143,Z2143⟩,⟨(R Z2907 u88 88),(R (R Z6717 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3831,Z7740,(R u15 Z305 15)⟩,⟨(R u90 Z1324 90),(R Z4930 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2312,Z5652,Z2312,Z2312⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4116 u76 76),Z512,Z512⟩,⟨Z1542,Z5070,Z1542,Z1542⟩,⟨(R u49 Z2544 49),Z6000,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3218,Z7119,Z3218,Z3218⟩⟩,⟨⟨Z718,Z4359,Z718,Z718⟩,⟨(R u102 Z1906 102),(R Z5203 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2717 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3359,Z7487,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3656,(R Z7634 u92 92),(R u36 Z159 36)⟩,⟨Z1046,(R Z4788 u86 86),Z1046,Z1046⟩,⟨Z2169,(R Z5410 u86 86),Z2169,Z2169⟩,⟨(R u113 Z2956 113),Z6746,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z3873,(R Z7787 u44 44),Z353⟩,⟨(R Z1390 u92 92),(R Z4954 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2348,Z5727,Z2348,Z2348⟩,⟨Z3118,(R Z6875 u44 44),Z3118,Z3118⟩⟩,⟨⟨Z568,Z4184,Z568,Z568⟩,⟨(R Z1631 u24 24),Z5094,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z6068,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3241 63),(R Z7166 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4492,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5247,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2768,(R Z6432 u44 44),Z2768,Z2768⟩,⟨Z3432,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R (R Z7528 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),Z4648,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5306,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z2821 63),Z6540,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R Z7679 u44 44) u92 92),(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),Z4853,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2203,Z5486,Z2203,Z2203⟩,⟨Z3003,(R (R Z6800 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z437 65),(R Z3988 u86 86),Z7850,(R u65 Z437 65)⟩,⟨Z1481,(R Z5004 u76 76),Z1481,Z1481⟩,⟨(R Z2397 u112 112),Z5837,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3165 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4261 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1770 36),Z5143,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2658,Z6256,Z2658,Z2658⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7398 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R (R Z7553 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z937,Z4731,Z937,Z937⟩,⟨Z2115,(R Z5349 u86 86),Z2115,Z2115⟩,⟨(R Z2880 u40 40),Z6668,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3774,Z7708,(R Z272 u38 38)⟩,⟨(R u90 Z1264 90),(R Z4913 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2240,Z5603,Z2240,Z2240⟩,⟨(R u63 Z3036 63),(R Z6820 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4059 u76 76) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1514,(R Z5050 u76 76),Z1514,Z1514⟩,⟨(R u113 Z2527 113),Z5970,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3201,(R (R Z7085 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z702,(R Z4308 u86 86),Z702,Z702⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5185,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2691,Z6338,Z2691,Z2691⟩,⟨Z3318,(R Z7426 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R Z7576 u92 92),(R u65 Z126 65)⟩,⟨Z979,Z4765,Z979,Z979⟩,⟨Z2153,(R Z5390 u86 86),Z2153,Z2153⟩,⟨(R u49 Z2926 49),Z6722,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3845,Z7757,(R u15 Z317 15)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z4936 u76 76),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2318 u47 47),Z5661,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3092 u44 44),Z6847,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4128 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5075 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2567 u18 18),Z6022,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3222,Z7124,Z3222,Z3222⟩⟩,⟨⟨Z722,Z4424,Z722,Z722⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5211,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2732 113),(R (R (R Z6384 u24 24) u44 44) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3378,(R (R Z7492 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z173,Z3668,(R Z7642 u92 92),Z173⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4796 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2173,(R Z5417 u86 86),Z2173,Z2173⟩,⟨Z2966,Z6773,Z2966,Z2966⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3879,Z7793,(R (R Z377 u24 24) u40 40)⟩,⟨Z1400,(R Z4964 u76 76),Z1400,Z1400⟩,⟨Z2354,Z5732,Z2354,Z2354⟩,⟨(R Z3122 u92 92),Z6882,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4192 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5101,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2608 49),Z6110,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3250 127),Z7297,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4512,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1970 102),Z5256,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2777 u38 38),(R Z6452 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3452,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R (R Z7516 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4533,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5266,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u102 Z2787 102),(R (R Z6474 u44 44) u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3697,(R Z7648 u92 92),(R (R Z191 u76 76) u100 100)⟩,⟨Z1084,Z4806,Z1084,Z1084⟩,⟨Z2178,Z5447,Z2178,Z2178⟩,⟨(R Z2988 u26 26),Z6783,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z390,Z3885,(R Z7836 u44 44),Z390⟩,⟨Z1411,(R Z4984 u76 76),Z1411,Z1411⟩,⟨(R u48 Z2364 48),Z5740,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3128 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4224,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5124,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6136,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3255 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z7535 u24 24) u88 88),Z35⟩,⟨(R u79 Z792 79),Z4672,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2089,(R Z5315 u86 86),Z2089,Z2089⟩,⟨(R u127 Z2840 127),Z6564,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R Z7685 u92 92),(R u65 Z239 65)⟩,⟨Z1171,Z4886,Z1171,Z1171⟩,⟨Z2217,Z5493,Z2217,Z2217⟩,⟨Z3008,(R (R Z6805 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z450 65),Z4007,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1495,(R Z5010 u76 76),Z1495,Z1495⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z5851,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3183,Z6998,Z3183,Z3183⟩⟩,⟨⟨Z676,(R Z4272 u86 86),Z676,Z676⟩,⟨Z1809,Z5167,Z1809,Z1809⟩,⟨(R u36 Z2664 36),Z6280,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7403 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3585,(R (R (R Z7558 u24 24) u44 44) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z950,(R Z4738 u76 76),Z950,Z950⟩,⟨Z2131,(R Z5356 u86 86),Z2131,Z2131⟩,⟨Z2886,(R Z6688 u44 44),Z2886,Z2886⟩⟩,⟨⟨Z284,Z3814,Z7727,Z284⟩,⟨Z1280,(R Z4919 u76 76),Z1280,Z1280⟩,⟨(R (R Z2291 u76 76) u112 112),Z5635,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u127 Z3051 127),Z6829,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z492,(R Z4080 u76 76),Z492,Z492⟩,⟨Z1529,Z5058,Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z5980,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3211,(R (R Z7091 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z709,Z4324,Z709,Z709⟩,⟨(R Z1892 u38 38),(R Z5193 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2698 u100 100),(R (R Z6358 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3325,Z7450,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z7619,Z139⟩,⟨Z1006,Z4777,Z1006,Z1006⟩,⟨(R Z2162 u44 44),(R Z5400 u86 86),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2940 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3858,Z7764,(R u79 Z334 79)⟩,⟨Z1356,(R (R Z4944 u76 76) u86 86),Z1356,Z1356⟩,⟨Z2339,Z5699,Z2339,Z2339⟩,⟨Z3099,Z6861,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),Z4160,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5082 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z6040,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3228,Z7139,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1956 102),Z5221,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3399,(R (R Z7498 u24 24) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R Z7520 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4548,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2006 104),Z5291,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u102 Z2796 102),(R Z6492 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3706,(R Z7656 u92 92),(R u1 Z195 1)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4836,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2183,Z5453,Z2183,Z2183⟩,⟨Z2992,Z6791,Z2992,Z2992⟩⟩,⟨⟨(R Z400 u88 88),Z3922,Z7841,(R Z400 u88 88)⟩,⟨(R Z1416 u26 26),(R Z4990 u76 76),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2381,Z5750,Z2381,Z2381⟩,⟨(R u127 Z3151 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4241,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5130,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6153,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7315 u24 24) u44 44) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R (R Z7540 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,(R Z5324 u86 86),Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6588,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z258,Z3763,(R Z7692 u44 44),Z258⟩,⟨(R Z1180 u88 88),Z4902,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2224,Z5587,Z2224,Z2224⟩,⟨Z3012,Z6812,Z3012,Z3012⟩⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,⟨Z1500,(R Z5035 u76 76),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z5867,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3194,(R (R Z7054 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z690,(R Z4288 u86 86),Z690,Z690⟩,⟨(R Z1815 u100 100),Z5173,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,(R Z6302 u92 92),Z2669,Z2669⟩,⟨(R u127 Z3292 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,(R (R Z7562 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z964 u81 81),(R Z4749 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2136,(R Z5365 u86 86),Z2136,Z2136⟩,⟨(R u104 Z2897 104),Z6713,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3826,Z7735,(R Z294 u86 86)⟩,⟨(R u90 Z1321 90),(R Z4925 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2295,Z5646,Z2295,Z2295⟩,⟨(R u127 Z3062 127),Z6835,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4104 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1536,Z5065,Z1536,Z1536⟩,⟨Z2541,Z5988,Z2541,Z2541⟩,⟨Z3215,Z7103,Z3215,Z3215⟩⟩,⟨⟨Z714,Z4348,Z714,Z714⟩,⟨(R u102 Z1900 102),(R Z5200 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2706 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3351,(R Z7479 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3641,Z7627,(R u36 Z150 36)⟩,⟨Z1025,(R Z4784 u86 86),Z1025,Z1025⟩,⟨Z2166,(R Z5406 u86 86),Z2166,Z2166⟩,⟨(R u113 Z2952 113),Z6742,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,Z7768,(R u79 Z343 79)⟩,⟨Z1382,(R (R Z4950 u76 76) u86 86),Z1382,Z1382⟩,⟨Z2344,Z5707,Z2344,Z2344⟩,⟨Z3109,Z6872,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1627 u24 24),(R Z5087 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6056 u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3234 63),Z7159,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4472,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5244,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2755,Z6408,Z2755,Z2755⟩,⟨Z3417,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z7525 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4632,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5300,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2811 63),Z6528,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3718,(R Z7666 u92 92),(R u1 Z213 1)⟩,⟨Z1141,Z4848,Z1141,Z1141⟩,⟨Z2187,Z5462,Z2187,Z2187⟩,⟨(R u90 Z2998 90),(R (R Z6796 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z415 1),Z3984,(R Z7846 u44 44),(R u1 Z415 1)⟩,⟨Z1471,(R Z4999 u76 76),Z1471,Z1471⟩,⟨(R u102 Z2392 102),Z5831,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3162 127),(R (R (R Z6954 u24 24) u44 44) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4253 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1756 102),Z5137,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2647,(R (R Z6238 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3264,(R (R Z7319 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R (R Z7544 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z917,Z4708,Z917,Z917⟩,⟨Z2110,(R Z5341 u86 86),Z2110,Z2110⟩,⟨Z2859,Z6616,Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),Z3769,Z7696,(R Z269 u38 38)⟩,⟨(R Z1259 u26 26),(R Z4908 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2236,Z5597,Z2236,Z2236⟩,⟨(R u63 Z3024 63),Z6816,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z474,(R Z4052 u76 76),Z474,Z474⟩,⟨Z1508,(R Z5041 u76 76),Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z5956,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3198,(R (R Z7082 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z695,(R Z4304 u86 86),Z695,Z695⟩,⟨(R u36 Z1828 36),Z5178,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2684,Z6328,Z2684,Z2684⟩,⟨(R u127 Z3299 127),Z7414,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R (R Z7566 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R Z969 u81 81),Z4757,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2144,(R Z5370 u86 86),Z2144,Z2144⟩,⟨Z2912,Z6718,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z3832,Z7744,(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z4932 u76 76),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2313,Z5655,Z2313,Z2313⟩,⟨Z3075,Z6842,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z513 15),(R Z4119 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1545 90),Z5071,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2546 49),Z6008,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3219,Z7120,Z3219,Z3219⟩⟩,⟨⟨Z719,Z4360,Z719,Z719⟩,⟨(R u102 Z1907 102),(R Z5205 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2719 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3372,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3661,(R (R Z7638 u44 44) u92 92),(R u36 Z160 36)⟩,⟨Z1048,(R Z4792 u86 86),Z1048,Z1048⟩,⟨Z2170,(R Z5411 u86 86),Z2170,Z2170⟩,⟨(R u113 Z2958 113),Z6764,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,Z3874,(R Z7788 u44 44),Z354⟩,⟨(R Z1392 u92 92),(R Z4955 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2349 48),Z5729,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3119 u92 92),(R Z6876 u44 44),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z577,Z4188,Z577,Z577⟩,⟨(R (R Z1653 u88 88) u92 92),Z5095,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2597 49),(R Z6084 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7168,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4496,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5250,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2771,Z6436,Z2771,Z2771⟩,⟨Z3434,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R (R Z7529 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4652,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5310,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u63 Z2824 63),Z6548,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R (R Z7680 u44 44) u92 92),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),Z4854,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2204,Z5487,Z2204,Z2204⟩,⟨(R u90 Z3004 90),(R (R (R Z6801 u24 24) u44 44) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z441 65),Z3992,Z7852,(R u65 Z441 65)⟩,⟨Z1482,(R Z5005 u76 76),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5844,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4263 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1771 36),Z5145,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2659 36),Z6260,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨(R u63 Z3268 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3561,(R (R Z7554 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z940,Z4732,Z940,Z940⟩,⟨Z2119,(R Z5350 u86 86),Z2119,Z2119⟩,⟨(R (R Z2882 u24 24) u40 40),Z6672,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u38 38),Z3778,Z7719,(R Z273 u38 38)⟩,⟨(R u90 Z1265 90),(R Z4914 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,Z5605,Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R (R Z6824 u44 44) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4060 u76 76) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1515,(R Z5054 u76 76),Z1515,Z1515⟩,⟨(R u113 Z2528 113),Z5972,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3203,(R (R Z7086 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z703,(R Z4312 u86 86),Z703,Z703⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5186,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R Z2694 u100 100),Z6348,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3320,(R Z7430 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7594,(R u65 Z127 65)⟩,⟨Z980,Z4767,Z980,Z980⟩,⟨Z2154,(R Z5395 u86 86),Z2154,Z2154⟩,⟨(R u49 Z2927 49),Z6727,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3847,(R Z7759 u44 44),(R u15 Z318 15)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z4937 u76 76) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R Z2319 u47 47),Z5662,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3094 u44 44),(R Z6851 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4132,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5076 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z6024,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3224,Z7131,Z3224,Z3224⟩⟩,⟨⟨Z723,Z4428,Z723,Z723⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5214,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2733 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3380,(R (R Z7493 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z179,Z3680,(R Z7643 u92 92),Z179⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4797 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2174,Z5432,Z2174,Z2174⟩,⟨Z2977,(R Z6774 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,Z7795,(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,(R Z4965 u76 76),Z1401,Z1401⟩,⟨Z2355,Z5733,Z2355,Z2355⟩,⟨(R Z3123 u92 92),Z6883,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z589 u44 44),Z4196,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1659,Z5115,Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3251 127),Z7298,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4524,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1975 102),Z5257,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2778 u38 38),(R Z6456 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3455,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R (R Z7517 u24 24) u44 44) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),Z4535,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5267,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2790,(R (R Z6476 u44 44) u92 92),Z2790,Z2790⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3701,(R Z7649 u92 92),(R (R Z192 u76 76) u100 100)⟩,⟨Z1085,Z4810,Z1085,Z1085⟩,⟨Z2179,Z5449,Z2179,Z2179⟩,⟨(R Z2989 u26 26),Z6784,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u104 Z392 104),Z3886,Z7838,(R u104 Z392 104)⟩,⟨Z1412,(R Z4986 u76 76),Z1412,Z1412⟩,⟨Z2367,Z5741,Z2367,Z2367⟩,⟨(R u63 Z3136 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4228,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5125,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6140,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3256 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3534,(R (R Z7536 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4676,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2095,(R Z5316 u86 86),Z2095,Z2095⟩,⟨(R u127 Z2841 127),Z6568,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z3760,(R Z7687 u92 92),Z244⟩,⟨(R Z1176 u88 88),Z4888,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2218,Z5506,Z2218,Z2218⟩,⟨(R u90 Z3009 90),(R Z6806 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4008,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1496,(R Z5011 u76 76),Z1496,Z1496⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z5852,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3186,Z7005,Z3186,Z3186⟩⟩,⟨⟨Z677,(R Z4284 u86 86),Z677,Z677⟩,⟨(R Z1812 u100 100),Z5169,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2665,Z6288,Z2665,Z2665⟩,⟨(R u63 Z3273 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R (R Z7559 u24 24) u44 44) u88 88),Z88⟩,⟨Z951,(R Z4740 u76 76),Z951,Z951⟩,⟨Z2133,(R Z5360 u86 86),Z2133,Z2133⟩,⟨(R u104 Z2888 104),Z6696,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u102 Z286 102),Z3816,Z7730,(R u102 Z286 102)⟩,⟨(R Z1287 u81 81),(R Z4920 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5636,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3056 127),Z6830,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4092 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1530,Z5060,Z1530,Z1530⟩,⟨(R u113 Z2535 113),(R Z5982 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3212,(R (R Z7092 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z710,Z4328,Z710,Z710⟩,⟨(R Z1894 u38 38),(R Z5195 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2699 u100 100),(R (R Z6360 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3326,Z7458,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3635,Z7620,Z141⟩,⟨(R u82 Z1012 82),Z4781,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2163,(R Z5401 u86 86),Z2163,Z2163⟩,⟨(R u113 Z2943 113),(R Z6736 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,Z7765,(R u79 Z335 79)⟩,⟨Z1357,(R (R Z4945 u76 76) u86 86),Z1357,Z1357⟩,⟨Z2340,Z5701,Z2340,Z2340⟩,⟨Z3100,Z6862,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z551 79),Z4161,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5083 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6046 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3229,Z7141,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),Z4460,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1957 102),Z5236,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2745 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3412,(R (R Z7499 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R (R Z7521 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4552,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2009 104),Z5295,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2801 u86 86),Z6496,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R Z7657 u92 92),(R u1 Z200 1)⟩,⟨(R Z1100 u24 24),Z4837,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2184,Z5456,Z2184,Z2184⟩,⟨Z2994,(R (R Z6793 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z406,Z3930,(R Z7843 u44 44),Z406⟩,⟨Z1447,(R Z4991 u76 76),Z1447,Z1447⟩,⟨(R u102 Z2382 102),Z5751,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3152 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4243,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,Z5131,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3260 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R (R (R Z7541 u24 24) u44 44) u88 88),(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z904 82) 90),Z4700,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2105,(R Z5325 u86 86),Z2105,Z2105⟩,⟨(R u127 Z2850 127),Z6596,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z259,Z3764,Z7693,Z259⟩,⟨Z1181,(R Z4904 u76 76),Z1181,Z1181⟩,⟨Z2229,Z5593,Z2229,Z2229⟩,⟨Z3018,(R Z6813 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,⟨Z1502,(R Z5037 u76 76),Z1502,Z1502⟩,⟨(R u49 Z2511 49),Z5868,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3195,(R (R Z7068 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z691,(R Z4292 u86 86),Z691,Z691⟩,⟨Z1817,Z5175,Z1817,Z1817⟩,⟨Z2678,Z6306,Z2678,Z2678⟩,⟨(R u127 Z3294 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R (R Z7563 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R Z965 u81 81),(R Z4750 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2141,(R Z5366 u86 86),Z2141,Z2141⟩,⟨(R u104 Z2899 104),Z6715,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z300,Z3829,(R Z7736 u44 44),Z300⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4926 u76 76),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2300,Z5650,Z2300,Z2300⟩,⟨(R u127 Z3063 127),Z6836,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4111 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1538 90),Z5066,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2542 49),Z5992,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3216,(R (R Z7113 u44 44) u92 92),Z3216,Z3216⟩⟩,⟨⟨Z715,Z4352,Z715,Z715⟩,⟨(R u102 Z1901 102),(R Z5201 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2707 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3352,(R Z7480 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z152,Z3642,Z7630,Z152⟩,⟨Z1026,(R Z4786 u86 86),Z1026,Z1026⟩,⟨Z2167,(R Z5407 u86 86),Z2167,Z2167⟩,⟨(R u113 Z2953 113),Z6744,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,Z7772,(R u79 Z344 79)⟩,⟨(R Z1388 u92 92),(R (R Z4951 u76 76) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2345,Z5725,Z2345,Z2345⟩,⟨Z3111,Z6873,Z3111,Z3111⟩⟩,⟨⟨(R Z562 u76 76),Z4172,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,Z5090,Z1629,Z1629⟩,⟨Z2594,Z6060,Z2594,Z2594⟩,⟨(R u63 Z3237 63),(R Z7163 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4484,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5245,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2764,Z6412,Z2764,Z2764⟩,⟨Z3418,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R (R (R Z7526 u24 24) u44 44) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z4640,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5304,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2814 63),Z6532,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R Z7676 u92 92),(R u65 Z221 65)⟩,⟨Z1145,Z4851,Z1145,Z1145⟩,⟨Z2188,Z5463,Z2188,Z2188⟩,⟨(R u90 Z3001 90),(R (R Z6797 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3985 u86 86),(R Z7847 u44 44),(R u1 Z426 1)⟩,⟨Z1478,(R Z5000 u76 76),Z1478,Z1478⟩,⟨Z2393,Z5835,Z2393,Z2393⟩,⟨(R u127 Z3163 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4255 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u100 100),Z5140,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2653 36),Z6244,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨(R u63 Z3265 63),(R (R Z7338 u44 44) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3557,(R (R Z7545 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z922,Z4724,Z922,Z922⟩,⟨Z2112,(R Z5345 u86 86),Z2112,Z2112⟩,⟨Z2860,(R Z6656 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R Z270 u38 38),Z3771,Z7701,(R Z270 u38 38)⟩,⟨(R Z1260 u26 26),(R Z4909 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2237,Z5600,Z2237,Z2237⟩,⟨(R u63 Z3025 63),(R Z6818 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4056 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1509,(R Z5046 u76 76),Z1509,Z1509⟩,⟨(R u113 Z2525 113),Z5960,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3199,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z696,(R Z4305 u86 86),Z696,Z696⟩,⟨(R u36 Z1834 36),Z5182,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2686,(R Z6332 u44 44),Z2686,Z2686⟩,⟨(R Z3316 u112 112),Z7420,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R Z7568 u92 92),(R u65 Z117 65)⟩,⟨Z970,Z4761,Z970,Z970⟩,⟨Z2145,(R Z5371 u86 86),Z2145,Z2145⟩,⟨(R u49 Z2920 49),Z6720,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3842,(R Z7754 u44 44),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z4934 u76 76),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2314,Z5656,Z2314,Z2314⟩,⟨Z3084,(R Z6843 u44 44),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z517 15),(R Z4120 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1550 u86 86),Z5072,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2547 49),(R Z6012 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3220,Z7122,Z3220,Z3220⟩⟩,⟨⟨Z720,Z4364,Z720,Z720⟩,⟨Z1911,(R Z5206 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2727 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3375,(R (R Z7490 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3665,(R Z7639 u92 92),(R u36 Z161 36)⟩,⟨Z1063,(R Z4793 u86 86),Z1063,Z1063⟩,⟨Z2171,(R Z5415 u86 86),Z2171,Z2171⟩,⟨Z2961,(R (R Z6765 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z375 u40 40),Z3875,(R Z7789 u44 44),(R Z375 u40 40)⟩,⟨Z1393,(R Z4959 u76 76),Z1393,Z1393⟩,⟨(R u48 Z2351 48),Z5730,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3120 u92 92),(R Z6877 u44 44),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z579,(R Z4189 u86 86),Z579,Z579⟩,⟨(R (R Z1654 u88 88) u92 92),Z5099,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2598 49),Z6092,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3248 127),Z7169,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4504,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1968 102),Z5251,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2774 u38 38),Z6444,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3437,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,(R (R Z7530 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4656,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2083,Z5311,Z2083,Z2083⟩,⟨(R u63 Z2826 63),(R Z6552 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R Z7682 u92 92),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),Z4856,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5488,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3005,(R (R Z6802 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),Z4000,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R Z5006 u76 76),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5845,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R Z6987 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),(R Z4264 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1772 36),Z5146,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2660,Z6264,Z2660,Z2660⟩,⟨(R u63 Z3269 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R Z7555 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z941,(R Z4733 u76 76),Z941,Z941⟩,⟨Z2121,(R Z5351 u86 86),Z2121,Z2121⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6676 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3794,Z7720,Z275⟩,⟨(R u90 Z1267 90),(R Z4915 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2271,Z5606,Z2271,Z2271⟩,⟨(R u127 Z3045 127),(R Z6825 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4064 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1516,(R Z5055 u76 76),Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R (R Z5973 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3208,(R (R Z7087 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z704,Z4320,Z704,Z704⟩,⟨Z1871,Z5190,Z1871,Z1871⟩,⟨Z2695,(R (R Z6350 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3321,(R Z7431 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z7601,(R u65 Z128 65)⟩,⟨Z990,(R Z4768 u86 86),Z990,Z990⟩,⟨Z2155,(R Z5396 u86 86),Z2155,Z2155⟩,⟨(R u49 Z2929 49),Z6728,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,(R Z7760 u44 44),(R u15 Z320 15)⟩,⟨Z1341,(R (R Z4939 u76 76) u86 86),Z1341,Z1341⟩,⟨Z2327,Z5688,Z2327,Z2327⟩,⟨(R Z3095 u44 44),Z6852,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),Z4140,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5077 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6026,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3225,(R Z7132 u44 44),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z726 15),Z4440,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5215,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2738 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3392,(R (R Z7495 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3683,(R Z7644 u92 92),(R Z188 u76 76)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4798 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2175,Z5436,Z2175,Z2175⟩,⟨Z2979,Z6775,Z2979,Z2979⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3881,Z7812,(R (R Z379 u24 24) u40 40)⟩,⟨Z1402,(R Z4979 u76 76),Z1402,Z1402⟩,⟨Z2358,Z5735,Z2358,Z2358⟩,⟨Z3124,(R (R Z6887 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),Z4204,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5116,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3252 127),Z7304,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4525,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,Z5260,Z1977,Z1977⟩,⟨(R Z2779 u38 38),(R Z6460 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3456,(R (R Z7512 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R (R Z7518 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4536,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5289,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u102 Z2791 102),(R Z6486 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3703,(R Z7650 u92 92),(R (R Z193 u76 76) u100 100)⟩,⟨Z1086,Z4827,Z1086,Z1086⟩,⟨Z2180,Z5451,Z2180,Z2180⟩,⟨(R Z2990 u26 26),Z6787,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u104 Z394 104),(R Z3898 u76 76),Z7839,(R u104 Z394 104)⟩,⟨Z1413,(R Z4988 u76 76),Z1413,Z1413⟩,⟨(R u102 Z2379 102),Z5744,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3138 63),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4232,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5126,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6148,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3257 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R (R Z7537 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2096,(R Z5319 u86 86),Z2096,Z2096⟩,⟨(R u127 Z2846 127),Z6580,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3761,Z7688,Z247⟩,⟨(R Z1177 u88 88),Z4895,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2219,Z5507,Z2219,Z2219⟩,⟨(R u90 Z3010 90),Z6808,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,⟨Z1497,(R Z5029 u76 76),Z1497,Z1497⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z5856,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3188,Z7006,Z3188,Z3188⟩⟩,⟨⟨Z688,(R Z4285 u86 86),Z688,Z688⟩,⟨(R Z1813 u100 100),Z5171,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2666 36),Z6292,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7406 u24 24) u44 44) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R (R Z7560 u24 24) u44 44) u88 88),(R u1 Z89 1)⟩,⟨Z952,(R Z4744 u76 76),Z952,Z952⟩,⟨Z2134,(R Z5361 u86 86),Z2134,Z2134⟩,⟨(R u104 Z2891 104),Z6700,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3817,Z7731,(R u102 Z288 102)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z4921 u76 76) u86 86),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z5637,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3057 127),Z6833,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4096 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1532 90),Z5061,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2537 113),(R Z5984 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3213,(R (R Z7093 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z711,Z4340,Z711,Z711⟩,⟨(R Z1896 u38 38),(R Z5196 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,(R (R Z6361 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3327,Z7459,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z147,Z3637,(R Z7623 u44 44),Z147⟩,⟨(R (R Z1021 u88 88) u92 92),Z4782,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2164,(R Z5402 u86 86),Z2164,Z2164⟩,⟨(R u113 Z2946 113),Z6737,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,Z7766,(R u79 Z340 79)⟩,⟨Z1364,(R (R Z4946 u76 76) u86 86),Z1364,Z1364⟩,⟨Z2342,Z5705,Z2342,Z2342⟩,⟨Z3105,(R Z6869 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z555 79),Z4163,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R Z5085 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3232 63),Z7148,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4464,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1960 102),Z5239,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2750,(R (R Z6400 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3413,(R (R Z7500 u24 24) u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R (R Z7522 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4624,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2010 104),Z5296,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2806,Z6500,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3710,(R Z7658 u92 92),(R u1 Z201 1)⟩,⟨(R Z1101 u18 18),Z4838,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2185,Z5457,Z2185,Z2185⟩,⟨(R u90 Z2995 90),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3976 u76 76),(R Z7844 u44 44),(R u1 Z411 1)⟩,⟨Z1452,(R Z4995 u76 76),Z1452,Z1452⟩,⟨(R u102 Z2383 102),Z5752,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3153 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4244,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1726 36),Z5135,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2636 113),Z6164,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3261 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,(R (R Z7542 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u90 (R u82 Z905 82) 90),Z4701,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2107,(R Z5326 u86 86),Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,Z3765,Z7694,Z261⟩,⟨Z1235,(R (R Z4905 u76 76) u86 86),Z1235,Z1235⟩,⟨Z2230,Z5595,Z2230,Z2230⟩,⟨(R u63 Z3019 63),Z6814,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z470,Z4044,Z470,Z470⟩,⟨Z1503,(R Z5039 u76 76),Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z5872,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3196,Z7071,Z3196,Z3196⟩⟩,⟨⟨Z693,(R Z4296 u86 86),Z693,Z693⟩,⟨(R u36 Z1821 36),Z5176,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2680,Z6312,Z2680,Z2680⟩,⟨(R u127 Z3295 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R (R Z7564 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z966 u81 81),Z4751,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2142,(R Z5367 u86 86),Z2142,Z2142⟩,⟨(R u104 Z2902 104),Z6716,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3830,Z7737,(R u15 Z302 15)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z4929 u76 76),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2304,Z5651,Z2304,Z2304⟩,⟨Z3068,Z6837,Z3068,Z3068⟩⟩,⟨⟨(R Z507 u76 76),(R Z4112 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1539 90),Z5068,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2543 49),Z5996,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3217,(R Z7114 u92 92),Z3217,Z3217⟩⟩,⟨⟨Z716,Z4357,Z716,Z716⟩,⟨(R u102 Z1905 102),(R Z5202 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2712 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3355,Z7486,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z158,Z3654,(R Z7633 u92 92),Z158⟩,⟨Z1038,(R Z4787 u86 86),Z1038,Z1038⟩,⟨Z2168,(R Z5409 u86 86),Z2168,Z2168⟩,⟨(R u113 Z2955 113),Z6745,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z7783,(R u79 Z346 79)⟩,⟨(R Z1389 u92 92),(R Z4953 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2347,Z5726,Z2347,Z2347⟩,⟨Z3114,(R Z6874 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z567,Z4180,Z567,Z567⟩,⟨(R Z1630 u24 24),Z5091,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),Z6064,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3238 63),(R Z7165 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4488,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5246,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2766,Z6416,Z2766,Z2766⟩,⟨Z3420,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R (R Z7527 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4644,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 Z2066 104),Z5305,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2815 63),Z6536,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3724,(R (R Z7678 u44 44) u92 92),(R u65 Z225 65)⟩,⟨Z1148,Z4852,Z1148,Z1148⟩,⟨Z2189,Z5481,Z2189,Z2189⟩,⟨Z3002,(R (R Z6798 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),(R Z3987 u86 86),(R Z7848 u44 44),(R u65 Z434 65)⟩,⟨Z1480,(R Z5001 u76 76),Z1480,Z1480⟩,⟨(R u102 Z2394 102),Z5836,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3164 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4256 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z5141,Z1765,Z1765⟩,⟨(R u36 Z2655 36),(R Z6248 u92 92),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨(R u63 Z3266 63),(R Z7389 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R (R (R Z7552 u24 24) u44 44) u88 88),(R u65 Z65 65)⟩,⟨Z934,Z4728,Z934,Z934⟩,⟨Z2113,(R Z5346 u86 86),Z2113,Z2113⟩,⟨Z2870,Z6660,Z2870,Z2870⟩⟩,⟨⟨(R Z271 u38 38),Z3773,Z7702,(R Z271 u38 38)⟩,⟨(R u90 Z1262 90),(R Z4910 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2238,Z5601,Z2238,Z2238⟩,⟨(R u63 Z3031 63),(R Z6819 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z481,(R (R Z4057 u76 76) u86 86),Z481,Z481⟩,⟨Z1510,(R Z5049 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z5968,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3200,(R (R Z7084 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z697,(R Z4307 u86 86),Z697,Z697⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5184,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨Z2688,Z6336,Z2688,Z2688⟩,⟨Z3317,(R Z7424 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R Z7574 u92 92),(R u65 Z118 65)⟩,⟨Z978,Z4763,Z978,Z978⟩,⟨Z2146,(R Z5372 u86 86),Z2146,Z2146⟩,⟨(R u49 Z2921 49),Z6721,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3843,Z7755,(R u15 Z314 15)⟩,⟨(R u90 Z1333 90),(R Z4935 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2316 u47 47),Z5660,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3086,Z6844,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),Z4124,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5073 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6016,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3221,(R Z7123 u44 44),Z3221,Z3221⟩⟩,⟨⟨Z721,Z4368,Z721,Z721⟩,⟨Z1923,(R Z5207 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R (R (R Z6382 u24 24) u44 44) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3376,(R (R Z7491 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z162,Z3666,(R Z7641 u92 92),Z162⟩,⟨Z1064,(R Z4794 u86 86),Z1064,Z1064⟩,⟨Z2172,(R Z5416 u86 86),Z2172,Z2172⟩,⟨Z2965,Z6769,Z2965,Z2965⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3878,Z7792,(R (R Z376 u24 24) u40 40)⟩,⟨Z1399,(R Z4963 u76 76),Z1399,Z1399⟩,⟨(R u48 Z2352 48),Z5731,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3121 u92 92),Z6880,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4191 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1656 u88 88),Z5100,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2606 49),Z6100,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3249 127),Z7171,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4508,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1969 102),Z5255,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2776 u38 38),Z6448,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3451,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3527,(R (R Z7533 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4664,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2084,Z5312,Z2084,Z2084⟩,⟨(R u127 Z2834 127),Z6553,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R Z7683 u92 92),(R u65 Z237 65)⟩,⟨Z1167,Z4857,Z1167,Z1167⟩,⟨(R (R Z2212 u44 44) u47 47),Z5491,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u90 Z3006 90),(R (R Z6803 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4004,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R Z5007 u76 76),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5846,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,Z6992,Z3177,Z3177⟩⟩,⟨⟨Z669,(R Z4268 u86 86),Z669,Z669⟩,⟨Z1785,Z5147,Z1785,Z1785⟩,⟨(R u36 Z2661 36),Z6272,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7401 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3575,(R (R Z7556 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨Z948,(R Z4734 u76 76),Z948,Z948⟩,⟨Z2125,(R Z5352 u86 86),Z2125,Z2125⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6680 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z277 102),Z3810,(R Z7723 u44 44),(R u102 Z277 102)⟩,⟨(R u90 Z1268 90),(R Z4916 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2289 u100 100) u112 112),Z5607,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u127 Z3049 127),(R Z6826 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4072 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1520,(R Z5056 u76 76),Z1520,Z1520⟩,⟨(R u113 Z2531 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3209,(R (R Z7089 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z705,Z4321,Z705,Z705⟩,⟨Z1885,Z5191,Z1885,Z1885⟩,⟨(R Z2696 u100 100),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3323,(R Z7432 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7602,(R u65 Z129 65)⟩,⟨(R u82 Z999 82),Z4771,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2156,(R Z5397 u86 86),Z2156,Z2156⟩,⟨(R u49 Z2930 49),Z6729,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3849,(R Z7761 u44 44),(R u79 Z328 79)⟩,⟨Z1343,(R (R Z4940 u76 76) u86 86),Z1343,Z1343⟩,⟨Z2328,Z5690,Z2328,Z2328⟩,⟨(R Z3096 u44 44),Z6855,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z530 15),Z4144,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5080 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6028,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3226,Z7133,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z727 15),Z4444,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5219,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2739 113),(R (R Z6389 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3395,(R (R (R Z7496 u24 24) u44 44) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3684,(R Z7646 u92 92),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4801,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2176,Z5441,Z2176,Z2176⟩,⟨Z2986,(R (R Z6779 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u104 Z383 104),Z3882,(R Z7833 u44 44),(R u104 Z383 104)⟩,⟨Z1403,(R Z4980 u76 76),Z1403,Z1403⟩,⟨(R u48 Z2360 48),Z5736,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3125 63),(R Z6896 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4208,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5120,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6125,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3253 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4528,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1989,Z5261,Z1989,Z1989⟩,⟨Z2781,(R Z6464 u92 92),Z2781,Z2781⟩,⟨Z3458,(R (R Z7513 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37178 ok37178)
