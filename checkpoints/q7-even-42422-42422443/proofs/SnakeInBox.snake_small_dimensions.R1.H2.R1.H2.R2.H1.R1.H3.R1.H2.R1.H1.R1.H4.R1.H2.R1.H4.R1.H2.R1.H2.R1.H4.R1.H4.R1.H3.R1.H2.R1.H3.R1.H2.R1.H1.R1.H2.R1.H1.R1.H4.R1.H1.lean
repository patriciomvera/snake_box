import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s35225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 1099005867393450088) (lf 57349)) (node (lf 6509830161) (lf 1008908582051905594) (lf 129749620391978) (lf 6509830161)) (node (lf 15503909063) (lf 113261241024556) (lf 15503909063) (lf 15503909063)) (node (lf 7181262891) (lf 1004384089891045384) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3506497) (lf 76969840771084) (lf 1138699)) (node (lf 16040452239) (lf 138548129792016) (lf 909835981346619460) (lf 16040452239)) (node (lf 7718199315) (lf 136353804124246) (lf 7718199315) (lf 7718199315)) (node (lf 1974509) (lf 860278798225293332) (lf 1974509) (lf 1974509))) (node (node (lf 10805715081) (lf 3506545) (lf 828743699055067156) (lf 10805715081)) (node (lf 101167217918100) (lf 963864884028997656) (lf 101167217918100) (lf 101167217918100)) (node (lf 121510733439131) (lf 9150512897748741242926) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121032761) (lf 122606687060006) (lf 8121032761) (lf 8121032761))) (node (node (lf 12550627475) (lf 864780749122306076) (lf 101159633616932) (lf 12550627475)) (node (lf 1126004372998078618) (lf 117658213859356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925349) (lf 9150566947541339553850) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 120952655151164) (lf 974959) (lf 974959)))) (node (node (node (lf 1335431) (lf 3178789) (lf 7748299118475156291592) (lf 1335431)) (node (lf 10773132750418740527108) (lf 1080977173353726030) (lf 990889780730953778) (lf 10773132750418740527108)) (node (lf 99740291233316286277107722) (lf 105565196386356) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016382146554406048989228) (lf 945830694914506760) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957921293) (lf 3260747) (lf 76970377691148) (lf 24740957921293)) (node (lf 1080969475363537040) (lf 9150449830861283524624) (lf 1062977062656868420) (lf 1080969475363537040)) (node (lf 7852499027) (lf 6715425585324827770924) (lf 7852499027) (lf 7852499027)) (node (lf 16443662547) (lf 909832138022010900) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 3383707) (lf 8117396136133673811988) (lf 12013756563)) (node (lf 101717107957911) (lf 1116991671687872536) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 7600923348458071916596) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 1098983323579875366) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 12885450816) (lf 129749620391972) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 810733699934355484) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 8855419045659984740416) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 122610311200836) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 9002812823478508863496) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1117015863829921888) (lf 1098979471933276216) (lf 1035927981061849222)) (node (lf 59929625468997) (lf 138550679928886) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211047) (lf 1004393985764278284) (lf 7584211047) (lf 7584211047))) (node (node (lf 774704907278172292) (lf 3473751) (lf 990868890009960460) (lf 774704907278172292)) (node (lf 6863008549520194945170) (lf 810733698323546136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 9150422824656682041388) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 1099000914557960212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 981874338628845584) (lf 1062930883168206868) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1080969471201902616) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718491165) (lf 8855364995867386429492) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 97861098790962) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489035404) (lf 837764099630121004) (lf 1062940778772643878) (lf 990879889489035404)) (node (lf 1581247) (lf 7600923335263932383260) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 1080987063388209228) (lf 7047274535) (lf 7047274535)) (node (lf 17249018097) (lf 1098987168514957382) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 990866690986770440) (lf 13355786375)) (node (lf 59926403964941) (lf 7084252365015470014480) (lf 115454224400444) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 909832137485139980) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3309923) (lf 9002956940865608237068) (lf 13892968591)) (node (lf 33538930286629) (lf 12482723864) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967255) (lf 9150548925446248644652) (lf 8120967255) (lf 8120967255)) (node (lf 16712130803) (lf 115461539381284) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143619751945) (lf 113262784528408) (lf 91263491948580) (lf 18143619751945)) (node (lf 1116998273120780468) (lf 1008926169741606936) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843423) (lf 7600923351756606799930) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 945860937456959544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269903) (lf 1008905283517022260) (lf 1098969576328691750) (lf 1269903)) (node (lf 614467) (lf 9298086840443081441308) (lf 614467) (lf 614467)) (node (lf 1621357445551800420) (lf 9150593984532266614870) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3482023) (lf 1044950575089516626) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548869) (lf 3293461) (lf 5460866824533992112136) (lf 548869)) (node (lf 15100813469) (lf 105564055633984) (lf 828760191998033970) (lf 15100813469)) (node (lf 127008023044231) (lf 136350985551916) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 860288693024784392) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3195205) (lf 1062926485121433612) (lf 2885804043)) (node (lf 11745468561) (lf 6641611572038928285712) (lf 945866977925742660) (lf 11745468561)) (node (lf 120410953375891) (lf 136354072559706) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 860285395295158292) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3252619) (lf 1062930883167993876) (lf 3422724115)) (node (lf 1499191) (lf 1135001672419213336) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 8043600170231632674868) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 1004411579695415334) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 1008895937198424092) (lf 1098979471933243428) (lf 14698373275)) (node (lf 35738222026797) (lf 136349911810076) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925351) (lf 9150666026733141884986) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 134148203995196) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3309861) (lf 828737101985251336) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1135020368882270286) (lf 9002902918560800620594) (lf 88255274414894044026257412)) (node (lf 129206509461643) (lf 119858847760436) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127639725) (lf 1062924286098661384) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 80999653353768227677749252) (lf 3391821) (lf 801717703512834060) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 1116971880478769168) (lf 9002920943954426413126) (lf 32439284441139)) (node (lf 7852417045) (lf 7600869300864496861228) (lf 7852417045) (lf 7852417045)) (node (lf 16846315731) (lf 945837291984273428) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 1335363) (lf 81368424349716) (lf 1220629)) (node (lf 100617327796375) (lf 1116992771199516696) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 8855301945472603127860) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255332411) (lf 14965768234) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 13825761358) (lf 1062960569982205988) (lf 86322065875085)) (node (lf 68723570810925) (lf 8855247889082935050268) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693637) (lf 9298167925027583557696) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 129755190755396) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000343173) (lf 3440943) (lf 7748461248061741924360) (lf 10000343173)) (node (lf 58827831894059) (lf 1135039058432458864) (lf 990893079265837112) (lf 58827831894059)) (node (lf 12249052438445024641036) (lf 117660227125306) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194347) (lf 801717705861644300) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3391835) (lf 909804095509397516) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 85767007469592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 8265006130714777223212) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 14965620772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691192343) (lf 85764256006168) (lf 8117477200926966628372) (lf 3691192343)) (node (lf 35737953542169) (lf 117653516156952) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103322218653) (lf 8265123228703135580212) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 909824987639660594) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 927836092177694764) (lf 8707664934791293583398) (lf 221199)) (node (lf 1581121) (lf 9298023790048298139676) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1135043453861691468) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 990902981514461258) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3440955) (lf 8707773004689676255240) (lf 13355901063)) (node (lf 59927477723149) (lf 9297861653864642740240) (lf 134148203774012) (lf 59927477723149)) (node (lf 16175079631) (lf 14630469708) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200723048) (lf 945832893937762316) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224988445433233416) (lf 3309929) (lf 9003074034455920082956) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 14362001432) (lf 64325255864357) (lf 64325255864357)) (node (lf 794649) (lf 8855446056262632734764) (lf 794649) (lf 794649)) (node (lf 16577880279) (lf 122610311200804) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410069) (lf 123156241842200) (lf 4026875940) (lf 3825410069)) (node (lf 1531963) (lf 1117015860944044056) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 8855301948771138011194) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 990893079467360312) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564823) (lf 864791194952532022) (lf 9002920926362240368678) (lf 1564823)) (node (lf 1728707) (lf 9298140883638609985564) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 9150593986731289870426) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227913) (lf 1062972121699680338) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 630578718649188360) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 1080969474624847936) (lf 909824986230259762) (lf 1008911880453062800)) (node (lf 15637995657) (lf 11677564974) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930667) (lf 105012487815176) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403029131) (lf 3162439) (lf 6789149493632830849036) (lf 10403029131)) (node (lf 16174669969) (lf 7600869285471334072336) (lf 1098989367538040900) (lf 16174669969)) (node (lf 1089988771729391762) (lf 138553498501216) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896979) (lf 105013293056020) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570453523) (lf 3187075) (lf 801722102096216084) (lf 5570453523)) (node (lf 65424767508519) (lf 837768490630152216) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 7084387492795500675124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 945847187588923430) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888187405) (lf 11544059948) (lf 127550328635428) (lf 18143888187405)) (node (lf 33539064504349) (lf 7084324429206577840156) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 1080969471202000960) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 111063492804676) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3309863) (lf 828737101985300488) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1080981571400237142) (lf 9003056040948131495986) (lf 10847144907794593103878)) (node (lf 1053955576127045770) (lf 138550545711156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 1099000913752653832) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049483) (lf 3457359) (lf 828739301813977100) (lf 95118293049483)) (node (lf 92487031319406406334308386) (lf 9150548910053085855760) (lf 8707854105766852788298) (lf 92487031319406406334308386)) (node (lf 958533) (lf 8855247897879028072492) (lf 958533) (lf 958533)) (node (lf 2007157) (lf 1004423673115541524) (lf 2007157) (lf 2007157))) (node (node (lf 3557007381) (lf 10939924496) (lf 990873288056471572) (lf 3557007381)) (node (lf 7010591510958326464662) (lf 1008908577555300376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 963869282075770932) (lf 8389402717) (lf 8389402717)) (node (lf 16980599003) (lf 111057050353706) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 15033720928) (lf 1098999263142838308) (lf 121506840682645)) (node (lf 95509714830349899919687724) (lf 7084387479601361141788) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6778560549) (lf 981897974504865868) (lf 6778560549) (lf 6778560549)) (node (lf 8658034753) (lf 134148203995204) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1543577607) (lf 3162419) (lf 891787497708158984) (lf 1543577607)) (node (lf 90068884532266470469812234) (lf 774698303697911824) (lf 7748524324844804292664) (lf 90068884532266470469812234)) (node (lf 12322920488879339945998) (lf 136351925076026) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 76972189777932) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3408225) (lf 1062926485121695756) (lf 5301985295)) (node (lf 31339638579221) (lf 1008892084880637976) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 981879282807177260) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117027414004498612) (lf 122607894986788) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159239) (lf 94560953065496) (lf 8117513229723985657876) (lf 12282159239)) (node (lf 11511308769138242404404) (lf 963883575726948376) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1135030266232520860) (lf 9298239976024551850036) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419772) (lf 1098976173398679602) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778255) (lf 1080958479508570156) (lf 8707691956389057855526) (lf 778255)) (node (lf 96718788228421268288241696) (lf 1008892084881031196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 8265123242996786741326) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 1062960569982378058) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3244349) (lf 666609714691473420) (lf 13745036271623)) (node (lf 15839109260) (lf 102264245534736) (lf 1044946171204288572) (lf 15839109260)) (node (lf 1843345) (lf 16912449612) (lf 1843345) (lf 1843345)) (node (lf 16175194349) (lf 1044912086343999500) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 3309933) (lf 81367887282196) (lf 9731956877)) (node (lf 64325524299797) (lf 16643981336) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 9298276000423524368428) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 129757338239012) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 136350381572120) (lf 129749620178980) (lf 6107144219)) (node (lf 67624059232299) (lf 94568469331996) (lf 67624059232299) (lf 67624059232299)) (node (lf 1153045214564941984) (lf 1008908577555447866) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1139548161054703836) (lf 1098979471933562936) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214830105) (lf 1080963977066709046) (lf 101159096746026) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 9150666010240467468316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 9298276037806919712880) (lf 16712016101) (lf 16712016101)) (node (lf 3178765) (lf 1044956066809110620) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 666607514057605128) (lf 1335429)) (node (lf 352291) (lf 136352529055820) (lf 1098976173398392882) (lf 352291)) (node (lf 50033081294923) (lf 136351119769646) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 909832137216704520) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 909811796654784651) (lf 3342663) (lf 8707610877302113878028) (lf 909811796654784651)) (node (lf 16174817425) (lf 8043618164838932889616) (lf 1098993765584617540) (lf 16174817425)) (node (lf 680005) (lf 6641611587432091074604) (lf 680005) (lf 680005)) (node (lf 7718199347) (lf 81370236354580) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3416479) (lf 828743699323617300) (lf 12013707411)) (node (lf 65424633258007) (lf 963869282075574296) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 8264979113515059462196) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 1004423674323501094) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 12215148598) (lf 111055641018404) (lf 51129237020685)) (node (lf 68723570860061) (lf 9297933718055750565916) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 9150512907644345892928) (lf 1990819) (lf 1990819)) (node (lf 2023663) (lf 115455096930372) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 6789203534629336137736) (lf 4630585349)) (node (lf 127005875298439) (lf 1080983768276009050) (lf 945857082320977976) (lf 127005875298439)) (node (lf 42336231399437) (lf 117659958689846) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930598572) (lf 105012755988492) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6346382602072256233604) (lf 3342675) (lf 8707691942095406694412) (lf 6346382602072256233604)) (node (lf 100617462112403) (lf 9298167898639304491024) (lf 9003074072938827055186) (lf 100617462112403)) (node (lf 6241689621) (lf 9150404810258172526636) (lf 6241689621) (lf 6241689621)) (node (lf 8389566517) (lf 1062954525352886292) (lf 8389566517) (lf 8389566517))) (node (node (lf 810733704834072708) (lf 864780748316999696) (lf 909808493555908628) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 927847081589604376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 1135006070465986612) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 134148203995178) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 16912769148) (lf 91263491981350) (lf 8117288054694580748428)) (node (lf 532543) (lf 8264979100320919928860) (lf 532543) (lf 532543)) (node (lf 134156258181349) (lf 1008923970718318668) (lf 134156258181349) (lf 134156258181349)) (node (lf 17249050873) (lf 1004418178912763974) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 1062924286098374664) (lf 4765048839)) (node (lf 24741897609229) (lf 1008885487810838544) (lf 9002956965054864048184) (lf 24741897609229)) (node (lf 13893197967) (lf 117660629778496) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 76972189843468) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3514795) (lf 8560199054298754662412) (lf 11745222795)) (node (lf 64325524299827) (lf 11543085080) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798001593970114710) (lf 8043708252224643252268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 12818350116) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 107214597963800) (lf 9003001981259928535060) (lf 13745439023113)) (node (lf 136902151184567) (lf 1008923970718318616) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 8265006136212335362102) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 105015709040696) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319055) (lf 837768497676632116) (lf 891803990382641190) (lf 1319055)) (node (lf 17248559289) (lf 8043708243428550230044) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266164902) (lf 9150593980134220103758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 1099000918181838922) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188963496839159814) (lf 3375425) (lf 8707529812508821061644) (lf 1188963496839159814)) (node (lf 11142328850567594852366) (lf 119856431841296) (lf 1044956066809086012) (lf 11142328850567594852366)) (node (lf 1728595) (lf 138552290541646) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 1098955282677751820) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3408241) (lf 1098959680723779604) (lf 9731940489)) (node (lf 101716973740181) (lf 819749693805658136) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 8043591159733843034158) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 105014500868134) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361555) (lf 774708756574732316) (lf 97861098684452) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 102265050841116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 9150512904345811009594) (lf 876647) (lf 876647)) (node (lf 1056863) (lf 14965833788) (lf 1056863) (lf 1056863))) (node (node (lf 2214797329) (lf 864793393975787578) (lf 120952453562410) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 100067101294636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 630578720997998600) (lf 7315742795) (lf 7315742795)) (node (lf 3375377) (lf 1098999263142862940) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90117) (lf 3424531) (lf 1099008064269221996) (lf 90117)) (node (lf 6510092321) (lf 1080966176089964602) (lf 134148203773994) (lf 6510092321)) (node (lf 14430036103) (lf 117659287601196) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 122604673597448) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812045835) (lf 3522881) (lf 76970377641996) (lf 1812045835)) (node (lf 131403384938639) (lf 8043555114444149587984) (lf 1044943972181000260) (lf 131403384938639)) (node (lf 63228026216531) (lf 138552827412566) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952553) (lf 1004393986301149204) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187977) (lf 3539313) (lf 81367887331348) (lf 1187977)) (node (lf 134152768102578) (lf 981879282806915096) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003542139083) (lf 6863008549512073887796) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943288) (lf 105014501081126) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111123) (lf 89620667269148) (lf 909828284765110308) (lf 14698111123)) (node (lf 137451705688218) (lf 119857237147676) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990885) (lf 8855446063959214129210) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 127556167467068) (lf 909407) (lf 909407)))) (node (node (node (lf 1597575) (lf 3195173) (lf 8707529810309797806088) (lf 1597575)) (node (lf 10773348927599370608674) (lf 1117005968225271886) (lf 1044932977064706098) (lf 10773348927599370608674)) (node (lf 99740291233317385788735498) (lf 12080218164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824868412175078228012) (lf 1004418174752014344) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42333143965709) (lf 3293515) (lf 909804095509184524) (lf 42333143965709)) (node (lf 131954281660560) (lf 9298023783451228373008) (lf 1099005860212703300) (lf 131954281660560)) (node (lf 6241804309) (lf 6862999537914772619308) (lf 6241804309) (lf 6241804309)) (node (lf 16443662515) (lf 909808494965243924) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 3473791) (lf 8560117993903508357140) (lf 14161240211)) (node (lf 135802102669491) (lf 1135006070465789976) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869901) (lf 7896071253637961613364) (lf 6241869901) (lf 6241869901)) (node (lf 8389615723) (lf 1099000915765919782) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 622627) (lf 134148203773988) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 7600869292068403839004) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 9150566950839874437184) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 127556167467076) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 828737102253850632) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1117015865977405536) (lf 891813885987291192) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 105565599039546) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 105012756037644) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907479523460) (lf 3277145) (lf 1044912086343712780) (lf 774704907479523460)) (node (lf 8929061901273753084066) (lf 819740897712504856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5839151175) (lf 9297996777246626889772) (lf 5839151175) (lf 5839151175)) (node (lf 139104933028069) (lf 105014500835364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 98966516703364) (lf 1080953530431176720) (lf 1098959680724041748) (lf 98966516703364)) (node (lf 35737953558553) (lf 1116998268757737496) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 9298086853637220974644) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019261) (lf 105015306387506) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270363) (lf 837764093187670060) (lf 801731997163995174) (lf 270363)) (node (lf 1564859) (lf 7896071240443822080028) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 1117015860944044108) (lf 7986798631) (lf 7986798631)) (node (lf 17249018081) (lf 1099000917913403462) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 1044909887320522760) (lf 11208351879)) (node (lf 33538124849165) (lf 7600761199080276983824) (lf 120952453627964) (lf 33538124849165)) (node (lf 1843407) (lf 138551351017536) (lf 1843407) (lf 1843407)) (node (lf 13577380161132323242088) (lf 909804096918732812) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3342691) (lf 8560280119092047478796) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 12885426200) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510272537) (lf 8265123224305089069100) (lf 6510272537) (lf 6510272537)) (node (lf 16712130791) (lf 122609640030244) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797333) (lf 117658683621400) (lf 91264028819492) (lf 2214797333)) (node (lf 136351858475188) (lf 1117012562409111576) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827035) (lf 7896071256936496496698) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 945857083193573432) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564827) (lf 1080962877555081268) (lf 7748524314949199642662) (lf 1564827)) (node (lf 680003) (lf 8265105201110486532124) (lf 680003) (lf 680003)) (node (lf 1621361843598311524) (lf 9298167937122211463254) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3383707) (lf 1044950569250971730) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 90119) (lf 3277083) (lf 630578717038575624) (lf 90119)) (node (lf 12953329809) (lf 927847087293972544) (lf 828760192534904882) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 138550008840236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 1004403881100640264) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3227973) (lf 1098955282677268492) (lf 2885902347)) (node (lf 16174669997) (lf 6862999522521609830416) (lf 990902974870536260) (lf 16174669997)) (node (lf 133605361344659) (lf 138553095848026) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986913395) (lf 1004400583371014164) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 3424633) (lf 1098959680723828756) (lf 5570207763)) (node (lf 31339772796967) (lf 810743593928343576) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 8264961099116549947444) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283625) (lf 909832139229970470) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043618171440365453450) (lf 1080953531236483100) (lf 4563894308) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 138548935098396) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 9298276008120105762874) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 134155384815676) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3326245) (lf 74770817515528) (lf 1335443)) (node (lf 1368103) (lf 981902379597906006) (lf 9002920932959310135346) (lf 1368103)) (node (lf 129207314768011) (lf 123157382692916) (lf 129207314768011) (lf 129207314768011)) (node (lf 139104396091621) (lf 1062972116733624328) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 801717704049704972) (lf 81000834017446539126980612)) (node (lf 32439284424723) (lf 7896134284241535614992) (lf 8707809069770579001418) (lf 32439284424723)) (node (lf 761925) (lf 7896017206044386557996) (lf 761925) (lf 761925)) (node (lf 16846315699) (lf 1004418175557320724) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 10939367491) (lf 891794094777925652) (lf 29139004497941)) (node (lf 135801968418983) (lf 864793387331960856) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 9150449850652492824628) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 12818350122) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 14362632278) (lf 1098989367538040868) (lf 121506572230805)) (node (lf 68723570810909) (lf 9297969746852769595420) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 9298239982621621616704) (lf 7315693605) (lf 7315693605)) (node (lf 8658067521) (lf 129749620613188) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 8117396129536604045320) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1135043458626453624) (lf 1044936275599589432) (lf 90067113590792198824411146)) (node (lf 12249124504285601153036) (lf 119859250413626) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 1004400582834143244) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3490139) (lf 945832893065232396) (lf 3154255887)) (node (lf 1482805) (lf 927827290380009496) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 9150449846254446313516) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 105015306240036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838675991) (lf 89620666875928) (lf 8560199058696801173524) (lf 5838675991)) (node (lf 66524816023605) (lf 123151745384472) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553499295962) (lf 8855419039062914973748) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727329366077) (lf 1062972119552196658) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778267) (lf 963864889196724268) (lf 9002812839971183280166) (lf 778267)) (node (lf 70922862567481) (lf 927827290380402716) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638257863) (lf 8043744299713359953998) (lf 15638257863) (lf 15638257863)) (node (lf 17248821441) (lf 990902975072010314) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 8117513223126915891208) (lf 13356032135)) (node (lf 11068532857727317475340) (lf 94567664025616) (lf 1098987168514752572) (lf 11068532857727317475340)) (node (lf 15101190289) (lf 15033172044) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200706664) (lf 1004418175020449804) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784716) (lf 3342697) (lf 81366679322644) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 14630469656) (lf 64325255864341) (lf 64325255864341)) (node (lf 991257) (lf 9150593961442522431532) (lf 991257) (lf 991257)) (node (lf 16577880247) (lf 127556167467044) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825475609) (lf 123158389325848) (lf 4563746852) (lf 3825475609)) (node (lf 33539064487979) (lf 1135030259721961496) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 9150449853951027707962) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975724) (lf 1044940129259290680) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826967) (lf 100066497495094) (lf 97860561813546) (lf 1826967)) (node (lf 6778626117) (lf 8855446047466539712540) (lf 6778626117) (lf 6778626117)) (node (lf 16712016103) (lf 9298167939321234718810) (lf 16712016103) (lf 16712016103)) (node (lf 3260681) (lf 1098993770618060882) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 630578719186059272) (lf 1106053)) (node (lf 1335331) (lf 1135012670153392192) (lf 990889780730888242) (lf 1335331)) (node (lf 1908873) (lf 113261375242286) (lf 1908873) (lf 1908873)) (node (lf 62129722712141) (lf 74773166587912) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624254603) (lf 3211591) (lf 747674507984289804) (lf 13624254603)) (node (lf 12953428113) (lf 7896017190651223769104) (lf 990907372917112900) (lf 12953428113)) (node (lf 1089990970752647314) (lf 136355548954736) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896947) (lf 81370236289044) (lf 7986896947) (lf 7986896947))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 7453286327881157722132) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 864790088797028376) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675162) (lf 837768491838160948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 1004418176765280294) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537319477269) (lf 13087637548) (lf 129749620326436) (lf 33537319477269)) (node (lf 68723570860085) (lf 774704902915325980) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 1116998268757835840) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 111057050353732) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3326247) (lf 74770817564680) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1117010366271782998) (lf 9003074055346641010738) (lf 10847144912192639614982)) (node (lf 1053962173196812426) (lf 102266795671606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9298240007368016167084) (lf 860268902083624972) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720901) (lf 3490127) (lf 7453313345080875483148) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 8265123208911926280208) (lf 8707908148962381332554) (lf 92487031301390908245950482)) (node (lf 565269) (lf 9297969755648862617644) (lf 565269) (lf 565269)) (node (lf 8389566579) (lf 1044940126843371540) (lf 8389566579) (lf 8389566579))) (node (node (lf 83417800140907063963435012) (lf 774708755769425936) (lf 1044916484390223892) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 1080966172666970136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 981883680853688372) (lf 6510321693) (lf 6510321693)) (node (lf 16980598971) (lf 122610311200810) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 15033172035) (lf 1062977062656868388) (lf 121506840682637)) (node (lf 95509714816837451367415836) (lf 837755297698627612) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906709733) (lf 1008919572671742028) (lf 15906709733) (lf 15906709733)) (node (lf 8657969249) (lf 134155384815684) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 909801896486076424) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 810727101253746704) (lf 8117477220718175928376) (lf 90068884532267569981440010)) (node (lf 12322920488879339913230) (lf 138550948364346) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 122604942229516) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3440993) (lf 1098955282677530636) (lf 9731956875)) (node (lf 64325255864371) (lf 1080949679992307736) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 1008900880974053420) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135041812513980596) (lf 12818284580) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642887) (lf 94568939094040) (lf 8707809040083765051412) (lf 14429642887)) (node (lf 11511308765289750364184) (lf 1008919572671741976) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 138553297944732) (lf 7084387493895012302902) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658288700) (lf 1099000916571226162) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 1116987276527599660) (lf 91264028999718) (lf 86441664369572614215221262)) (node (lf 11806492703664705601568) (lf 1116978477548535836) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 8855419053356566134862) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 1062972121162809418) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 3277117) (lf 666609715228344332) (lf 9739988966106397196292)) (node (lf 1433647) (lf 105562780467216) (lf 1062960569982206012) (lf 1433647)) (node (lf 1974417) (lf 123159127523406) (lf 1974417) (lf 1974417)) (node (lf 16175194345) (lf 1062926485121916940) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 3342701) (lf 81368424153108) (lf 9731956873)) (node (lf 64324987297813) (lf 16912449560) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 6862999539014284247086) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 134153237332004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 136352529055768) (lf 134148203560996) (lf 3959644179)) (node (lf 32439015923739) (lf 95667980976156) (lf 32439015923739) (lf 32439015923739)) (node (lf 843877) (lf 1116994970222952506) (lf 843877) (lf 843877)) (node (lf 1153060609204256988) (lf 1099000916973879352) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2214830097) (lf 1116992774085738550) (lf 101159633616938) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 9298275991627431346204) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081641) (lf 122605479125012) (lf 16712081641) (lf 16712081641)) (node (lf 3244301) (lf 1062970471157170268) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 6789068426640514777096) (lf 1597573)) (node (lf 417827) (lf 963883583041880142) (lf 891810587452407858) (lf 417827)) (node (lf 99740291233317385855918146) (lf 138550143057966) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129722466349) (lf 909801897895477256) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 3162443) (lf 9002758782482003574796) (lf 1155085)) (node (lf 105564794618000) (lf 8264979093723850162192) (lf 1044956066809086020) (lf 105564794618000)) (node (lf 958547) (lf 6715398563727063498796) (lf 958547) (lf 958547)) (node (lf 111830139851395719213236274) (lf 122605479165972) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161191059) (lf 3506557) (lf 828743699860488212) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 981883680853491736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 8855274923874838855732) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410315186360) (lf 1044940128051331110) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569877) (lf 12483584058) (lf 115454224400420) (lf 51131384569877)) (node (lf 35738221977645) (lf 6715425576528734748700) (lf 35738221977645) (lf 35738221977645)) (node (lf 8929278100447367282850) (lf 9298086860234290741312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023647) (lf 122609640030276) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 801715505026449416) (lf 1409392645)) (node (lf 819750800901554310) (lf 1080983770423492698) (lf 990893079265771576) (lf 819750800901554310)) (node (lf 59929625469003) (lf 123157516910646) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399366828) (lf 76972189581324) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 702640716170477700) (lf 3424597) (lf 9002839847275296391180) (lf 702640716170477700)) (node (lf 133602945179827) (lf 10469212184) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852498965) (lf 7084387488397454164012) (lf 7852498965) (lf 7852498965)) (node (lf 112434676557187077582389300) (lf 1062930883168428052) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85771907383428) (lf 89619861962768) (lf 945837291111743508) (lf 85771907383428)) (node (lf 1515577) (lf 963875879145439256) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 7896134304032744914996) (lf 8389369933) (lf 8389369933)) (node (lf 16846250171) (lf 134155384815658) (lf 16846250171) (lf 16846250171))) (node (node (lf 990879889489084564) (lf 810742501865848876) (lf 91264028852262) (lf 990879889489084564)) (node (lf 516155) (lf 9150422815860589019164) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1117010363385823308) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 990900776048754758) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3522869) (lf 1098953083654209544) (lf 9597689991)) (node (lf 59926403964965) (lf 1116971880478343184) (lf 8707854095871248138296) (lf 59926403964965)) (node (lf 16040714439) (lf 119859653066816) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 122604942295052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3539297) (lf 8707773006888699510796) (lf 13892706443)) (node (lf 29140480991253) (lf 11677319192) (lf 29140480991253) (lf 29140480991253)) (node (lf 794711) (lf 8265069181109560524844) (lf 794711) (lf 794711)) (node (lf 8121147447) (lf 6375899172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910037) (lf 105564055535640) (lf 8707908119275567382548) (lf 1677910037)) (node (lf 136902151184565) (lf 1080981565829988376) (lf 136902151184565) (lf 136902151184565)) (node (lf 778331) (lf 9150449851752004452406) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 101161445654584) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564833) (lf 864790095440904244) (lf 945847186716393510) (lf 1564833)) (node (lf 1153027620231119008) (lf 8265069172313467502620) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 9298167932724164952142) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 990907379560972370) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188963496839159812) (lf 3408193) (lf 9002677717688710758412) (lf 1188963496839159812)) (node (lf 11142328850567594819598) (lf 123154966773776) (lf 1098999263142838332) (lf 11142328850567594819598)) (node (lf 6107619411) (lf 119861129461846) (lf 6107619411) (lf 6107619411)) (node (lf 16175177961) (lf 105013292859412) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715085) (lf 3441009) (lf 7305658332095684329492) (lf 10805715085)) (node (lf 134702591025331) (lf 864785690750451736) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825607806998102042) (lf 8264952088618760306734) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121131113) (lf 860285396503117862) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537361547) (lf 810737553593761820) (lf 990889780730806308) (lf 10537361547)) (node (lf 138001260109979) (lf 105563585773596) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 8265105217603160948794) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 122608834625596) (lf 1007735) (lf 1007735))) (node (node (lf 4362346521) (lf 102265520750650) (lf 127550328635434) (lf 4362346521)) (node (lf 14430101703) (lf 102266124582956) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 1004379691844468744) (lf 7315742763) (lf 7315742763)) (node (lf 3408145) (lf 1099000919389798492) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155653) (lf 3522835) (lf 1099008059235991647) (lf 155653)) (node (lf 10805813393) (lf 1116994973108994106) (lf 1098987168514752554) (lf 10805813393)) (node (lf 127008023109831) (lf 123156845821996) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1004393985495842824) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3547567) (lf 909804095509135372) (lf 2885787659)) (node (lf 1071961176664227982) (lf 8264916043329066860560) (lf 1062958370958917700) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 123159932829786) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974505) (lf 105013292908564) (lf 1974505) (lf 1974505))) (node (node (lf 1319057) (lf 3424627) (lf 81368424202260) (lf 1319057)) (node (lf 134152566751380) (lf 1008900880973791256) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733373595) (lf 7084369478396991160372) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 91265841004582) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 927831143905607708) (lf 990893079265738788) (lf 12550627467)) (node (lf 1126004372998078618) (lf 123155772080156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 9150593969139103825978) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 129749620613180) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3227941) (lf 9002677715489687502856) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1117005970372755534) (lf 1062947375842623538) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 113261777895476) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 990896930509520904) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42334217707533) (lf 3342667) (lf 990868890009813004) (lf 42334217707533)) (node (lf 131954281644176) (lf 927820693310636048) (lf 1099008059235991620) (lf 131954281644176)) (node (lf 7852417093) (lf 7084360466799689891884) (lf 7852417093) (lf 7852417093)) (node (lf 16577880275) (lf 1004413777510744084) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 3506559) (lf 8707691946493453205524) (lf 14161436819)) (node (lf 101717107859607) (lf 837769590141796376) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 8043645206227906461748) (lf 8389369947) (lf 8389369947)) (node (lf 8389615707) (lf 122607492284458) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 1335372) (lf 1062958370958917668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 7896017197248293535772) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 8855446067257749012544) (lf 7047258149) (lf 7047258149)) (node (lf 8658067577) (lf 127550328922180) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 828737102790721544) (lf 4630814725)) (node (lf 32438747504683) (lf 1117024659922944112) (lf 909828284765208632) (lf 32438747504683)) (node (lf 59928551661581) (lf 12482871354) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 76972189630476) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3342681) (lf 1062926485121630220) (lf 1171471)) (node (lf 8929043885775664726162) (lf 837755296490422296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839052823) (lf 864785691555921964) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028021) (lf 122606686879780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 1116999919636250640) (lf 9002902902068126203924) (lf 1237015)) (node (lf 66524816023607) (lf 1135012667535654936) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 8043744285419708792884) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558077) (lf 97862910771250) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270351) (lf 864785697394393132) (lf 801731997700866086) (lf 270351)) (node (lf 1564855) (lf 8265006121918684200988) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1135030259721961548) (lf 6912794663) (lf 6912794663)) (node (lf 17249018049) (lf 945866978798223434) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355835527) (lf 3277113) (lf 1062924286098440200) (lf 13355835527)) (node (lf 59927477723173) (lf 8264843985735028801552) (lf 127550328700988) (lf 59927477723173)) (node (lf 1974479) (lf 13825065036) (lf 1974479) (lf 1974479)) (node (lf 1657386792662171752) (lf 1004413776973873164) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 3178857) (lf 8707854071681992327180) (lf 1187857)) (node (lf 64325524332597) (lf 622616) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120885273) (lf 8855419034664868462636) (lf 8120885273) (lf 8120885273)) (node (lf 16712130775) (lf 120959097602084) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759285257) (lf 117660831105048) (lf 1062940778772611108) (lf 31337759285257)) (node (lf 136352328261814) (lf 1135026961187029016) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827031) (lf 8043645209526441345082) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 1004418177973239864) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826971) (lf 1135006073083625524) (lf 8707755006783841157158) (lf 1826971)) (node (lf 1630403) (lf 8855401011470265925660) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098150) (lf 9150666042126304673878) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178761) (lf 1044957723190165586) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3375389) (lf 630578717441228808) (lf 155655)) (node (lf 15100813457) (lf 981890282822516800) (lf 9002839868166017318962) (lf 15100813457)) (node (lf 1908935) (lf 98967723868206) (lf 1908935) (lf 1908935)) (node (lf 1126030764565946570) (lf 105012487749640) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 5033517067) (lf 3293509) (lf 747674506776330252) (lf 5033517067)) (node (lf 12953444497) (lf 7084360451406527102992) (lf 1044946171204288580) (lf 12953444497)) (node (lf 1089990970954113218) (lf 131956428636256) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 828743701672427540) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 3449251) (lf 6789203541226405904404) (lf 3422773267)) (node (lf 31339772796951) (lf 864786790262095896) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407790235) (lf 9150404814656219037748) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 909818390569893926) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 1116982328255512604) (lf 111055640952868) (lf 1286173)) (node (lf 68723839311931) (lf 6641602571436743295004) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 963875879145537600) (lf 1892547) (lf 1892547)) (node (lf 2105567) (lf 108858027065412) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3162407) (lf 74771354386440) (lf 1597587)) (node (lf 30239724199943) (lf 1008923975214694486) (lf 8707854092572713254962) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 131953475846196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091565) (lf 1098983321566609416) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 81000834017453136196747268) (lf 3408207) (lf 9002812825677532119052) (lf 81000834017453136196747268)) (node (lf 63225878437907) (lf 8265069165716397735952) (lf 9002956974950468698186) (lf 63225878437907)) (node (lf 958557) (lf 8043591158634331406380) (lf 958557) (lf 958557)) (node (lf 16309182643) (lf 990896931314827284) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946361877) (lf 107212047581200) (lf 909808493555843092) (lf 1946361877)) (node (lf 135801968418967) (lf 963872580610506776) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605853) (lf 9298023803242437673012) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 6375899178) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 14631067738) (lf 1098993765584617508) (lf 121506572230797)) (node (lf 68723570745373) (lf 6863008536317934354460) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 9298276011418640646208) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 129757338239044) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 81373256810629) (lf 3506479) (lf 8707691939896383438856) (lf 81373256810629)) (node (lf 90068884532267570048622626) (lf 702640708586242064) (lf 1062950674377506872) (lf 90068884532267570048622626)) (node (lf 12249124504285601103884) (lf 123157785346106) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194319) (lf 860288693293219852) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3318163) (lf 990868890010025996) (lf 5301739535)) (node (lf 33538930286643) (lf 963856087935844376) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164759) (lf 9298023798844391161900) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040563618513076) (lf 122607492284452) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 107212852920344) (lf 8707773011286746021908) (lf 12282159251)) (node (lf 66524279119897) (lf 136347495530520) (lf 66524279119897) (lf 66524279119897)) (node (lf 123160135155868) (lf 8855446060660679245876) (lf 123160135155868) (lf 123160135155868)) (node (lf 68726792364093) (lf 1098976173398417458) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 981879287706239020) (lf 828753595465138214) (lf 188431)) (node (lf 11806208975238779568160) (lf 963856087936237596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 8265105228598277226574) (lf 15638257831) (lf 15638257831)) (node (lf 9482761497348356702400) (lf 1004423676739420234) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 666609713080860684) (lf 7305658333200028598407)) (node (lf 11068532865973856059404) (lf 98965710602256) (lf 945866977925742652) (lf 11068532865973856059404)) (node (lf 16174932113) (lf 16107044940) (lf 16174932113) (lf 16174932113)) (node (lf 132507192107241) (lf 990896930777956364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784712) (lf 3178861) (lf 801722100888141844) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 15033171992) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120967193) (lf 9298167914032467279916) (lf 8120967193) (lf 8120967193)) (node (lf 16577781975) (lf 129755190755364) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410057) (lf 131952334995480) (lf 120952453414948) (lf 3825410057)) (node (lf 67624059232307) (lf 1117024657037197336) (lf 67624059232307) (lf 67624059232307)) (node (lf 17248821469) (lf 9298023806540972556346) (lf 17248821469) (lf 17248821469)) (node (lf 1153060609606975708) (lf 1062950674377728056) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564815) (lf 927841589735833654) (lf 97861098684458) (lf 1564815)) (node (lf 11953940561512599404548) (lf 9150593952646429409308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803301) (lf 9150666047623862812768) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 1098993765584724050) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 7453115184498247565320) (lf 1138821)) (node (lf 303139) (lf 117660831105100) (lf 1044932977064640562) (lf 303139)) (node (lf 15570878600) (lf 123156980039726) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930661) (lf 122604673859592) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3227975) (lf 747674508521160716) (lf 13624270987)) (node (lf 16174817453) (lf 8043591143241168617488) (lf 1044950569250865220) (lf 16174817453)) (node (lf 8929206034056095482002) (lf 138554572243056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 122605479100436) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 3375485) (lf 8707664924895688933396) (lf 10134659219)) (node (lf 30239992635415) (lf 98961147199512) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 7600896326860307644468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 990896932522786854) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477261) (lf 11678277678) (lf 134148203708452) (lf 33537319477261)) (node (lf 33539064438813) (lf 8264916049926136627228) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 1135012667535753280) (lf 1925283) (lf 1925283)) (node (lf 2056415) (lf 122609103093828) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 990866690986557448) (lf 1409359877)) (node (lf 100617059360903) (lf 1117010368419266646) (lf 101159633649720) (lf 100617059360903)) (node (lf 51132458688581) (lf 105565330604086) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080994218402152620) (lf 666609717040283660) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293082253) (lf 3539279) (lf 8117396131735627300876) (lf 95118293082253)) (node (lf 92487031319405306755432466) (lf 9298140877041540218896) (lf 9003074068540780544074) (lf 92487031319405306755432466)) (node (lf 958485) (lf 6863008545114027376684) (lf 958485) (lf 958485)) (node (lf 8389599349) (lf 1044916484390510612) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516339626131) (lf 819744752043212816) (lf 1062930883168141332) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1135009369000722456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057741) (lf 1008905279020564532) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 129749620613162) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 16107462768) (lf 1099005860212703268) (lf 121506572181645)) (node (lf 95509714830349899516968988) (lf 7896044218846057807900) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443580645) (lf 1117005965339246668) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 909835982755938374) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 945830694041911304) (lf 4764803079)) (node (lf 1417261) (lf 864770297587499024) (lf 8707773031077955321912) (lf 1417261)) (node (lf 13893198023) (lf 12885524544) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 76970377863180) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3473761) (lf 7748542315054057996300) (lf 9731956871)) (node (lf 33538661834789) (lf 1116978477548142616) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951382) (lf 1116987273641558060) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982748852) (lf 6375833636) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429905047) (lf 107213926793240) (lf 9002956945263654748180) (lf 14429905047)) (node (lf 106115288719541) (lf 1117005965339246616) (lf 106115288719541) (lf 106115288719541)) (node (lf 138553499295900) (lf 9150422830154240180278) (lf 138553499295900) (lf 138553499295900)) (node (lf 114852675792889672121417788) (lf 105015708975160) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 1135001675037114412) (lf 1062940778772791334) (lf 1319067)) (node (lf 11806492703664705568800) (lf 1134992876326453276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 9298140911126400680014) (lf 16577781927) (lf 16577781927)) (node (lf 3227907) (lf 1098989372571549770) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188959098322862084) (lf 3309885) (lf 7453151215494289850380) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 9664299024) (lf 1098989367538040892) (lf 25841409253391)) (node (lf 16175079569) (lf 131955220676686) (lf 16175079569) (lf 16175079569)) (node (lf 16175194345) (lf 1062972117002059788) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 3285391) (lf 945837291111481364) (lf 1187983)) (node (lf 93091568025198314593337364) (lf 783720896249823256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961290) (lf 7084360467899201519662) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 134148203995172) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 138551552344088) (lf 828760191729549348) (lf 6107389979)) (node (lf 67623924949035) (lf 98966515908636) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 1135009369000869946) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 12818350140) (lf 1056891) (lf 1056891))) (node (node (lf 4362346525) (lf 1116999922186387510) (lf 1062950674377408554) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 95669054717996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465828) (lf 105013293342740) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293453) (lf 1062970465587028060) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 666607515668217864) (lf 1138823)) (node (lf 1368227) (lf 981897979403911246) (lf 909824986230325298) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 100067638165556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68726792233005) (lf 1004413776705437704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944059559947) (lf 3195211) (lf 828739301008556044) (lf 15944059559947)) (node (lf 131954281660588) (lf 9150422809263519252496) (lf 1062970465587003460) (lf 131954281660588)) (node (lf 679957) (lf 6862972516317008347180) (lf 679957) (lf 679957)) (node (lf 16577896691) (lf 891794096455729172) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 3539325) (lf 7453313349478921994260) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1008905279020367896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 9297996781644673400884) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410180968632) (lf 1062954526560845862) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51131384569869) (lf 12885426211) (lf 120952453627940) (lf 51131384569869)) (node (lf 35738221977629) (lf 6862999529118679597084) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 8265105220901695832128) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 120959097602116) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 8117369107938839773192) (lf 2483134469)) (node (lf 1035927981531652258) (lf 1117012567442522202) (lf 1044936275599523896) (lf 1035927981531652258)) (node (lf 51132458688525) (lf 131953610063926) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 122604942032908) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 3359063) (lf 76970377838604) (lf 774698310208405636)) (node (lf 102816485367955) (lf 774704900767711256) (lf 102816485367955) (lf 102816485367955)) (node (lf 7852302357) (lf 8043618180232095678508) (lf 7852302357) (lf 7852302357)) (node (lf 139104933028083) (lf 1062972117538930708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 98966516703378) (lf 927831143100301328) (lf 990873288056537108) (lf 98966516703378)) (node (lf 35737953558581) (lf 981890277923356696) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 8043708256622689763380) (lf 6241755165) (lf 6241755165)) (node (lf 16846119099) (lf 1004403883919212594) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084556) (lf 810742495423397932) (lf 891803990382428198) (lf 990879889489084556)) (node (lf 516151) (lf 9297996768450533867548) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1008926169741606988) (lf 7986815079) (lf 7986815079)) (node (lf 17249050849) (lf 1004423676470984774) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 909801896486141960) (lf 10134560903)) (node (lf 33538124898317) (lf 85771570872336) (lf 8707908139066776682552) (lf 33538124898317)) (node (lf 13893165199) (lf 123158187999296) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 891789698409218060) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3162467) (lf 9002920912068589207564) (lf 11745222791)) (node (lf 64324987412517) (lf 12080021528) (lf 64324987412517) (lf 64324987412517)) (node (lf 991319) (lf 9150512896649229615148) (lf 991319) (lf 991319)) (node (lf 7986896983) (lf 14965833764) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301641) (lf 10939367448) (lf 9003056024455457079316) (lf 31337759301641)) (node (lf 105565532897460) (lf 1117010363385823256) (lf 105565532897460) (lf 105565532897460)) (node (lf 778327) (lf 1008906378532192310) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 122607895085112) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826977) (lf 98961147199523) (lf 1044926379994939430) (lf 1826977)) (node (lf 565315) (lf 8855364982673246896156) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 8265123247394833252438) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326211) (lf 990907373118521426) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9731907719) (lf 3440961) (lf 76968632811532) (lf 9731907719)) (node (lf 11745419407) (lf 131951059927056) (lf 1062977062656868412) (lf 11745419407)) (node (lf 7718264915) (lf 123159664394326) (lf 7718264915) (lf 7718264915)) (node (lf 17248952557) (lf 81370236092436) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 3457393) (lf 7748380189865518874644) (lf 10805715085)) (node (lf 134702322573461) (lf 94563100622872) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439179) (lf 9150449847353957941294) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 860288695038050342) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 819744752848519196) (lf 1098976173398310948) (lf 12550643867)) (node (lf 104466155454618) (lf 10469605404) (lf 104466155454618) (lf 104466155454618)) (node (lf 106994141370981130044981282) (lf 8855401027962940342330) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 111057050353724) (lf 1007727) (lf 1007727))) (node (node (lf 6509830169) (lf 927843788759089210) (lf 129749620326442) (lf 6509830169)) (node (lf 15503843527) (lf 105564659515436) (lf 15503843527) (lf 15503843527)) (node (lf 7449960491) (lf 860268901815189512) (lf 7449960491) (lf 7449960491)) (node (lf 3457297) (lf 1099005865245966440) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 1099008066416705644) (lf 286725)) (node (lf 12953329821) (lf 1135009371618508858) (lf 1062970465587003434) (lf 12953329821)) (node (lf 118211393151111) (lf 131952938975276) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 1004400582565707784) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3178821) (lf 990868890009763852) (lf 5033271307)) (node (lf 12953444525) (lf 9150359758868735950864) (lf 1098987168514752580) (lf 12953444525)) (node (lf 133605361377491) (lf 131956025983066) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105585) (lf 122605478952980) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 3277173) (lf 909808493555695636) (lf 1204243)) (node (lf 134152768102548) (lf 1116987273641295896) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003407855819) (lf 819754093328646196) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554745) (lf 122606687125542) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 1062950674377408548) (lf 14698111115)) (node (lf 35738222026805) (lf 131951865233436) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876131) (lf 9298167921729048674362) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 129757338239036) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3260709) (lf 74769609555976) (lf 1335435)) (node (lf 10773348927598900822020) (lf 1135020366734786638) (lf 1098976173398458418) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 117659824472116) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057873069) (lf 990866691188293640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42334217805837) (lf 3375437) (lf 1062926485121482764) (lf 42334217805837)) (node (lf 1466419) (lf 1008885487811264528) (lf 8707773038774536716358) (lf 1466419)) (node (lf 5570600981) (lf 810742496027377708) (lf 5570600981) (lf 5570600981)) (node (lf 16577880243) (lf 945860935041040404) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 9002839851673342902292) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 864791188308672536) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 8265006135112823734324) (lf 6241869853) (lf 6241869853)) (node (lf 8389615675) (lf 105015708942378) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 622659) (lf 990902974870536228) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 8264952078723155656732) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852630117) (lf 9150593972437638709312) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 127558314950724) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 7453313342881852227592) (lf 9463472261)) (node (lf 32438747488267) (lf 1117024662070427760) (lf 945857082321043512) (lf 32438747488267)) (node (lf 59929625468941) (lf 113262180548666) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 860285394758287372) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3359067) (lf 1098955282677465100) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 864776894657298456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038389123694614) (lf 8043645201829859950636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641205941) (lf 12818137124) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1677910035) (lf 1134996725959720976) (lf 7748542319452104507412) (lf 1677910035)) (node (lf 66524279136281) (lf 113254932774936) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 8265105214304626065460) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 122607492431922) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 778273) (lf 94568939356204) (lf 7453286337776762372134) (lf 778273)) (node (lf 1564847) (lf 9150449837458353291292) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 1117024657037197388) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 1004418179181199434) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 8117477194329896861704) (lf 11208417415)) (node (lf 59926403915789) (lf 9150287701274697891856) (lf 129749620391996) (lf 59926403915789)) (node (lf 1695889) (lf 14362001484) (lf 1695889) (lf 1695889)) (node (lf 1657395039200723052) (lf 945860934504169484) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 18143082815497) (lf 3211625) (lf 8707908114877520871436) (lf 18143082815497)) (node (lf 31339638464533) (lf 13825064984) (lf 31339638464533) (lf 31339638464533)) (node (lf 991329) (lf 9298140892434703007788) (lf 991329) (lf 991329)) (node (lf 16712130743) (lf 120952655151140) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893641) (lf 119859854393368) (lf 101158828195876) (lf 1677893641)) (node (lf 136352328261812) (lf 1080987063388209176) (lf 136352328261812) (lf 136352328261812)) (node (lf 1827023) (lf 8265006138411358617658) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 990896933730746424) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237135) (lf 837769597188259894) (lf 7748542329347709157414) (lf 1237135)) (node (lf 1663171) (lf 8265123215508996046876) (lf 1663171) (lf 1663171)) (node (lf 1621361844068098148) (lf 8855446081551400173658) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3211529) (lf 1062964968028889170) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 6789032397843495747592) (lf 155659)) (node (lf 15101075617) (lf 1008911880586788928) (lf 97861098766386) (lf 15101075617)) (node (lf 1630345) (lf 105564793733166) (lf 1630345) (lf 1630345)) (node (lf 1941613) (lf 122604673794056) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3342661) (lf 6567788564747913576460) (lf 9597722763)) (node (lf 16174817455) (lf 810727102864588816) (lf 1062960569982206020) (lf 16174817455)) (node (lf 981902380672499858) (lf 136354475212896) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 1004403881905946644) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570256915) (lf 3539321) (lf 801722101559345172) (lf 5570256915)) (node (lf 31339772698647) (lf 819754091852234776) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 9297978767246163886132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 945860936248999974) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025429) (lf 1116999920441557020) (lf 120952453562404) (lf 33537051025429)) (node (lf 33539064504365) (lf 6862963500321660567580) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892515) (lf 1008911876090331200) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 122608834625604) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 1062924286098178056) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1008923977362178134) (lf 9003001997752602951730) (lf 56628540203047)) (node (lf 981897982089117834) (lf 136351522422836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104127590573) (lf 1098953083654496264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321394720907) (lf 3440975) (lf 828739301277106188) (lf 86321394720907)) (node (lf 92484965266054652776169490) (lf 8265105194513416765456) (lf 8560280153176907939914) (lf 92484965266054652776169490)) (node (lf 761877) (lf 8264952087519248678956) (lf 761877) (lf 761877)) (node (lf 9224480056519836713138) (lf 990873288258060308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556974613) (lf 734172510832263184) (lf 945837291111677972) (lf 3556974613)) (node (lf 135801968320663) (lf 981886979388424216) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 927840484519936052) (lf 6510321741) (lf 6510321741)) (node (lf 16980599019) (lf 14965833770) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 15033172003) (lf 1062970465587003428) (lf 88521223348365)) (node (lf 95507501207548606221221916) (lf 7084369465202851627036) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852564517) (lf 963883575726948428) (lf 7852564517) (lf 7852564517)) (node (lf 8658034785) (lf 134153237332036) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3522863) (lf 74771354583048) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 9663873040) (lf 1098979471933341752) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 131953878499386) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 105012756185100) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239495) (lf 3375457) (lf 1044912086343778316) (lf 3154239495)) (node (lf 31339638579237) (lf 981870486713761816) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 963864884029259820) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863540) (lf 105015708942372) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429642899) (lf 1335320) (lf 9002920916466635718676) (lf 14429642899)) (node (lf 66524816023577) (lf 138546787221528) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 9298167918430513791028) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419804) (lf 1098983324385181746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 516111) (lf 1008900885470511148) (lf 7748461264554416341030) (lf 516111)) (node (lf 11806492703664705601592) (lf 981870486714155036) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 9150548944137946316878) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 1044946177043005514) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3178813) (lf 6789068428839538032652) (lf 1122313)) (node (lf 15906218125) (lf 100065222246416) (lf 990902974870536252) (lf 15906218125)) (node (lf 1974497) (lf 16643981388) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 990868890211549196) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 3244397) (lf 828743699055018004) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 16107044888) (lf 64325524299813) (lf 64325524299813)) (node (lf 1549304248956272664) (lf 9150666019036560490540) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16577781943) (lf 129749620613156) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 131954482479128) (lf 127550328487972) (lf 3959660571)) (node (lf 33539064422427) (lf 1135043453861691416) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101304993) (lf 927843783054819386) (lf 15101304993) (lf 15101304993)) (node (lf 1153060609606910172) (lf 1098983324787834936) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8191210140627507527822) (lf 1008906383028650038) (lf 1098976173398310954) (lf 8191210140627507527822)) (node (lf 1630279) (lf 9298167905236374257692) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 9298240000213807661152) (lf 16175145189) (lf 16175145189)) (node (lf 3326217) (lf 1099000918718709842) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 8707493781512778776584) (lf 1204357)) (node (lf 319523) (lf 123156241842252) (lf 1062947375842558002) (lf 319523)) (node (lf 1663051) (lf 131953073193006) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 1004411577682149384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3293511) (lf 7305658327697637818380) (lf 13624369291)) (node (lf 16174653585) (lf 9297969740255699828752) (lf 1062964968028782660) (lf 16174653585)) (node (lf 761939) (lf 138555109113976) (lf 761939) (lf 761939)) (node (lf 8255332403) (lf 105013293121556) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 3391869) (lf 9002812830075578630164) (lf 10403094675)) (node (lf 65424633258023) (lf 927840484519739416) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 7896044232040197341236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 990883183862710310) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537050976269) (lf 12080930868) (lf 108856349327396) (lf 33537050976269)) (node (lf 68723570860077) (lf 9150359765465805717532) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 8265069192104676802624) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 115461539381316) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 1062924286098227208) (lf 2483101701)) (node (lf 127005875364007) (lf 1135024766928781398) (lf 909828284765143096) (lf 127005875364007)) (node (lf 59928551710789) (lf 12214435894) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399415980) (lf 1004384090159480844) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95118293049477) (lf 3195219) (lf 8560117989505461846028) (lf 95118293049477)) (node (lf 102816619602099) (lf 9150593946049359642640) (lf 9003002015344788996178) (lf 102816619602099)) (node (lf 7852499013) (lf 7084369473998944649260) (lf 7852499013) (lf 7852499013)) (node (lf 8121131061) (lf 1044957719029415956) (lf 8121131061) (lf 8121131061))) (node (node (lf 99516339626117) (lf 837759150552727568) (lf 1098959680723976212) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 105558217064472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555702301) (lf 1080962874132234292) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 129757338239018) (lf 16846315707) (lf 16846315707))) (node (node (lf 720662262378037388) (lf 16644333688) (lf 1099008059235991588) (lf 720662262378037388)) (node (lf 1564735) (lf 8043618171436002656284) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1135020364117164108) (lf 16443613413) (lf 16443613413)) (node (lf 8657838145) (lf 945864779774967878) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3326259) (lf 990866690986704904) (lf 4764852231)) (node (lf 33538124898341) (lf 963849490866044944) (lf 8117513249515194957880) (lf 33538124898341)) (node (lf 16040714443) (lf 113262583201856) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 105012756250636) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3490145) (lf 8117477196528920117260) (lf 11745239183)) (node (lf 33538661834773) (lf 1134992876326060056) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553853078) (lf 7896134299634698403884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 14965768228) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 100066497314840) (lf 8707854076080038838292) (lf 963870385950048390)) (node (lf 136901614297269) (lf 1135020364117164056) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 9297996782744185028662) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 122607895019576) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319063) (lf 819754099167117364) (lf 1098969576328626214) (lf 1319063)) (node (lf 12953526433) (lf 7896134290838605381660) (lf 12953526433) (lf 12953526433)) (node (lf 15503777959) (lf 8855446074954330406990) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 1098989367538212938) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 8117234002149041668108) (lf 1188963496369373188)) (node (lf 61026049810471) (lf 117657408552976) (lf 1044950569250865212) (lf 61026049810471)) (node (lf 131956429406352) (lf 136353267253326) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974511) (lf 1098983321835044876) (lf 1974511) (lf 1974511))) (node (node (lf 9731940489) (lf 3375473) (lf 1062930883167944724) (lf 9731940489)) (node (lf 93091568025198314593222676) (lf 810742494416699416) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961242) (lf 810743595539005486) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393833) (lf 134155384815652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85232590957988797898440714) (lf 10940022812) (lf 97860561813540) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 100066027552796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 8265069188806141919290) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 6375899196) (lf 1056879) (lf 1056879))) (node (node (lf 6509830173) (lf 1135007172595253302) (lf 4563894314) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 98967589650476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 12818571332) (lf 1925227) (lf 1925227)) (node (lf 3326221) (lf 1098999268176199772) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 666607516205088776) (lf 1204359)) (node (lf 1466531) (lf 1080977171206242382) (lf 945853783786160178) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 102266661453876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630630956) (lf 945860934235734024) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 15944059559941) (lf 3244363) (lf 76969840820236) (lf 15944059559941)) (node (lf 131953073684624) (lf 8265006115321614434320) (lf 1098999263142838340) (lf 131953073684624)) (node (lf 6241804357) (lf 7084333445201925619756) (lf 6241804357) (lf 6241804357)) (node (lf 16846332147) (lf 1004411578487455764) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 3359103) (lf 7748461254658811691028) (lf 14161207443)) (node (lf 101717107957927) (lf 1080962874132037656) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 864790089602433076) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 1062972118746890278) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 12886237248) (lf 127550328700964) (lf 85837127537679366701088780)) (node (lf 68723839311925) (lf 7084360458003596869660) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 9150548936441364922432) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 120952655151172) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 8707664918298619166728) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1135026965952036954) (lf 1062950674377441336) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 136351656640566) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 747674510333100044) (lf 7584211051) (lf 7584211051))) (node (node (lf 774704907479523466) (lf 3424599) (lf 909804095509331980) (lf 774704907479523466)) (node (lf 133603213615283) (lf 783712100156669976) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544308438262308438036) (lf 8264979109117012951084) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 136905641320629) (lf 1098983322371915796) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966046916740) (lf 963877532305375248) (lf 1044916484390289428) (lf 98966046916740)) (node (lf 31339772813337) (lf 1008911876090232856) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 8265069185507607035956) (lf 8389369885) (lf 8389369885)) (node (lf 9298289549712696230074) (lf 122607492366386) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990878240020267148) (lf 819749701120606252) (lf 909818389160345638) (lf 990878240020267148)) (node (lf 516143) (lf 864776895462899740) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1135026961187029068) (lf 7047274567) (lf 7047274567)) (node (lf 17249050817) (lf 1062972120894373958) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 945830694041976840) (lf 11208302727)) (node (lf 59927477723179) (lf 6641530507245635469328) (lf 111055641018428) (lf 59927477723179)) (node (lf 16040714383) (lf 131954281152576) (lf 16040714383) (lf 16040714383)) (node (lf 62129856946281) (lf 1004411577950584844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3195235) (lf 8707809035685718540300) (lf 13892706439)) (node (lf 64324987412501) (lf 12214255640) (lf 64324987412501) (lf 64324987412501)) (node (lf 712729) (lf 8265105209906579554348) (lf 712729) (lf 712729)) (node (lf 7986798647) (lf 122608834625572) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910025) (lf 13086851096) (lf 9003074038853966594068) (lf 1677910025)) (node (lf 1116998273120780468) (lf 1135024762163740696) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778319) (lf 864793388137316410) (lf 778319) (lf 778319)) (node (lf 139105067180253) (lf 909828286174543928) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 98961147322420) (lf 1062940778772856870) (lf 1269911)) (node (lf 581699) (lf 9150512887853136592924) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 8855446079352376918102) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 1004423677276291154) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79174032212100) (lf 3473729) (lf 828739301008506892) (lf 79174032212100)) (node (lf 16040452263) (lf 136349106503696) (lf 1099005860212703292) (lf 16040452263)) (node (lf 6107586579) (lf 131955757547606) (lf 6107586579) (lf 6107586579)) (node (lf 17248952557) (lf 122605478903828) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187981) (lf 3482023) (lf 9002758786880050085908) (lf 1187981)) (node (lf 134702591025301) (lf 927836086473162776) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139091) (lf 1008901980485681198) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121131065) (lf 105014501015590) (lf 8121131065) (lf 8121131065))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 101159096746020) (lf 14698127515)) (node (lf 137451705688242) (lf 113260167282716) (lf 137451705688242) (lf 137451705688242)) (node (lf 1892581) (lf 8265123232001670463546) (lf 1892581) (lf 1892581)) (node (lf 1007711) (lf 122609640030268) (lf 1007711) (lf 1007711))) (node (node (lf 4362346513) (lf 981886984287633466) (lf 127550328700970) (lf 4362346513)) (node (lf 13893165191) (lf 11543347244) (lf 13893165191) (lf 13893165191)) (node (lf 8255266859) (lf 666607518017028104) (lf 8255266859) (lf 8255266859)) (node (lf 3490065) (lf 1099005860212703327) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p35225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c1442350db819609ea2e1c5c30d260c5c2be82330fbe238a1c1c3c30705435e1e18733070543360be81bca193168c2f14d2b8cae194c2cd4d0d843202141284d05882a116c2054b2196423414866843721c934165908d05086a4342682c43b1643436c86b844121912c3e818816722010d061a08b0f164234141a78d0c96430d0c1a38d2a961f0d045908b0f068a2c4a9c1c7910f0e1c6a9c0c7a70ea50e161e1869f0d460e12975c3e10c024bac9bf529d887a10e494e537f84320234128488d919a2232404c8cd10114df62c085830e7d2c9e2eb8b26a6f716cc2e680c2a6f31e5c3c98791046e0ce40f38284a6ef0f043e5820f07b54dd63df876ea6e719141df80cb04f14dc648b891911f10f4e3d483b904060e8c1e9536f8f560f429b6c5590f6615aa3b8c0b501621dc4031802ea6d70864347836b0562214c12653698b4e1d2c31153678b5617ec10c8085261e093c9b2d2fd10414d8e06187b90f454d861f285670aca102a9afc7090e221e8a9aec08d049d21464888850a6b74d6c30c861b1b894d6e669861719d94d669ac85af0b564a929acd1a10b4e468a9abc59b0d7a18c29aac12509290c6e1de831aa6a71f9c444532387724c8a9a8c03907d94d3e1f2806501c2102a11fc21d00d609fc11f534d863e2c9a9a5c093085d4d260bf817b085d4d1e43c93459242211a9a1c5590ad6067c9a0c8d1267f2464407533da60a22aa061c72f0e5a166a05fc0bf002a030a99dc21d047d4ce60498430964f087459353378c1610c421680270e6a166a99ac3c107b54cce2da870f0be94cc60e480eaa65f1cc42a3876ea65b05c427c532b812610ca994c54700114c9e2d986070c694c962ac8203264615ac44088d791b2235a991c20307a94c86395817506ed4c7e35681250589070634e859b0dc61b420dfc1bf03aa070298ec5a5044d4c6e2e2805907ed4c66112931780ea4c5641187e792261f9a989c2ef04ca08a238ec27301ca0a7a38cc71d0f121c62988c8ef10494c3e10a803d04ce08a297fc04725fd4c3610a82ef04ae08a2985c10300fd4c2607c807ea60f02e40d481af03dd4bfe07c80bca5f30fb4311888b11df242447752f38cba0a7a41ad2f310694bde37881550669226e44d92f39222221a978c89b12222082976c1b502754ba62d782f304514b9e378815509a9201e41388f5100d4b8644d89110fe14b06382870b0f45050e3988512827b050c00b813c912717341928067048120ce3b98138905f1cec1bf4773822e04540f74007818a039400392e7007200dc01a80311dba3b6487991a104de1a0406180bd0c6e06a40d781b5003a009c0f7919d0ee618d42c486050c0620bc3b087a310660cbc1204833807200dc76c8285053d20be34086350c0a18dc3b687bf05491dce01c80370b6e12b48d14007a5e6032c06680e5018a4b9c3b980068fa7159c32c84608ee700e401b803521e63b6476e8031106609548b592f9106e1f4c417889325fe4bdc8b1919707ca4bc43b8c1a9035e02c40f78115258100263b887870ee5001e4198255006e00e48b592f9106e1f4c449919f006a43cc76c8edd00620024000800722c608742e6840d232e0fcc261919b07d2046c960801d0162024c11f92e116fd4b0610e80bb005e06a49604007807200dc00352e184fe1182960c1af2581001e00392e0a5b3087c17e92d8906700e401b803521e600c406180bd036a024c8ce918b22d6466421d825f25f24ba4004800325d91f7e3ef8832800f002400380010b8a08c41fa8831112f233444b5305924223da981c9111135224697788368fa31f444485301823204fa97fc0070002170411852fd922220d297dc25f23151f6e44b85e30fb623a244ed2ef11394be600380030bf6093a97bc009000216fc1fa48e78fa6239a97ac11b02754bce01b803901ca4b9c01a90f3031a00c4978c0bb10ab009409d47d78fae2152977c7d311254bb62fc841ea5d7107c974c8a310794b9e01c80370066420a972c7a70cd14b8e489882ea5c310348cb52df82320502451c7db11454b764178913106d20b6488882c90c320b4488886090a7214c41cc909107135960778d5b91aa1ff647f87fc8c77053c0a9802e8c6f18ec2c08636829b05440a6802e96531cc40bf8512964f01ac12041cf839e072439383790eaa219c49089148fc70ee41e947e18c8a1ecc2ad80cb040215ac46788d50fc61f8446387fd11fa13e4075843f0ccd1b5617c811905891b3e36a85830d9d0d065948d5b069a0d045934d5b9652356c19f8b4296530d2c19e834916512d7627484e709b62d72663ccc707360e1c65e851b197d331e6b2838f198e146c6644d659ace146c6b252db892e12ac92352d982321a8c16252d783ae077c0de52d5a5aa492421c9252a5ab10f42219244a5a705ec0bf8432a5a34b4492a844524894b4621f843924994b3e222925ea59b1e3c3c692c7835606c40f752c583b207840de4225842a08928bad175258e4b12965d0a921020b7486352c7a58e46541679218a5931e3c3c38382a2eb45d417282cd05c245f2963c2d305d245da962d2c522eb4b1c16c82ef22e94b1e8c482d524194b168bf920905ba4902961c0632583019c0f752bf8096050295ec49909564542804d2bd201200cc01b906ca0134af480c803d20114af601a803b0082402a95dc20307a1) (ReplayFast.packedGroup 6 0x68a9d0c7b727414fae0668450a7d323d433453e782de068a9f2c1a3268215aa9f1c7310a294f864418902a7bf15ac9eec8d712014f6e45587f8a7b317349c8535181da4d4433453d78ffa20429eac75527a7238c46853cda7a2356c07653bf883213d29d0c7e3273322049c5c8d70ad5359610080a51aca15aa9bdc05b00ba07ba9b7c7d910314dae2d985f4a6634cc40d153679aca4f429aec1d311b94d5e075866726a320044815343808e02e499bc01d00fd4cb62d993a6a64b0fec26b531d8e4a23f298cc0cd01d921b643688daa627049435682c6a61b004c00f8140a60f1d4c2d387548ee3012c3b852f9878e4efa975c04b260d4ba61f3938aa57708649cc529d8b6e4d5a86dc3dd25f11f8628e87e0987f08749e645c3842e170a493c1f72685249616c936a924700dc98c4921a76e4e8248fc3b92649246621f929c922f02349754913877e436a488d3ab187d243610e937a92130ee49b7490784ce4d9a482c3dd26a123fe300935c91fb156c99648d980824ba2466c5af2619232e10a931c855f0f9c99b421b84360aba110c21504410f561dc83d484f30efc13c424d84320932128c21904a1094e10c8252849f0864127442387c2108a2b5c5590ad50fc61ef83f087ef0f7c1fb431d877a0c72119c217046508c610b823084f70efc13d441f87c2107a113c215044d088e10a8222849708641254229842a08a215ac21b05690ac610d82b0910b0ee495d43d187720f421e7c3b9079d0f361dc83cc87db0f741f643f387be0fca1fac3df07e90fe61ef83f8890b0f8c24244f98ab613e2228c55f08a113d62ad84f49017221440547dd910a1f72441c885110521b6442886c90b7221442d484f910a213a400c8851001074e46c81d29027236440948b391b222ca43bc8d911951ffe46c87fe802321dc008482b90ee20aa3fbc8770fed1fbe43b87ee90af21dc42b47d9919a1f623fac8cd0fe923d647f88fc916323fc458484b91fe212a422c8ff10891a6e486869a8227243408948bb921a22ea42cc90d10b122fe48688be91c7246448b48c992322322454c9191151210e48c8842903f248440f48039242200a463c921118d22f649088bc9157248445548679242219a42ec92110b905de47a817691c323d448348c391ea230a439c8f510e5219647a8864913f242444f4871921221c23f9c9090fe5218e4898862903b244440e47cf92221f3a3c2c9230f09237e493878491bb24943c2481f923e1e1234dc9050d3515f646f857c903b23742be481b91c615f240cc8e10af9074e40e81d2902f206c0e9480b903e074a402c81903a5200e40b81d282ef202c0bb41139006044a3eec805022500463ee80108fb31f6400847d58faa00423e7c7cf0021203e0fb85590ad6234448c880f02de068448b87270ea6233c490886705be0dda1ddc2150b4e4c4a1bbc3bb06ed0de61dd837889f7156c27d44f78ab613da263c55d098d114e2af8452883b0f8420e442187c2108220dc3e108354af625992bca787158c9e14b5987862d620a1c56302850f6e1e083daa72308749c8538787864e1a9cbc3e9272d4d362eb934ca7a308049b653238f6e4c8a9bfc60126fd4d261f39348a6970f9c9a553558d5a4d52995c3e726554c3e2d5930ea6430eec990533987ce4ce298dc3df263520be1e1882e9653151c5944285878e0a12230c56708c1143e2b1850e885f0f9c217442d87ce10b236ac21f0da90cce1e28332866f0f1419b4339878a0ce2246c3e909190dfe1e1837e86fb0f0c1be4241843a090211ec21d0479090e10e82428583087c16042c5843e0b1224ac3e90929123e1f4848e8477087411d44d98aca136226bc56509ad13562b284d486630f141984335878a0cd2164c21f05910b0e10f82c2858f087c163440b87ca102a218c3e7086110ce1f3843289270fa424944d18aca1342269c56509a515c62b085708a2f158c28b45138ac6144a288c5630a2114562b18514a5a70f9c96953bd87ca4ef29c7c3e9271d4b9e2b292e6a63f087c98f52f7878a4bda449c21d11254f3e024939302714f3659382410b9a105211fc5d7047d4f2e28081ee90bf243442f53c982fa06da9e3c1b702fe152a9e2c6250c56166a9e1c18702854f0602f806b08294efe3d1828303dd4ef603585d708154eee10f87330e5a0b229dcc0dd01b200ba964c18525914ede24d84b5096244ea9dac7310a8e1db2248c3e909214ece0fa838b276305bc0d053af89524a4a9d6c1f711b6068440ac88510292d66399837e8c9713ac27384dd16b1192632586490b35242e486890aa7574eac571834515bd4eae1a7834718694ea605a81bea74f17342fa53a580be4e8e024807ea1bb10dc22290dca743450c24e9298a73f456494f84a7256d33063c487910ed112463568490987f30fc5784b9799822f1c5dd8389172d4e762b286ed0802135a248c12509214e6e9cd8bed0a5e2f4a9cdc5330a7a370a9c5c41508aa102a660d38b19960e2c660438187860e029ccc5fb010a15f412788e3107f21dc41f4c3f98c20d0c61f53978236124a9cac04902764e4e00f807ea723017c120538f8ac61594246538d8baa17443d142b384360aca9c5c395074235aa9c4c3e9023612429c3c73307010f6e3df83daa70b0fa424848e991d21fb646687eca58f1e743cd92c6a60b08742e6823c908f)) (q (ReplayFast.packedGroup 6 0x54ce27e848ca9cb3c84a728414a9e71e3c3ce871a983b53cc60e553180aa01daa97c04102ca5362366c5910d9954b6009801f027d54061e183c51f5e54047a1552b810a02aaa94c829111a0fb2a93c0ff05455256a4a85e2aa4b17ec40e5523878a0f0448855218c02107aa8fc5a52892232aa8dd31500ed545e98a82249ffb157c06881d29ed71f644144f21878a0f1c78ec5d700d6090a78dcf1b0e021bfc7fe4f1b9ed61bec7b74f15878a0f1c9824f0f8be61c4a781c60726553a067408f029e17007405d4efb878e0f04340826f01fe0a82740ce8109563c52761d47303413a067818ec32a2e3a040f4879d09ae12642588f0f28ce3c8277cc16d00ed3b0e761840d1e353b0e7618f0f09323c0a761cec30b4a176c77c95171d023bec165878f0f3a546c7818045045220a444683ed09623c8417f86a10e364e5c36584fd0ece3c2c21b8f1caa3b16fc1f8551baa2e3a0476185a51df23bec1658583272e13f47858f03008a08a4414888d1d8601142d283ed096210dc79085b71e39546627e932a884302343008420aa2f12cc7815515810e02b2a89c70f06c9544633d86369dff209c47086ba9df33be477f550f8d421b2aa86c3c3078a542e09286ad059154263038630aa0f53b4055550580060014128885305693be676182571df1540e1e383c129ed32e666583431971540635182c2a9ff0e2c68e54fd810a02b2a7dc36b0bf63432a76c7f3104953ae0da92bea9d32e7c5ce838d1755539e2df805507ed3bf62df90c89df70f1477e94e91df6539c60e54e99d860f141e094e91dfa0f1460e435fa9da0d7a77ec3c507820d74a7583c129e63bf2a7cc3c70782040ca7bc685054553d63509396a9e72b741a18c20a9e30f14a77c3c106b953b63c783c50f3a0f041ae8714a9d30b3ca7454eba9ce3bec76182d51dfd53a61ae8efca9cf0f0c1e282c3294a1a8c7408f2105e63b0aa72c3c5078e538e02f823aa9c31914333485d90ba21e2a0ac7b503fe5052a6fd42504491a9e35586a68eab1c9c3aa41a3814607cc0d154dd81a25142a6dc2050379536603b9315044d535e0c4873d0a2503563e1871681a7034c06a802ea9ab1f0ca6654d3a7de0f52a68c16f0e4e0ddaa67c6ef067153361048570a81b1504a0654cb95e6186457753d3a7a61d62a06c399281953260a6802f05720cd2a63c6430ccd531636d83470e0533a6a62935b19d153169ad8def0c3a3702a61c15509b1530639293d4a56305e40db528b9642246494584452561047e091811f03dd33c630d861719e12d3e5a785350a722b225a7cb4f0a6e2b5aa5fc1fb073e1eac1a483d0a85b1eac3928529285952f61e1817d03dd4fb60be8382908b0b2ca5291749083080c9f6426d848a0e241368841108a4d1443f82790eee1f8aa5dc17d270d52e635186d0a96f07841c154b583e61e9c051946ca8c7207ca31533183e61ffc4099330a86703340f994331ab7356c075546f8f660804a374817902e03aaa59c5b70d9952c60298232a95f07dca1954ad8e4a1d52a4dd49b034152ae3c886eb0de24e2428954a991622352a53c2a92641216e42d891ca94b046416054a382aa135a9fac53127e9340606680cb1a01073e12281cea7ab1ea49ea54a187d20f9c288549f82fa06eaa4ec80b11694f5e07693d70341526e409886aa81b05bc393940d03454fd630c93f4a93320543a9480f8a72203aa4bc17109ed5256473857ca92705cc1bb54918fee223aa47c25100a652363ec883ca89f0f0ca27548b80924dec01754898092521e9bd807ea90b05fc2a281bca90716042c886d0a903190c06693dba7b61142a3fc5b50da151f6096819ea8f721dc27c5479a7de4c8aa3bc27d066d51d63f181a328e7204c4405471819a03aaa37c643019a4d5aa36c617287950c60b79430a8d705e40bd802ea8630e64a18546982fe06f2a33c6a1271151960f783290509205e3fe8816915b2324456546391ee199aa30c17d21ad512e32280cb119e23549a287fd11ea4dcca2580ea8fc305d439587e0a8bf1e243c8876e91e71fdc479545d8f560e8ca14545b8f7a1ccc3b754598f560e34a0a5457823604faa2ac6e90f45514e20c94518c8e1142a27c73707021a9e35387a2a89b191c13c544b84c2199aa24c5e3288f239c4115445807e02b2a21c73b0705510639885430edd50fe1d690c4a87b032c3229356a87705bc1c581a2a80b0e94a0253dba7b603aaa1cc0cb01d550de11a8337286b1e6414254338a721ea42b5541f874a507aa18c72706f150be3d5942d8fc61d54a15c8e310f550a60ff80a528294e8610193a0a8231ed4a08542783925052a12c82b111d508e395841909f150860a68336a83f07d429c93a0a83b1cf428b541b84560c729a0c1f701424f449a088d503921ff407553eb8c864faaa0cc0cb2829505e02580baa82b1f8c9f780eaa8271914a08d3f7281f4f84333540d8eaa205640a891ca817068c9eb80eaa813017c99d53d5a7aa15aaa03c5cd267550163d587e2a80705fc28a54018c8611429ffc72509f14ff69888622a68307dc9a053f58f4e4fd49e841cf8e4e1d540e78915268a09e29fdc1890e7a14529fcc12d034119ae3cc84d68ccb19ac3bb8664a7ef07d49f953f591a2235447188f527e14fce3da87e2a7e31d543be8666a7df1ffc44053ed8f6e1f8a9a0d3d12682) (q (ReplayFast.packedGroup 6 0x3ff639e818907053e761d2839916553e463e0871a9df7168c776c7010bc53b9602c82309dc317347304ecb84b240da763c2ef04c608a275cc7310a1d3ab641082249d4f16941124ea18d0218d2748c60708613a26a23822481070f8c08780830f9d3a162a5817f0aa939ee0bf8516883f021c2fc841e9cdb16fc02a83f49ccf17ec1308d0c9cc30c7c1204e4f8e661daa723c5c12961390e2df85e2883f10fc20f4e33888a0fb26fac7910f12355e364876a997b1bc4a6149c3808a08a2438c229076621c441247d7807a00dc809474782220b5415a8747045115de3eb85770446208497e885113851f5e15895050fae209c1104cb580820dac084825110764bf43eb8821056a15dc1144c9d85fa52e25dbc025018105de723817705aa393a0bbce4f02ee01142d8822910424bf4721836b26fe398425584991cda399c592c6a1153313f49cb49c38562086c2bd800f04a1206e01280bc8e8f2144410474383ea51d234bc0ff017d04360868f7509663a42349cffd11b913ee3b381938b6e1b4a086c10d1cae12cc719417784ae390a086c14100e605dc08680731e860b541e18d551e55043674b80411e860b546fb8301060a13ec34b8fa90b56099411388211052209c41292fd10a220244778f2b10e60cec0848e81076e0dac2fd8193056a086c12682510e8e1d0c349831504ee09d404588dd1cf6074c0f8810c8d2f04240208e81042e0f0c1e283c71e56095c1b5826f1532270c65a8c9d1f2208b4046948d26fd13ee74b83c303b6078c3a084fb1f521d9c7958f9d0376095c1b5819b04de2e3a27dc04105aa37dc2d58265044e2084413882525fa214443988ef03263caa1eec16700ed064e0848e81076e0dac2fd824d04a20ad41d883b30436187c13b827501161a4c34b87b503260c549ae4177964a355c02285b10596089c41288ef104e21cc410885125fa20ac259817704ae3a120bbce8506d605dc126824b0af608be00782b482ef0dac1ee8efb1d7217ec0bb8251001e086a0bbce81045e0c5c18a827504ee0dac6fa8217076e17ec128881b01161a5c0bb861f07620ecc3da81f526b905de1b5817709f60eba54cc26f0b6e181c31c44fb8f563a041178317062a09d413b836b26fe3a846fa821707860edc2fd874d0e86094440d8ead11ba022c34c887703a63a9c27d81ff09fa2edc65e80b5153105de1e183c12ab104361b58873075e07ec3d583d5110221e40e9881f021a022c39281769cf70b2c1e183c12ab204ca592cb251aaf12cc7444b25964a12cc7424d53871a3292592c2d507863552487c883121d050676c8141096639ea0a0c0731db238e45928d53009612642558ee11dca046c0da81409aab0dac60f4d539d9e12cc73d82ff1de6012c25284b71dc23b9408d92ec90eb225c43a4d038f620f525d6c4fd085d2c9671c8b251d963a04185833b07860f141e08ed31a060c04763836b1aa6355c5d683a3036a32d4772826f0e9a3bb2592cb251d963a04185833b1da63554681c2cd1d020c2c1e183c51a0535567698ecb07860f1418186c528b23552a86c5812a0716443654bad87860f141e08d531aae0e945d64d039a0651661b58ec6964b3b2ca2c8ecb1d020c2c76383c3078a3b4c1b58b24a8b33b1c740830b07860f141e0834f1aa60dac7694fe181963ace0ff945880e754340398ed91dc23f84a818ef305fa3acaaadc26f0179540e039950d1db212947704fe1aa1a0f0c1e294a51dc23acc76c4fdb905a08c2759c4a71cf501cea8682a700e616c42d78f972a023ebc17e85df893a3a5a039d55b1fb6177c0398eb32a0654342538fe0aac717ec3105561803a02f2aafc017004a02eaaacc3a518853acea818eb280e73f6c03980ff1c6501ce740955f01ca556c022950d05ce089c41487ed00e6556425380f71c3d5566a869558aabf3f6ca8680ff1cce38cc72684a91cee55761e183c50d460bec161555b9fb6556c74b407380a60594039555baa1a12747cb4fdbaa1a0f1496c81191fb6395c7cb804b1f5e12849768f9c9fef08bc124881c9fb70f1496c950d2aba0f1408c92d92a1a012c7fb804b094a12dc9768fda9fef3fac24f92ed1fed3d8630b93568c2712947b045dfaa1a3a0410b83c3078a17042ef83dd008a556c96c953b0232529434485910b060b2c46588211052208c40e888d11ce184caae4ff38f5a50f2309c04b1d0217043cb878f07da1784309865d027606d43b686311fe5557673384a51ced556e2ef950d2ab61264753555b8966177aaacc4a71ccd550e00b80250dfb03fc05d45df854e0f0c1e285df05965294a8082f31d2d177ea868f97054e0f0c1e285df294a555ca8045df8bbe550c11145df9d02170441188e71cae1bf42ef865d01fe555237ec3c507821bf47d782fb27563d6237ed50d1f2e1bf47ac82f92aaf12a474b5555878e554e1e082a2aaa3099c1125311a6221882aa7c07511d21782aa6c5bf0bc1552e41e87f529f954a63509384a9cb0dac7954f15aa52089a740ce811e2a5392aa4c0851e55400e1a3834f196d3fce80184b71fe53e8e7d185a50b463b627d1cfa30b623baa402c85f1009551e2c48630aa8b0c1ca9d8302aa873cac12b8f74aa8313941fb553f8b6e1b2ca9ec5910c615396a728e80aa770f0c1e2953982320b22423d4e1108e244aa9bc607267154d62db87670d95) (ReplayFast.packedGroup 6 0x1982774c5db1dbe120a46cc21511b24d9447f4edf9dbe12cc25a8fb29dbf12749c784b31f35397e24e8ee29c2f225c4144e058aca159cace405780ae176c2418e5f0cc215842b285630ace52c470b8e05277a3e3c24f8ee91f7938162ed86612962385c2418e5f0ac2158c783849f1dd23c6202bc0571c0a059c2b085650d1b2bb426d8ae880af103c76f80571e12397a02bc68d0bb6015c9c78f328d1b103c79184b50d193cce24e8e169e133c24797c05f1e4b011c984468d9e12176c24186610d1a397a78fc31f058a007c7304f1385fe3c060da813c9d9316fc2e08ec91e464e3c70b84992b213b262df85c10bb6126c25a8ec91c2d3ba60da854c9d9352c43304e178aca159c78993bd1f7138162b285671c2e4ef47024e5f8aca159c72f4ebd85f24c02756c82d0fc93a96025813e9d0f3a1c16782e11e7d3a1e7ab82d51e7938de3f788989727120c5c98df38c42396a5c9c4830c425412444c05329b11a562b085650d231a44a618b1c8d2313842768b188d1b03dc9d24661890638dc3308ebd0c4315842b386810c41198673f84831c6e3adc74d86611f4e3a92330c0450b4a10dc1f6888f10563a9c1328e948c4303fc23b455784024d9a2a7c2190b3e5492241c88928ea3adc24185570c423a1c2cf8e9b007e11142a783ec8c433adc24185571d0e3ac474d84470bf609842cf803f2b0a436a2abc48300ae3adc2ab8ee91dba52c424f8ee28aaf3b242fd82610b3e3b7401f844521b61d04aba454f8bf609840428445007e153a241cef100af222475b8f011726015c75e8557090652c47f445578aca159c2e085bf1e3d120e2ab8f870b4a08542b18567090617dc21645579f0e00f42d28eac89070f8c97e881d1a1a1a6434683691e9655fc8034057972622247808f871d6e18847928f290ace159420b8df32b2a3aac2418e83277a3a7c042803d0aae0f8c2fd85a5042a0894410882325fa1f4440e88e7049e1a5434885e10cbe19843c2884b116209eca6e805707e9120e1f185fb010a00f42d282150aca155c2b18567044a208441192fd103a239c12786950d22178413a82770cc21e14458945119b2120c66b4f29813609c2491c05312453c96abd88888c432e4c4448f011f0e00f475b85a50ac6159cabd842f085a00742c493611e4a55442fd85610ace20a441287f511de54acac586209e4b111401e85a5042a3e3cac88f9b07be3c9441095509e4b17ec97e881d1cce1a6434683691e8e55fc7d94b9391123c047c3809b1d0e3cdc79282711e523cbc5c99589033a3cca797c5610ac6111c2a68f329e4b063401e879503ca0e0c7948f2f10524c3c1dd82d51e7655fc7924f2f8fea158c2b3842f010202b42228f2e9f0f099c12c8f369e0351d44444bcf90a20ac22a7c5610ac6153a478c1f327ad22265e785632b2615844448f871f7e3f1c21f8f01010e17e475b859f2ae61d0431188f10fea02b40c6854caae755d45e754b980924e4c09f4fc7a9623f1c24c8f948a9f223c44587f711de02b4311818d0a9d3f662e0805304613efe7df803d1de13efe75b8fbf111e20ac7538ef09f7f3f4c75b8ef10b4a565c7d64f1f9f7e4ef478f4f8791123f647c382631de13f6613482671dad2226ac98bcf29722224780c03d2ae52226ac3888929623b8cabe84a51ded2226abe82632b0e3adcacd94b11fb23e2c75b888911ce15942b386fb1dfa3dec9de8f010b824322acdc5a50b463b72ab9c03f1db952e65e79593297255f4a58959aa97352c42b08563297200f475b85a52ae63ecca6f8fd8aae700f475b85a52ae6567c7ec888f1056560cac6c2ef2b19567e75b85a5042a55cc7ca8f9b2b223d1c1f0869905ba560c410881d0c023cbaab9ceb72ae65664acd82150b4a00f4acf8821105222347ec8f951f663e6cac88f2f07c21a34300881c9fb3565c7e384a51fb1567e01e8ea6ab3b3b149de8edeab373b7477b84a51dc5566635182fd09f5565e21c83eca92352441f65593979e07740f2809b036e56262b085630a992f3e5e795892b263ac2acac5650ace17042df8e83277a3a7aac9c4ad1d8156265e795892962125c2568feea93b527422855918aca159c2e085bf1e0e4ef47c74fc3a9623e6a791c5650ace3c8c9de8fc2ab1f0464163558d85ba3cfaac4cbcf2b11562e072865d08ed5626a588fdf09363fea5e7cbcf1f423f369c784991fbd2f3e7e684ab087a4e3c04d856103ba07942b18f9b09e636f429981bd179d561e76e82631ef13f369c78fc71f9a127c7ca55858e9a3a52ac1c5a52b0300f4114557f8d46046417e82c69fcb4b647a549c38b62270a7d3c5630ace4d2a75bcfa71d6e4e3c24c8fe4a00301642e283f49d6f4004abf84b51d6d55fe80094b109363f92abec7672ae955ee2b285630ace10bc21680252af3164424a55778d460b1a2a7c7410a9d55d62b085630a9555ce2b2856326a95136068944caae307dc3eac7d50ad555be3f987e8aadb1ed432181ff2ad74fa41ea55698f664f443ead3dd0cd102ae05587f30fa94fa69f4887eaa0b5414ab3c499296239aaab2c05f00924c2aaacc11b092954162598e36a98713946a354b98ece152aa58c5650ac652329c7c6a1271d523608d848ea6ab0fa49aa4e5f9cbe4ef472054758ac6159ca2cc6070859509e3de854929994bb62a080a303e61e9c1d2942728e9)))) (q (q (ReplayFast.packedGroup 6 0x2ea785c0131e155a0609a81b6ac4f1e4c3cc9626acff511c111567d8f4a36a2addc17d2b760e02b3dc6c105760c0ab02c7a10f3e0474b02525da4ba42dc222924aacf32f146b383991b5159de21c9140aceb1a8c162491786d6245ab39c7af0f623692a1dc131287559c601b9317044159be10181f703fa2b1a106c20d0ae159a62bf9668acdb0b5c906566ba482446416f9208ac6758e4b194bbd870e0e741cf8bbc9a0b2cfc0f88bc487a334142e78414834f0e741e89473034d59a62c0865a9b0305c40b78d80accf182421856658122023c0f7566395a204c458e5661856e4e1cb2fc1df066959763049338acb7004c00e80c0acb30554b1b8338acaf012c42a80c0ab73186430d8d38857f0afcadc5655823253aa1e8c1f5073a0f42243c4870d5d594e7fe854caca3162c2c8865aac9f0d246174b8f971e2e341c58ca2971f0e741c38b8eac9b0cd419981512675205629f8814ac6358c458384e919d5592e3018632ac930adc1c05647843a087c19956458f261e2c3b556438b8e17d2a4dd4d1073205bca4d56418c0618d2b1fc037262e564a803c655200d56be93995af24cd454e8a98499228158f61d58b90ac77012c09d563987d20f942684cb9a00632e2b1bc21f07d21ab42cd495592a625542cd5635881601a419c5613ac262bdc0988abcac6718ec26b563189d6139c582562f82fe124a799c0a71e6558b61c687270d6a1d4ab15c0e303dd583626b960d09a158a6a1188ad28a5589e28b81df09b120563a9881503415896b12834f06962bdab12cafb069a3292b11c3a51729588609681a4ac3f151ca01561d804a007c071561b856e4bdab0cc15506714f4e29c94af07564f4ab0bc12d025e2ea2b0ac78b0f321c4ab09c12d025e2e329d6d3ad0ad558461ac8714ac1f07f40fc8a7a9c6f0154a738e3700e95736ae68ee4ac1b053c249552583be0ce29f3c1492a494e660fb839527cd143e28a850f03064e12442c7b727322212b05c5430a290c7642f831cac131dcc0ab560787f6196ab02c12103dd580e96890b9216210dc85956018b8a0fe2affc1890302124aafec0372b26015498b55fb82aa0cda7edcfdb1041537e02294de9dcb171477255cfab9e3382afcd2b321ce10e495055f783ea0e9448455f5823e124aa6fd4df2b21070e01e952b29da08920d2c1a50386069aaf9c0410449355e3c9878b1aad203e3d4880eabe300041f655ef80ce0902af6caef18be0d0c61e55eba6260ce28d4d1a1211210e48d455e980ba1362af3caef09d23232af2c6191b295776aee8b6d09d237b2af1cb4309d2369aaded5bd2352468421a91aeabc301ac99d55cb80ce572aaefc6190c3631c29a9c05326a5577627584e716cd576e36d814926b9576602f805d0671575e1a48bfcabab2c14ae9c4e1160157461a68bf6ab9f13b42728cde99c32c1c67584e319c14b7621b890484634b7411855cd9062225c98d55cb864a0902ae4c43f08a1571e1a28af8a05b00d481655c59966185c65355c387de1052ae0c119058956fe47480749807301456c84e3180556f6ade919d08764662adec4370882469aaddc2f9036d4d4e01c807526a62412adcc17d0701242e48588faab6f2234ac54cc3ab6e0e7c1c38cc2ab6f32ec1c98cccab6b2ff4605838d17f556ce85f8437217956c6ad89199087e420aad8c445086e4212ad7c43921894ad695292b5087243a2ad6c03900a63f647568074ab57011c05e55a9840a06daad3cc0718da187464a55a588ae4ce2ad1cc63072e310aad0c2ff027939862c1857f063e398400f82c88ee308743b84f3b8f563cea3a3c6990e8d32d616b8cb4a577098495d50db8b52436a0bbc07302ed565e01f9596ab3f00fc71954c18a3e5302423c645108d54be173952ea8271ed4a09541983fe5062407c393101d53662e394d896bb192c5ae4fe984023fa2aa8c03d2aa1567617f94f0ab37170477d54fb84be53eaa29c0d128a5508e0ba9422ab2b07fca1c55918b625642ac4c2612b11564e01b8ea68faf01143eb54d187325342a02c1f528095216104948491ff086447f48858f6e2212594c5631651564602283ecab17168c4825589810a17ec127558789fa10caac2c049027d55ee2d19575808a089aa51c6f1294555ce2e385c90f45559e35182fb0da1549636d831aa95315aca548452aa0b009400b80fd036602eaa6cc6030b66166aa61c06503dd51ee1ab823c82ef05dc72b4965843a0f942eb80c292c7258c4b2859a948307d40ff81fb149928ce51984e314815146a288441086e49baa28d2630876497aa1dc12f15a94f5e9eb8131025a2c4a9ebcac7025e2e7a9b3cb3b167a2b1c23d852722a137861c3838b174d2e961c3838b17492d765ae8b6916ba137c6f0536185520bd2803c6510b353fa60658d5b27a1247e3db891e9f8f18643d386669f7f033432184529f7b083c3e585709f731a8c3654f87812e141421947698f161e4c3b44f4b8f721c4a79fc51d27a13cee2948725295a50b448d81c328f53cde10393349e6707d4a1d4f1985e60b7c7664e418bb63b7c330805709063c6472083ef082a3cbcab34f2385f60b1278ccedf0bb6120c72d80571c820fbc2ed8f2f08293c1e7838ecd05da3cfa783c2db05ae3b5a774c2ed05ce3d5a720cf071dd2390479184ab1e313c8e2ed8f098ac2158c2a681b51dbe) (ReplayFast.packedGroup 6 0x6d4b6d561f8c1e5b02b05c7af2cf957ee3d69672abd31cc4b0553e7868e4f9a465c037119555462d59550857f1cdc15f55e18e62587aaeac6f12bf5573e2eb95e0ab4b1824ad2549d8abe5272a32c3c728c90f46b5183d099c30184af44a3399c2573caea4a2d8b9e166a4b8c4cb092925a64b48a3312e125a6b6b896909ca28b2b6bc4ed09c2258ab5fd07d2d7d5b2e280818aa1434284133826122d54286850825b21055ab65be8c4507163152840ca3108f628ea83ed07d21015a96304842ca0fb09a412f826520f94206b52908104b6427ab52c2672d955966b2c92e697a733546b9839517a54ede1fd94a2924324849db84b3093245522e8c1030ba13c562d880451e295a5eb78825704c642828c6d18d2101236612c88d88ba319dc2e8567183ea46ca2e8c4710ba14f861c58d7096670e2c59953dfa7c25ad284cc7b327be199a2e8c5d101fe426413851c1991e13ac57651b3ade65ad284cc6030ba24264b66862f2c860a24b4b51a5856e2d6284cc5d10f261e2c84c85c726661dac301828908ce196a8b2c4df18f942662e880ff04e21e64b6985d10512180c149845b212f0d94846d4a316b93b2eb6b8c5e97e7098c85349938b4a015498b479f95ca31541a18c368ba3174484696d10f3e11c4b668bf31b16264c30d96e697e71e4c3c596710a321dba4c9cbfd15b20d3c60445d1a11a5b443cf829d0ba2264c4c88bf28ba34234b6880ff0f3e0a7432b82730ba20394765909721124594019805300ea1f9441696a51dca10348d25097859646cc20696cd212e1b242fa508da1321e7c23887930f1647048465671ace25be2846c7992da603fc84696ad2c61423607f87992da61744072963105964234b65908104be41f2b38d6f50c36317c48f8c8ca11b099c84650998f3e1e4c3c590992383171c999876aa13303fc3cf84710ba20b2c07287992da659c4b188ecb2132422412e9170a1334a841319098a36746cc950909904b24702b65c26104d245a28d9d1b322ca56b48d056adad5a5b2ab7ccbfd123e3012b7acc55123e31aab56c26104ce409ab52d1b31fb24592b38d6bf23aa464c82c80532ce1116e2e7845b0cb55a86b5296a0a7c34f84b5656d5ade64fca6c5cc9318be0d3c577479f8f261e2c23884672c82160c2c286c92cd216cc06b81050ba21db43cf83031b1610543cc83372bf65bd23cfd6410d92119cb3485d10f3216cc7a5828d0b0a1e7c17c84150f320d94b6a806902aa0f423cfc7930f165904364876d08ce59a408285b30f323d2c14680d70b0611c4182836506421e7cb7bc4d516b95bd603483d0ade74f84b575521811a5482b78d16b04ba420ab77c7b327be198ab76c36b0e8d403612b900ca31b462c21c918caca74f0c7484d8b9b165184b2956eb8a362e0ab68c20b07b5425e84b85b10b5e480c12c90d2a37b09748135097a62e5b3c84b805504b246f22e8c5d12da209fc105829ca62b4c5411056e1adc20d928dac5ad23695ba626d8c66adcf2b94637834f18a95b9688d9127094a447aa12c9c3284a5642b4bc41508ce5a5ab71c3072dc30c7c18256df8b52168c8d952a18b4a16ac2d892a0adbb1704a8f53cba79612f42539258a797493c25492468f3f1e843cf811f09264f2c9c256db80964bd25dbc017176d5b660c49386adaf313c1c58b86adab0c0c19c8364ad630e2cb5847d58f661f52b69c6c51e955b4613f829d047a0d541ed56cba01a096c805508dad96096c8464ecba02e3b2c81751c1a2e25b3c8e05099a1124264b67c053262d5b2e02996caad9b1e2c3cc96a8ad9716ac98bc037262e089ab64d1a12402095c93352b9a5724a9424d9296a573126425892b8a12f01540299096a3cb015402991e4acbf1ab4b2f56c78082407ab62c5ab044d5b0e2d881c2ad8316a49ac56a1ad822f12682d6a11a0932e665c8afaa7ef1e4c3c5876ea7d31ed49f493f6ad83359c1ca8cc8ad6305bc3a155c79972571c583566f83f60d3cb5a55e3abc613acb584d05acde3412b5fd0c523fa09648c953cb8f421e7c973815527955af63d0879f2d77047c24740c18032009c06056b9848a5132b5bc1fb12d157d63d0879f2be945468a884a522795ad63da83d4ad6710e4a6fc5b129bd5ac62738b3ead5f1ed433353dda7ba1992a3ec1f128f95a96b528bb907122e52b56c7b50cc55aae3628714ad531b1438b56a78f6a198c9f093f2ad4b0e841c58cbe838709640e156a387ca1052b50d66f03f607d45685431a8620e341d28bb8a863361c1c58bee9b1758141644bf38f261e2c3b58d570d8234aa436d4af10da50c25ddcbf3071a0e945dd4bf397e60e2c6c556078b9e581ab4fc85926c15a7629a856aa7cb1e2c2b885432517182422b842c964308049f2491996424a2c48c844708864a3a6afc3931abd4f96051853727c92a8e55183ab151908ce02c8232a7f314fc9fc569b8c2e1d52b4cc1d70ae15a5e2e7865aad2b0fec26c56938a3258a2b48c39107262f22b47d235247e10dc91b567d8f6259f2b46c0470175069e09581a6ad17180c3185209a232482416d917ead1318bc2cd568791c61d3ab2fc12509252a86b2f968715420d3452a568786920d2c52d565f985e2a341a78a52ac030adcb2f8380952f0164b004a6994d20e7c1d28a5e94d329a41ce8a96ad0b101c0365517aa2e01dab41c019004e)) (q (ReplayFast.packedGroup 6 0x3e1e283c3000a3d0ca858f9707c63b64039803d2a921aec165810b04aa3a0410b8df7076e3d6411088211052209c97e87f510e6092c128827704ea17fc007822d06220c3c3ec8083020e0b243518faf043606540e988dd07961d141d8421b876602a41d7874503fe4d72007c3c3078a30ca002c6bb0596042c12a8ed91d02086c0028f590616088c2ba8576800b086c35d810b04aa3b641e383c1000a23b4007803d006e395c0868e1104de03dc17f8fa905463ebc2fd865d2e65003e35d82cb0216095476c83c5078208a44668fa32a263eba002c6bb0596042c12a8ed910a2003c2ba857b0452001415a421b8d760b2c08582551db23a04410885104360ac47ac421b86162f3c002821a85632084158800f90a24bf435d82cb021609546868251021a003c17f868f05690ac641088510d760b2c740857b0bfa17fc2fd82b1062e0f041e18c431f5237dc1db88e10d02313a470c7b528c51aee76c83c30d7623847ba82d5183d2386bd186bb87860f147a195012a165294aab8f9682173b641e297a72f4a1aec4709549007a2fe474b89bd1e865404179810b194126f674083c505b62be44de8ca097f33b64470803d2a925e9435d97a71d020f0c1e294a51e862be44de8ca105ba0b3c7d7959d1eb126f610b82ab055208b44de8f6a95f30f141e38c990552326a470d7a700e65e8c7a146bb8d763d0c7ba94e52f4d1aee16597a71db23a0410b83c3078a0f1c1e0950b00e63e5c01e83e317f23a5c17c953b05fa3d647ba86891f5e16bc1108f2b1042209c4708af90d763fdc64f46bb871a0d1435d4af985960f141e08cb7071a1aec8018af897f30f141658bf902170f141e1950b1f2e0f8c76c8e8100e600f4aa4810b042e0f1c11088210f9e08b45fa57a787862fecbd2cf751db2095c79557a3a9ca3dd2bd0c5ab26225542ae3c3c3078a542c16082fd1f2e126c7d7515387860f1417c82c08d1f1a3c7d74ffb8792571a7efd1530966127494b4a5983f607fc52c4fcd8bf6188a7d0c09325fd23ce47994fc9d633e847588fcd1ff53ac625e84a51fbe3ac2bcfc103053d3f7ea588fdeae2b1eac30c9715079d08c6042979f0aea15cc118824eaf3f08947ed88210af24bf412754478b4a564ca238e429fb73f6c112579dac2e2bbab4fc207037521a6b4f8868af3705fc10485450375525e2939496af33032c40b57978dca1342bcac35b2669195e1e386570f455e4e10280b503795dc62a18142830f061cbb85745808e5d12bc8c09508615e3ebbe87509d273e047bb84b91d255e36bb3975b0a295e2e97b965f25cd5e262db8630af0f0d6479b5785aece166c2128514af070d549bb578183125dfe39e8380aefb247444187e2aef73f9c2538faa834f0d240d35499874a5262bbcc6e526495dde2c385990d95526629f949927f15dd62da86caaeb70f9c2db975aaee71a7c350869d03d21352bb8c183005d5dbe25884ad09363e7c27e8f98ae135c242cd576d8bd21e8abb5c04925e95da60f384d8a83b0624a0e57678e6a1ce42cd576590565542bb1c019005604ea42ac01510a95d8630b8faaaebf1724374859a883b157c2ad841caebb077c26a48c590562312badc6070b355d6601f973f11360fb2babc6710f455d562af855b011a180421157538abe156c2ae85591bba0fec6e857518b1218d2ba7c7c12e9b1b94389574b803e04eaba4d6731d754da61329368aab7024c025955a883b22543e8889f110e107400183ecae8f13f40128492ae7f157c2ad973eae8b024c01757438fa20fca633c55f0aba31941fd8c66ae83157c2ad85f9083554762af855d2a395cfe043841cae7b046c017573b8fa2539ab9cc05507e505ce97e808b04a205cc3e75737806601d2b9ac5332ae15cce3a585a70c3d503e068940e979f0c2c1108577104215ec5e7488584062212b98c6bd0d86401ab97c3c50dce1e8a40dc01710354b0e00c80270179090e9618242ae5b1bb426b572b8d4e0b0a8abd157228210d48a657298d521a943d157278dd21e8c35484d8ae4b110cac557238b9a090234fc69f0d3a1e8ab90c7250a4a1d3ab8fc3a30fc55c7609a813727715c6e0ff83890fc55c6699f887b07995c5e37186e10b355c563be8750ad1318a4b4457138f8a0d6c79b53c58f824f1437086bd0e29534e0ff94d2a6a307fc06687b50c864d42b88c5f31f21534ea6980ecae1717acb85570f8e621cb43c88f4b0d86583420080c2ae1b109c230570b8be2030ab84c0270865122e35e8f4a80f71b9426b40798916145a000c07b000201e2b83c5d30f451ade35b8c2f0d72325ab82c21d050950d6a1a8338ae0707fc3f1540f8c8e5374a07827a900f010411388070265540e2db95030c655c06350848cadff190cb6a56fd8c860f3ab7dc57f0b1218ca8b7d16f04be4642b7cc1e10375354e6518d5319655bce0ec81e1016a56a4b40813701a55bc6305842cadd7181431955eb82aa528c97395cf2bd55b9e1b392f68bdb1b1400445e98bda17a4061540f91662132720ce411d6d0f3e3da940f079d5b7e2d985890c0a4d7c2fa4f6b9ed60882ab8c7b32ae15b6e0e4845096f30e345bc56d79d0a56a42aa4a2d87ca28b26b0cbc11ac20e646cd567996f6318c1cc8c42a86350c4b3c56c1990a32442968b84ad4714ccb7555978b46565aacfc5a92b3d59f62d896deace7) (q (ReplayFast.packedGroup 6 0x224c77c920a838b07bc04b8f872aae0ebc9af808283231734982933b003a019c031955703de14147c3928b075e5cbc388808282e7173408980e5088a1a1402780051e8e111c910843f243a399caad955d06d20a8c982933b003e019c03181ef0a0a3e1c0c58df7075d044e2fd808504c20864222840d24360f7c209903b00aa00cc7a08447244210fc90e85dd0fca1fa497e87d102e61f3c3f995891cce041c054827306d2063408991c5281e173498281c507e6528cb2684c30dd64c3c90f4113a0024c6c13a827729ba1314261949d115e064408941c5809e11140028f47088e488421f921d0b9a224caae81c526751776222840d2436104c81d83f580aa5cda0e2c06303de14140c5404f888a0fd42ee91c500d6017c20a81c507ea11142ee91c500be01ac20a8105088e48842b7921b2076570c23b844f003e013c0eb843f243a4bf43e8955b07e60a8c98284c109860f5c19a921f0d4a4c3e27e8494838b111421f921d088e48841fa801d2aae17748e2806b2436017c81d95c3020a15bc23b84570fbe00cc410920f038a45e23efc0051e8e489c9f792c1274d17762228105088e48842b7843f243a177490d840f081a115481d922323da11dc2cf82610cba5a6a2eec22b07ea00742228105088e48842b781d903ae10fc90e83ef0b8a01b420992230b3e177444c87d10fbe2394776920b07ae2eb423296e4975b11dc217865d09fa4c3c90f45dda6364004261844f175a487a1fac44529f640ec207921b0bba471402c8413244616fc2cf81052af2113c23283f511321f443ef88e51dda482c1eb96e5ae7a0a8aabcc4450bba4714a7d903b0826488c207921b020a111c910856f000a3d1c21f921d08ee197433b8687261e487c27e97292e8e10ba987c59f09864c6c3e888e52a9917762228105000a3d1c2239221087e48742ee976d267611943438589271a140c21645dd888a53ec81d840f2436104c91185bf0b3e0f7c0828447244215bc21f921d04e6556c8f6883d106e4bf495d889711ce20843449579089e11dc32e828f0bba1bd4380920b261e0d9aabcc5bf07e213042619533243d53ee2228105088e48842b7843f243a5b9423b844f08aa486c02a9733002a005ca7d91c52eda556c41e889707e61304261921f09fa55e4ac3576daeda08eaa7dc445087e48740828447244215bc23b84552436113ca7d9000aeef0f5c1525733888a10fc90e8105088e48842b796e508ee115490d8055089e00ccb99900111321f7c3f7973d020a3be490583d705455cf61398ee4ae67111421f921d020a111c910856f2dca11dc22a921b00aa113c8e2973304760904aad85bb107a225c1fa5733888a10fc90e8105088e48842b796e508ee115490d91c500aa075cb99973d2edb075c99d82a30baa0f5c19a573d843a111421f921d08aa486c02a83df08ae113c01983e7000a3d1caad91ed107a086404288970fb239b41f98107244600bc21384c3243e12542c197290d4a4e9c3888334ae67111421f921d020a111c910856f08ee115490d844f09824bdc1f983d711320a8c41f955aadcb01bc22280051e8e111c910843f243a1974342867708ca1a1c911859f23da0984ae1921b2d3647149de8c3f0de24b9c3d184fd2de15a6e2e0969b0bc1570e342806f2b8523a647485e2ad3723ac41595c6ac13130424a55c7ab2645e2a07c43f088a503cae3555b888a556aae3d58923d95576222801d2676556e8f682732b11555e305850308655526b948492aa77025422c842ea9f7226441594faaa033cdc15154fb888a53b6aa89178a61f0b2c9879178a9d3140cb7854e58a0a06ac2a654558d4213f424953ef8b6a489a9f3c2dd05de0bcc88753dda7ba0b6c1769218a7bb44dc16a91168d6f0b2c35b53cb8a66247a9c5d3ef01d120160a4880527cd48060f980a3287946d61a191b28ce71ee4339976ca1c316042c886d2a1a353a45de96911761428607282a2a00753ec16a92fd10424c3a7fdc59109253fde2b294549f5f1a9c1644f618f4e3d827d4c5830c613e5e13e933a9d8f133c20541c58b5e3b1a077c0492e7903a607481c501dd3dd60ef83809ed71eac0b8852d0e853d6606694149e871ccc9ba4f3badf64daa795c7a72d353b663e2820b26693a5e3e297949caf15fc2c586d29c731f1479b4e11a7ba4f426fbc7c52f0d37c6340863699e31ecc9c54cef82fe57842a3932f0376556c0de4cb986b232de373871a993f13fc2464c9ba7965b925fcc6b51861257e611834d18dd25764af895d005d2d365fc964f16992fe61a5834f16292f3eb34968a9693181c219417782ee38e257cd60903dd26f62ca85870c712386bbb830284d309a483f4745acbe53d418146bb9ff632e2347c5b10b4a492a2ffc6cb0b1617d22fec5a32369177e24c84b121c115ee01e822929da02a22bbc5b3075e18c21e5c4191e750ede6788cef0c3a37c21d8c3b11b76137c5a643b189ba13ac5a443af8b1216042fa42b18b1e161c2fa42218b2a161c318421b8b2616143184217a7220a120cad2e7164d042ea5195cf2ba9020e373833480e751ac0db400fa14248048d0825921a100167ba8f2b07860f14002836b1e86542c7cb800f1f5e55fc2ef400f800a0dac7a183c50786542c7cb84a91d2e0464ae340058d760f0c1e280051e86542c7cb800f05f2557474b84a91f5d) (ReplayFast.packedGroup 6 0x43542229288a54f0f941f383e92556130c953485d89be25ca18dc85d06354c7626d84df12d54a0627489629d874a242619280947b3b0cb814a2581463fa24fac02d004600a400d895c931f106498e495987ca0fa4ae38cbd12b213ac4fa414587ca0fa426981e707ce58e43cc846103be1e4428b81452b8e32f401680230052006c4a2896712b225cc4b083bd09ce25ac237942708e225bc4a6895d125a190c0b8841903e60334a4e494587ca0fa426981e707ce58e43cc846103be1e4428b95c7005a006c27584e9147a2894521942708e204ec4c78a19128a04b4051841920e95ede3738716af6b07d40b881a0af671c943d58752a93707cca4d57b18dce0352bd7c1e50f455eb617f8138af570bfc09f57a98d020a92abac5b12ae95e9e3738332846720b4119485382220dac15a885326fd5e960be837caf470b844e144858aba156c24257958022229421154a98d0218c25ded4a9177908c601e82309eeb0adc19983310f223dd296ec5a925b95e1e2d88224ad531e443c387168b8b1ee4b5442338b8a08cabb6c7910ed55d1e0ef813f2b515cf628e9628ae6f032c10080eaae6708046adcd5b0ad5073e1cb81ceac13191484c53e78a8658229eed3e727b9586eb0d81b6adcb0c9c120569b84024262b3ec28f08ed59662af89608eab18643aa562b83aa4cd2b0dc17d0591586610383daa01b0d6c9bb500ba0224034805560987ce0fa475c48ada80222b447e55c78dca58e2ae1c6b52e4156c609886b91029552e2a2954aaaf324043ff80e8aabb028c2ab555b83be075c0dd554b82fe52823e3c7c729991f4e07087d2a9ff0adc04144f3a25a44c4279912ea9f705e409a81baa9db1aa424654dd8c2e42628d4d5b1235152a61d290d0977b43445de94fea9170d5cb0d540f8b6e18d29f7c731092543b687682ef27b943b69f790f905b243b29f7c2d705e245f29eac7650ebe1e8a9d6c4551d2106160c280988a4307dc29093aca6e314e40fb93d49f93110c21c8fc8986b0d2419f8c34a61f180c30287a2a5c7034432394a8a57714c463852a1acca58aa910c34d1841487e20086f12cb148762db86a10da5486e6308c51071a325a8f6c4e71855468617f8366a0771b9c800c7b90e353fee36385b88d9b16043664fb982e6049609292e69e8f053c3a54f418d42124a04ac0950c193be63cc878b0e353bb6950967d2342167c8cf4cb98d7a1b0c2cd4bad8f8a32e24b8c971225212c489b4971896612d493448af875635b244bcc6b15ca13b46374875829e135240ec6e50de20d8a3f4d2470936493a3f2d143095a44f23efc4b30962457a3ecc5d30dca102a3e7c11b2b091d2e37284d48cc71bec8f045dd89ce363a2becfb90601153e0aa840a899b1a84bad422f86d608bc12844c58ece5422215c7672f110fc698992f687c707dc290856a87bf186c1dac537213107163a793710cc505ce3789618822713f4b2f410faa96399a073c16d2a6101d60298ef8809f0ed4027844500ea40ec207921b01ce487c2618113244616fc21f921d0862113c0b983f0809f071422280752076039c90f804f087e48741f380051e8e16242ca810f08560f7c8e29409093a4444a45827d0ee50f7e21f8445243a043c21584250c1618242c8858100ea40ec08992230b3e103c90d80e7243e126c91384c30b7e00147a3844724424c6c3e8810311ca2eb4776856d0a86482c3d187070d95043e21f8445243a043c21783b5802a1114002804f00ea40ec7a381c526f64c2a087c44523da01d481d840f2436039c90f84c30226488c2df860f0136043a0e2c44500ea40ec0899223081e486c073921f098616fc2239221087e4874307809b0a0a025c21791ed021f113c2328467038a0fc2073c445009e00147a38447244210fc90e84fd2a76047c0738ffb1f0d039e222843f243a111c9108f47000a013c27e807520764dec0738433085a0054233807e81cf1114002804f00ea40ec7a3843f243a111c91084fd2a7607bc08f928b081e183c04d85890b22182c24a94a3099a4e443d1828502061a1c0c840758226013c22280051e8e111c910843f243a01bc03a921f09fa54ec08f841508aa10bc21680970b2225c40f74075822601bc20a844507c611e4019811324463d047a2843f243a11548f681950432098404291c500a601d407384810f9d039e41095c680eb014c2e085fb010a08641f180330b3e153c95d857d10321f94472827525c61f6403a80770bc6391c08780e7100906560ca93bc82e7226441594ec82271114206921b07be104c81d80550066013c0028f47088e488421f921d23da086413085fb0d0a044c07280a302e647142e284c509fa4a2ca9d8285023e0a8ca2a92270b4e0ed49058ef90fca1f4440e931b0d1258221dac3c9000a3d1c1ec9729241e4e5c24a874b2222130417883f710ea0ed2262c445081a486c8f68173238a171408980e50d0a104c81d80550c1e026c90f84c307ee071644c883f2b1209cc0c8c271053d05ce2228685010a0864206921b07be104c81d80550066013c0028f47088e488421f921d02e620f444b87ed0fb2041c0c8827f038a13f4281921f09361f7a0e2c5cd0d0a103490d8413207601540e28c3f2bde00742178433089e16441d783f300f6130c24a921e838b3d1c0028685032209fc13e840d2436104c81d8055038a))))) (q (q (q (ReplayFast.packedGroup 6 0x26549d884770f6e265410e864f05160a140628931132250a44d24a1386ea0c5418b935c93fb0334a6949ed93120e2c5004939927224dc1c5892e930b190c8d94979861a25cc4e28981072a27e24b9c97312f20e2c4e0497387120e844bf494783fe5ad249ec9c514260e5c4fc430d843e0df41bf81e10f265c12007c995276208744d28471001e0a3c145864f050a03140f089310b2a009c218830d133e16540138431043e07fc4c880a528ba03ac4dc87f90ffa57a49c388ab10fe26b44cd84192e361ddc228430d843e087449e89c9141607fc0528973077251743fc87fd144e219c43f95e9270e28744fe855b02ea1cacb8d8389102e0ddc3d883cd061a288c19d97a713d9003e007828708e24ec410f85870b2a287c307863116b2509c4a3898512ee028c4a18939126e190c1c59410930b24f40518984928f183c10f85870b2a18c45ac89b51262267c4bb899b0716251a50fc00f050e11c49d8827101365a0c9479427214e250c50f8a11140629240668eb2a14f026c9d889b9214e190c4d450a78c2e1e9c4d48931133e03340ff9356948f079c1424a39a52604fc876475583fe5bfa007c4710b2a4ec401384310b0e4b0c31a8755001e28e4a1390a727b625e40528a46a7b74ec405181f3148e27244e68643019a10649ed50a7926624bc0538a478c36429a4a3c1ff128e505251cc5431231003e2ca85870c6a4b0c01384311286287c4e880a50b3200ac48c800f0932150c51c8493148d1d563aa894313a22924052861d214d1d569ff87551321251e06296d50c7a5c123aad3b1043e527449e89470c861e9c7e3890111f221dc47194a1125e5e9449b853b072e1d52a50c7a70a82263c1d687551282288449b549d814a429e853908904ae43129ffc61b0c2e27529f3c60f04e14ec607086592e0922b620c88aca63b190c10196d4a56b18b413882972d05484e93d918f05ba484a953c7310ed94a4e2cc85870da54a3e10f97a4a50314dc9d052598f4e18643a85147ac325d8a88fc6850be928860c48a20a1bb194c14250bfa17e126424e911aa17f447c25992468eb325d438c86e706b91d5e3ac87750ead42f61aa8f368ce7006c33950818f221e24b1583809e1f080c3218a189d8706d4678c093282d3276337867d0d3d292e2e085a50bc5290e4d289b50c2e26e251fc1d92df128ee1cf8bd4946f12c424d9292946b12b42558497253128c6293853f0a6637aa517c3991a59288610f977e9437145c28887310aa928663da956a942b16cc31849f5840250f24c3c52f123d25d63e08f0e90c7218c1a94973814a03aa4b7c7670c7125ae3dc96aa92cf075c99a486390c6208a4b1c7930ed92586373833692bb1ccc3de8549297608240be876d193a06ea4acc28908ed253696a90b4928b1e443b6493fa536433c21e928c925b4ad486e9291087e434a1f2c55f07c922c685e8435217d21761ca96be8f9307ecb5a4693889e11da1a2c3452645165e0f384608b274b5c19c458d8f923cda2c2c8b310ee1064b6d93fe89eb0e649d8447b83aa0e0a1f4c37d06fe07543c3933487cb191c3494145ad0e234200dc1450036571c458414587ca0fa400d84d303ae0514b1c87890ae225aa1f3c7c30ae100b6399876c80471274949401b828a165c2c285930b1a13d40118963145e006ca6a89448037008c4c385930b1a16142cb8963028a00b400d83e9027604b495e913d0053125c89d4023828a00b400d847b10ba4c7409d87c308c615c40ea94a109be00b401180290036259c4b083e712b911ee42e814529aa4c7210dccf112010516496893f263a11bc4a6892d127e0514014801b08e202ec0da954b284e118c10d83e91fbe28841f38a3f0c2e28ea1f3c3e707d211ec20c8a370966451a4a6c92d127e137c4fa492d828a165c2c283e92b8e24b40da894d284e1b2c490494dab8e28c2496c92d028925162758a34925b00a400d86fc90a70e949d047e98fd212c424c92588daf1a644294145828a1b5c458c4e914291b5e0a295c709eb15a42cb85850b26163498e9280828b290c4a681452b8e13d20a2c145146a25cc4a2846f143628620a2c597005a008c2c280290b26163400d83e507ce0fa427589632c72134c4ac846f0dae1e443cc81df03ce0ef44b784710a2e11843d6892d12ce2584b2c895d08320334321940111621e14392814512e9290e98e8a2f12d7571c52184eb12d528a63d594d2944328a430b8a20946f0f941f383e91d85253623784df08e2118c01680230052006c1f383e9125a25744b08a37284e4f9c4a68967014611ec523c41921a928de011801b005a00a44ae896f09820fa44ba821b2102185c09d8fde90bb137442e4a31946213ac273896a9463290c27489729457190cb774a1b8436165c2c283e909d61b2c525949d148d28562738972927f5ee451784f5927e261c2379427146e552c5158725142a14642cb85850b2616341f383e91462086c30b87a725721ac4b90891b12c621dc95384f509324a3a49fd7b9145e11bc5188471127e2854bdd846314355eee0f980a30c8603347b080eb146e1fe49f388ab14561064a0057b98b2e16142c9858d250149d621c9274a93b185c95c52a789d228bcaa584631456285420c8a1aa103552c2378463043642044b383e90832288423d861721be10e494b508187ce0fa495386172102) (ReplayFast.packedGroup 6 0x451c84c42ab84ee09d40558955043e00845ac800f13da464c15582710c1e0d144c58645236a252a1a2c00f0716280c5f989fa855702ac155838b144d0aae07f80ab043e00845ac897f070e25ec0078277131619144aa89ed013609d449c826f06f23fa41a285190bda263213bc9f712a909d60558955043e00845ac8275055609dc14a89e9130227e41c8896913b50aae13a80ab043e00845ac8a01131227bc507839113c20d544ca427792aa09d4055821f00422d64013801905560c6449c906104ed0c66007827321410aae055821f00422d6415589e713ae27544f984ed12ad0aae10f821d02e63f8213ac0210156087c5ac827512fe25f41c3896912f509d601080ab043e2d641c5839d13ce25a44ec40ab92aa427c4d880ab12fa09d44f4928113d509d610f802116b2279c4be816f05260a5449a89f10f662c844f540ab843e00845ac899b12aa003c055864513ee26d2055c21f043a09d48e182a907c60dd41b9800f12aa26c48c98559077e02ac155827b109a0c640e9917102920a544ad4319909a212c0e983190f090aae4aa89b12326008400780cb0426183c316824704ee24bc1da894284ef0a4c853424794120a4c49d421392aa033e29682708157087c10e827523860aac1f1800f048e26c44aa8027003209dc06580cf0dfa08748b082550042084c307862d04de42a4849803d250224ac055427790824d1c13d427587c6003c4aa89b1232609dc13a8a131ed6003c8c98021077e1efc149829512ee26d4498816f06ee05244a74a13801e09d413b8559077e0dcc1548a130f6e45c414a899ea327080c10081f713020a4c49751718f6e1ebc3d98a11148a27544f150a9840642a40075147930214dc50450a993161914b6a50a7801e26045088a0903ee2fca7b5cf6b133d427e10f821d02e626c47f0c9ab09c6253a4cac021043e451c1804955932a273c2cc85870b2a163c2748954944307dc9b649bb9376254a1bbc7b30ab2200c0e988cf11ee21ac9e8866706ee1464307871f0edd0c5600780cb077e087c10e909321520c5440b499587c6003c1228a2687c7265451083e3052a26421f1c99514420084007899112ee26c44da82930c8a1ecc4989373109a4d1446b88f727a20f8c3338519135a183c398937493af25f41c889d6932b003c0138019132a3f844c08a0f03ee27dc5088a090c8a14dc83090989fc3289c7f0838b12ed418630786fd8dfa09c27f0c9b11ed725dc94089a493ef4ad401049959442087c0108b59001e09cc4e289cf05360a744b987b7132a21e49a289f697e719141da4a49801e09cc1518a43804218b41484a219442289e10f802116b2266a510c977072a09544dec0c1134a029c84f49b985b6440a4bccbf322e10c5e1ca909f0142029c49d4021862e008412a89bd127b5afc07f92c2804326e418b82550042087c1d183ad127a5e944c0437990fe23d444087ff001e5abc4bc959484930ddc1248378862f0c5c0078a2714421a044dc899113360a5c138893101363f8251cc43b20c12886010800f04e6288414e4a278042267a510c021001e09cc2c38595054618c450fc0ff04e127dea26846d139126563f188412d6d2386007827305390c5e18b89b88a5b009c00c86fc862f087c1be817d004214b418b45c3887200fca7e452d933e0e944bb43178042264410f837d02fa0dfc38f8a21133e26b44bb81f50a5a3dac4bc942e804300841498991144e161c2ca802105320a4c3198317137218644ca8a38862f170c51385870b2a008414c82930c6626e410f837f0e3e5e94510800f0c8a1e9c30c8995001e0efc10f821d1f0a475490b8317135a25dc40f852d122a52b22e1c5c3143e26622e1ca270b0e16540108299052618cc47089f7137e170c30c8a3891c30084149821f043a05cc4708953139624a44ddc4e513a524a610f821d125123864dc85870b2a008414c82930c66289c10f8619147226ec4ea835511c128e600791fd048a266a513c021053226d250fc21f043a0dfc1be87912a49281e0b795b0861b081ca344021861a0a5401089b1001e24c44da89b9040219145038fe912f24262503c535134925e63078f28861b003c139830d053d24a61ac97a68b8727dc1cb89e6861b264496189b9132a2792010c9b9004200642e1807f0619170e503829512f24ddc01585870b1e00642fa933313aa04fc4b8430d940e0a544bc830d136a1e9c007864512520efc10f821d251e266c3938a1f04de290c7c2921723aa49f482c91fd2326518c02985a5049309242e14a1f844209c2503c97913224b0c4de96be93cb1a04b5f4995843e26441d68397132925e64bc894f09d626da4cac99b2f4a25da4bcc9d5132e087c015801914710c362c385950c620a46b418270801f003c4d8899512f2035cb82863d051a0a2414889b51322267c186820313360e24b6a861b13492756b89821f06b65d8c1804979943e25e24ddc9d5137627641cb89e493ab27541c983a9138127564ea838f140d25a62cc821f0b0e165410e858f02e628741ab8968943b087c10e81730b32161c2ca858f2f4e25a24bcc99f132a287400793b1043e008410e801908ee193c14586870d0a0a144bc92c303ce4b1428c891f06760cc403f8911082a1f6438d4a238676087c18186c51221287650e8a1f09d2256a50fc9952762003cb3e4a1d801e)) (q (ReplayFast.packedGroup 6 0x6cbb3490d80365d7a0c3c01b030d01ce00d807291c3006ca35485d80365bca425c01b2e15210600d970e8bd3006c2f4480580364f123f0c01b2e2d1e1600d971c8eef006ca10477180365cc23abc01b200d1d3e00d94d881a7006c069472b8036532237ec01b1a55192600d86488db7006c3b846d980362432348c01b26c518ee00d929c8383006c0e040c38036030a0a6c01b029917f600d863a805f006c017459b8036166a2f6c3a52bee1666a1587568b2b14a432186170f4e1c942c2891b0e9d14b62a28fbc89171a4461744758a7255a2236c17306c90f962f986e51f210f8e0f197ae876b1e9ca364379895a28da1bbc529131d0dd602497aa86e70f245de436d88725d6218cc5652ee50c5e022978685530d5ca7f42998ba63b1a14bc6a9193d09de2d885fc84eb080c52c4079830601e2136c6e1091508b608c91528427006c139800f2771069e1de95da82eb07c49fc414b83f6069a067c7a927a502e63d5962c8157095c65a402b870e5a42010c1792d010066010814b04aa0064340893c8043264400c8021005611a44d84021804200643dd80ab0c5a4cbc138809b052a00ac236814b0172269428e8019052a052c9d0899e8173003c50689410f6e5062015c02b0032008431680ab0b2a009c21895e1134a26a44d68a27001e1064b49814b28a249ca015c0210156165401384312bc20064513800f138e27244e6973d139e08242a484750d024b0c13a40198172033c51380ab0042003c1df821f043a05d411680b504da09c4af0860f133e26d44cc89ad0c8a1ed40b980190ab61cac4d58213136d0066055821f0056087400c86e72f4e0ce41ab9746845b02e447041758172003c139829d0156033c05a82710c1e02e40a5800f133e26d432283cf067a05d44cb40b9819e0394513814b001e087c10e80b904ee09148dc91eb22d208b4154899713aa0ac48fd85a5262e040c8194277819e0a4c4c840b98156033c1498a27001e087c10e899902e637dc05c82451376272a05cc0ab00421efc4cc90bd029600ac00c8997027e02e2109c6d928c5052e1098297138e16542c382770cba18d410f802116b22704055814b040a003c14c82750a32151c4e6962908ce272218ad225009e42aa14cc0ff02950a5e13b865d0426052c00785870b2a0a5c122863501fe41f44bc429784ee1974109814b043e00845ac85870b2a18d44fd861b01fe0a464bc825704ba422213bc277136a052c055821f00422d64013859508ea11b414c84312bc2266c00783891412283c505973d141909de109814b0156087c0108b59001e009c2ca89c113a211d423689cf139210c44e395e12e7a26b213ac1bd25a62462136c01b004202ac2cc85870b2a163c9699709048f151cbc942138156052c05a802104e2183c14b8293043e2d6400789b51336267c3228387132e05d48d981fb129d05d60558021043e087419d83030ece288c96b83308297008400783bf019e289c49880cb042607fc1c482470ab605d44c8862d04e2026c40b894f043e08740a4814b133205cc4d54247944e084c1c48021019e1eec05589ad265e18b44c84213933e24c401080ab019e1eec1038cef052a289c00783bf019626444d68245071e156c0ba8997217a253c4cc81f90292074c426944d08ca26a2067ca27136a24c413b80ab00421efc1038cef001e008405589ad134a1f84a1389b081831ecc4fa40b9843e47ac4dc9168815725dc055893101720a5c149800f0182267c4da80ff27ce504a060c0b90526008410f8b5913360e2c4cf40b98172087c0108b59001e267c4cd899112e609144de40b9843e00845ac85870b2a02e414c86350182266c42e8990817302ac10f802116b2003c0138019126624dc05c82468157009c00c80e5144e02ac05c8991048e003a055c0e5019e02ac1488317052a289c0b781f3136a269405182751ca21eb418a89b712522662055c0cf01ca087c0108b59004e006418c8a43017202ac4f289c08157039418c8a430156084c067826d02e2156c00781f30196087c0108b59077e0dcc40181d306da21e4426886b137e5c0c1e693210eee0c2c4894373843e08741b989bf02e6272c0a5895286e705244a9426d81ca009c00c8255017209b2055c3190426039405580270032290c05c802106ea09b41b989cc84db07cc00780cb014241f413643758042087c5ac89ff06e71a04155436d801e032c1df821f043a200c0e98879109a5c0c1e687770f620cec13c97a7140a09144e9434582de068a18bc027003209bc05c42ab8f7a5102109c0e50426087c0108b5913f2003c013801901722714123c245062d033e07280cf048e0e2c1ca8a49138909de0078273054509d6072800f24025a0c9f34247843e00845ac80cf13f225cc109c0e51491033e0678a270722265a067c21f00422d644cd89d503e605bc1ca89b701565e0c4cc80ab001e0efc36d821306da253c0a48991052a26d43d683e5019d084e4a7800f01960efc402855f019f118c4d440ab9362084c4aa91930ab2033c149827704ea02ac1f1821f00422d6400783bf1406262c4a1836f06d60e4406589e313aa2914402896c8427084c3d9800f0c8a25548c980cf079202ac30790990556091c4c1819d28790aae4aa9193001e191430790990a6e25da067c2ab12aa283c13b8a112326033c00786450c1e) (q (ReplayFast.packedGroup 6 0x1dca2b1c0570f4507be02b81ee8ac32cfc26d8b3a89871a34241c4e922c910463f0871686eb1f0cba642cd807a00ec8774057859a104c02b86211e123ac202bc05712fe126476f938f13a107962748d4683bb541cac1405792fe015c3108eb103ba396c7898edf1d35015e2b0856516ba015c3108eb10ac2158c2b34057859a015c3c6879b0d2a30bc209871a83bb15842b28edf1d36120c5ae938f1f360b342088f8f09863de43c681dd0e1e4cd43ca856503ca19841ba8b3b05fa1b141c08b5f071a2cb2330c5610aca13a463e42cd859a19843108eb112ae37ec70a81eb1111255e1668fa71c3a3854166866100ae18847588f15086e22264bf957d1c550b36166816d0676188475885610aca1e6c2b18b5d06ea17142a546618cc2273424c8edc8cc30b3419d88891cbd192e41188e72a990b36325866112ae38c41668e0300ae1bd43878eb71d92547c0228e1492af255c25a8e0092af52c424d8e228cc3192c33082cc91d3160c2fa466192ae23a433082ff12fd198676f86610e1e3b024e6cee3296239fa474c8e90e1e25fe76f89571f663b0424c94b11fdd255e76f84b109363f0c74d48e98dea015c3c6879b1d6e1c4c764938f11d23b8c24e89e491d300dca8f464b8c96222424e8f6491131e342b085650f364e3c4e6464b8c963a3a416c0371111192ea588f6509323d722b3c6c50a950dd602b85610aca2c7426d8b1885b74e9c19c42d78b161b420f5c267088a537a02bc1eb05ae0b2c3108eb10ace015c4f0864b05b60bb4330848306ea046409e81b51c950b6e2b382db1efe12744ab464b859627844f282db1cbd015e2b381eb05ae0b2c3108eb100ae383c7018e0705da1a8c700811929d637ec4bf848280af278475b856705ae0b2c3108eb10c963b344f286a3025213ec02b859f1de1192e4f08eb70ace390476482d70596169402b812913a62e4c32585e311ca23ac416882b1c8e564c18482651fc9192e2b085650c95015e75b80571d9215842b2866107ba192c47449e18ace279c0f545678ace278424c8fb293c3126c2b349db806e014c03b456785b63b8c7f782ef1efd0b6e23c938f29620b6a0f5c1eb0ace3dcc7ab82ef1da1159e4f081eb05ae3cf43ca81e50acd0b5e0f582cb13b60b6416b82d51dee3b444f289e78e1e0b324f2c6211d6219842418f011c79276e1538f07054e255c4ed8ed692af0b2c4ab89d39d2a188475884831e02394a4abc1eb1eae0b2c38785b50a4351fc2c5911e859b15842b28b5c83d7279419d81eb025227820f5c33b0f3607ac16683350f2a07942908e7f0acf0e0cabf45218aca159c19d879b03d60b3419b93bd066a1a8c16582e113d24e3c3c6856503ba4cd47bd8f7f0986255c62c852117010b364f38e41271e15942b382cd13d64ef49ec89d31d563a7c70084c302da2ba24e9c9e71c820b344f593d906764e3c2b282e71dc638144e984c315d127ae74182e71d89279e19d89e713c127a63c6879b0d9e25ec38d49e786761e6c0f5822b066e0b344f2c9e51dee0b9476b49e585d20b847c542cd86764b647438ecd059a3b5a4f1d3c1048127864f08ee91d1e0b8474a49e19da239fc1718ed68273012409c49dbab1a3e2c16a8f5293b319ec9b549c189864c6a16dc5630aca0b6c9aa89c11d55275e07f829e93ab004cba549d382ce05a470549d1890639aa4e7c0cd0c8618649ab49cd8e2e2d724e5c531156927265a68d93166e0d3468f46218c4227242b296e8939315845a5856509be36e24e3c5310a3636fa4e0cfef05e63b8a16dc2db1d8239fc16e8e8a85b73c647a982db1ded26fe2c885830c6918864e089bf0c41270621a843b087a37cc7d649bfa8ea26fa310c9c11f2a3f4c22186211cc9015e029805500ad271600995609383110421d8f94937f158c2b3934b137e3eb42238e5a937f11042218e74914f124c350872d0ed911260b884190892229c45588c708a21df427c49bd8a6a247a4ddc6b90a7e1d4a4dcc7990f16195432889a50e2d26de7ce8ac5071a2b1a4b3c3552102580419a878712cd26d633f9756935b0d6cb6849ab802a4cda4d4c047290d052e3d585410146052a4d2c6c70d7e166a4cfd1c11337139c2748af09333573ca51499582320bf409f49919ffa0b22374c6e9029e134a4c7c535274126363d3861729c1262e372871693134af489e49838866118249ec0cb1279260630b91b292ff1c3ca3f497d8a6e28924bdc5b50da525e603494c292ef17c42f5859a8e7b028c998418983121cf4b2447b78a6a4db2290c5630ac231ec63e81710f6e14824b9cf030866182c3b7496d8c86186cb6a47598be61d624b4d23b2472127c91a495b84564e342e68e4090d321a4a5342dfa32a0b7c8bb495792ae509c63e495789d22ba24aac0df005d254e1d093a092971c9c5034943816e02c42fe49418d4257fc9c3493d84024f32150d619054124ee2da86a10e1e0bfc36846e989a2528c37482c49273096c2d5888f111620ac47789c31f9a0b2c3a086cc926f0114a8d95748b1f163c2e685cb00da00ba2f3c7310ed5161629486430b090f7e0fb83de84470b8411140ed9f8e03b407580550066021c03b956f0159179629a94dc8ae7179c2b985e487bb00d41ee49358b9e5c1a00dc01b197124ce00d968881df006c077493180365e32497c01b2e8924ae00d97849253) (ReplayFast.packedGroup 6 0x2f146f08bb8a4ff59e41d2838b18a52de65c58b7916f549ce15e837ca0d300242f3854c945f30ac64883ab170922be5178d10805700ac45745fd8bfa135239dc6490e753de62988d94966f07f459b45e98bd23de280ad069202a10dc80b5069888a10e48344e75a73e39d49d7849e8ad714bc2b55225823e27a22b5c5310a662f520a2c7a9028a15aa90bd6d7275148063729000a3fb5894583964f199547ee5828ceb069e33228fcc0b325ad399673285629aa757846714b8d99662e346524ccd9986354a5cccb992c7a33328fad605058147ae3dd876e99db33b466451c18fc23b743ad8562a373025c21751b7940e4cea8c9c6a1060902ce05780b3005d2af655e8afa9d9b05fc766518f8d3e51fa5c6c3a5171945de398856295fb2c2429a8afc900b20147004cedac4633b28b8c135026e00ba55ecb09074a2af2766c1e307c605f47664b99873e0e745cc516f980a13a456c41dd807a0772402c8050dc625aa8b6c22b047a256e740895aa2d32bf42748cd2933326640b951658f561d44a1594bea2b309648195155a10e09748b6515384c6095c852515183be02640a6514d9ed62e7c1d18baaa28f23844f2513b872a2e7a811c5352045447e18290c18922248285bc70721112e761c483a1173942ae857917f04b247c2854c3830302288c1bf50a7a3f2430412c918ea14316dc365417782ee0432813c5b7204d427e0128e90a127586c182508993d62692840caed18ba0d0c61d4c8399062bcc2718c90a0f3159409d5075ad4636f42938bd0a0db14cc2978b7ca0c331746478c4d170a40de3d896b0a04f1a7c36550238a822e124e8c9d12e5a166a803c04320d91bb637685d89b3b1bb46ce4ff7878607ba7f7d16f04ca45bc12d91fa9f673ecc8174be98a362fa27d9cfb3206d3f968f8917f04b648fa7f0cfe1204e097c8154fe184b609948194fd3829a0d92148c2912d7d3f0e2bf858b0d953ece12b90589f5f16c49a94fada3ea095c91f4fa784c642e27cec26504ce42ba7cdd5b3087e4b3a7cad23f215e111491a4f8f95ba2b8c1a58af09f17055437882b706713dfe4db8ad69ef701b44704f798f761daa7b9c69f0d4e0c127b5c39b074e0ea45e44f658d560c0a315c6250c56030c74f41578dca055a7aec6eb06693d5e26485628e7718342cd47378e761cdc4bb4f538b6618d279ecc4d0e4e324278cc5cd140e34aa3d7c7af0f4a37ba784c5ad0b62587c8db4f079c3a456277bc09308c13bc637285c49dd31e643c58716824b049497b4ee38b965cb276fc79d03d2135a76ec7e10e25069e0b88725034d3b5e4f586329da304745114ecd93d61cfa4f8c5b713e21b4a764c5b70d9a18ca763c05708153b164bf938487e30fc49734a038f8a280a760ca0704753ade55a89cd03153ac610281b89d57256c12149ff93fe246274fc6eb0ac53a6e373835712d53a563dc88889d1f2edc95f4a6f949e0d0c5374e8b86863102743c95b04813a0e19385629cff08441b2832503dd1ba698f86e8897312e424f4e75893e12f49cf44498a561122093c127005d39ae30287370b3539967fb86ed0b35397e29c8ba09b3b10042ec45618ac213a426f8d9c9cb7132c0f749cb8a36272a52ac1fd14a9394e0b681692045121e49484869c9717f45ae4e4192fe38f608f93849c631bec85b4e2bacee4532711d07320f210dc83a4e1d896612d4257929e8dd71bbc375859a9c2b195c00d4e0f8c16158a705c7070e1a158a36ac6a70da938161d68b448dff381438086ff24fd381e3f087149c0b490437d923c8c7327ac4f386389c071bcc4f34e019b7e1e444b54dfb8baa5b926f9cc7b0c65286e50d854c9b7f1b146a3c7b90ed534ae12088e1029a07ba65cc7910f0e1c5265ac1b3035a07ba64fd6e106cd327632e954c92df16dc4b74c7da4820bcc88c4c7b8fc2198262cc7610d3d2fce02985c12a9d2ef6b28874e97270bac8ca4b5f939a02f2590c09301792be67c887190b6e1f8255ac0fb01e207ba526cab514a604c45264ab5825a04bc52f4a59830e144a24ac01f092929263f085d10cc1291604c802e84670c241194a43823a055a51bc5ab0b5e457a513c5fd09a528963ce878f0e2d288e35382c48a17142c1f1451592521452509c731031528468b6908704c246ba507c5b32a1128367fe965e85bf4f7416f90f0921b2434b194967856e259a505c7bd0a8615c2504c2130509281e033806303dd01f602e807d00b61a52502d5d5092112de012813e894306a40f7449f940a127c8aa84b72275127e24f84a1228528168a8915894071b9cb084a01840e4f224ffc431085e182c28949fb8db228524fcc5b30db25baa4fbc6e50e3527d620784d692f325e40b6816721dd25e681481692031015e02b897893e7015ca4349a980ae26a249ac057126926d602b89b493e3015c64e467380ae19ca4f7c0572e5527b602b92a093d7015c98749e980ae55224f3c05727a9279602b8af893c3015c7d7465780ae195a4e9c0572d75274602b9726939b015cb32497f80ae5ca234fc0570d3d090e02b824292af015cb6f488980ae5cba419c0572ae51a9e02b86a68f47015ca5e411f80ae047a3cdc05729111e5602b94648f1b015ca27477380ae4dea36dc05725f11a5602b92ea8d23015c36d468d80ae4d7a330c0570d21188602b92c08acf015c419456580ae)))) (q (q (ReplayFast.packedGroup 6 0x528c495911e9ceb00a4207909692570d9c081958c8053040c20790870032104c01486e529460d74b69892b0f8611bc38982a30d8e52dc4c4d421216d24ae08180290dca104c20794a306ba00644d596330092135c0ef84d11312040c01486e50826103ca51835d2da600644d59633008e012426b81d703be1344843870d0d8e1afc0db960d0aaa24ac33b828b29c639d2495c6bf0d8e040c8438019054611dca5b9421125526269cf89889c3b50c42748f7f136e4f2c5a249898706542c18242178d8a4e7c6df4029ab62085c70e8103210e54a4ac2802320ee09c2011d2bd004612bc0144023a57a008c4c4473f8e1a1a7c39f50779356011c96180ba9c3b0d743738103210e5614209942f0eb2040c151840f210e248486095d900fe011c23b87d3290e1f943ef943d1c3a12ac22290769e0f3c1c3f255b1820656c49ca8de529aa130aad8c1030826085c7fd90870032447ca5b82a308de130aa5bc6bf0dfa56c413842178206006420986810546085c314862f28a1085e08186810546103c84382172b0a52dc3e9946b2a12160c9e654b7842e1a04081841328d650bc23b421782061a04151840f06ae56e4a5b80e10fa6115ca108216ab73040c843841300920bfc9d282132c2a0a12a5bc35702061a0415190870032104ca108477216e4e443e19615273e0c1414294b713c14d1e2c893469acf359c1c98da8aafb0d940238f2f1fa655f2ad9c5b70dfa1b2c3149546ab63011c7978a08ab2b363c6b8838d1b8956361518365210e26ac00c8049274a0be40a6957d842650d2ab9c9eb142955c69ca8de5809206c40d589f29b3f137c6f24b438dca17443dc88410ac52cee59d84dd09be2d0a59dcd9f09d62ceaab7c4eb15d141f65f184df15a10a4683e8290a7b704c40978ac8947728ec68f8ba1074a34e239fc73f1c1503ce07984b88b9f4f6c2e791c0aad70b54913517985b245e29eac62927a9553eaa791a2977f2efc934556984c6434aab0c49b2195553e24d919a977f12c424d926085bf43b416f4a3b947636541d58bbe94770e7451d554b962a34c42718d349d9b3b340db554997762f1aaa3c7610eb63a7aa92c7cd13d546d60ef91b4aa3f181c7c3551b830e145aa83c047135602f2a7fc79d0f1e1c4a947d3ed0591047608e928ea9d74cdc31b4d9d9b3a030a73acd9d13d212ee49485628973159409f449f9cea127c25d84b8a5ab1f0c3de86ce996f1f0c65b51c986ce0d743e190b38dce1c4a4afc95f15c938ae56f833d15c5253696a894d239210d48594e239c4638ac21f8445227153762748af2a9b330ac2748adca8931694a248224a9a71644216450b8a164892a64d6750d463fde090811d1fee0b0a655ccab09be2bdaa61c9f7098552f67078432a96310ac3b386cca95b3024ae88ad88c131824305868d075d52863dc8714a93b16dc35e801912ee1d5c8e051778f7e45daa4cd6510d3d383e3048e0ea6674ccc3df875b10655226244874aa7b3599c9ec548789fa123aa3ac6cd2f1151b6aeb8ad89d1308149e44a4b94961694744546ba1c25e2236dc6572b961b6a7c7cf8f24434884a34c34f2c9d48869108c60a8cb3a541ae54638eba4e7aa2ec8891d0d514613686fd2381513e32293dea89b00643305441875a0e8469641e589be0792a1ed6e918d550beb0a87c30e324e7c444835ca8530f1437389eaa84315fcaa349d18c6e1ee499b87128cd719ac4e851c9a5aa42c2703c62f1c0d41ce0229072a11f423c02791c8a8331df4a1754158f72381aa09c7c30e2550463dc876c9dbf3b7c7324e9f878a3a7a9ffc8e114894fe615b96d8a7df58345ae53e79c2e4c6a9edc26d12654f661578562a7ab18bc8e04739acce10c421787391c154f4e2e889e6a79b4e1449053c5acce555c2b153b98c063d4a6f0cde118c54ec6373872aa75f311462a838d18e1401e01f9006a0e700f40209072a73f1e443c38712a727135c268814f28a923a62c588e8a71f0e34626538d95c20e345794c11982231546368ae51e4630da9bdc49106014d8e00c975b26bf1f4c23b51c18f7247029a9c1db036d42de38690b6a68f160c31953378b6e1d844f58634a66315fcba851a78dd61dda8ced2e72cbe26627d4c5911f51421e00b9392a10b487c5ae5083a10a421c8ce843d2105421e21a8439210d421684291990886469a8dac1d7036d01f600e807c92970e4c4a549bb875626ea7b5c72d27dd3c8e0fd91b4846309641184073803201ca5ced5b92b892e3e5ce8b8e97333dac5cc4b9d87362e72768c1e91da12ef63368bbc93f718144fd4841909621023d7c7ad0f5d1cd63518f22805b1efc016429980d20a6203cc73500f14c8600c859a92b708ac4ad531787c25e5251ec1f3147907163d381c4a61f1eaca4c51b58c8a46d297cc3a32e29487e90f94a2821f098408752eb8a6e55c2967c2672f41255e37895ea8c07180c4ab472bac8e1caa961c1b3035a26a2960d2f7046e58da95ac2ed05de449a783c4ab1e0d1f9670e87e48e77006439d4f0789623c1a8bdc2ef05b245ea950cda90a76363a7aecf5d043a0cc225cc4a309724a6294ed3890a2d1ddeb238776a52733d46888d251a4e5cf46905253886e494a947c12103dd49fe00c80d29d174114222904c96f349fc5bc4de19d162bca5dccbb91bc2349c1c88d669bc337841ce8d189773) (q (ReplayFast.packedGroup 6 0x166a062c99f018a38acabe8f909c571a140624b4f969e4e826c8c3db03aa435a61cc01d003e5b2c02b4c35803a062c5034c278dd60cca587d64d26092b7ea08863694ef097c1329166937312c42599126936316d42fa49ad940a542a481cfad230d09a6134923f1f4e461a2e2d5e51b21097612e916681f7047416440f181e203ec2b24599854a0f4c14d44e39ffa4fb42a643d381ea0a12134d23f1f3a09a20b5c0ff05210316062899e819f531c99e8fbe818b033c06295e702d61c6435886c50986537437286190e361f142748ae30a620f4c1d1859882d7579c067816b2afa17120b5c5db018a033caef86651202240c46b888309d22bcca5783d315765c4c57140c5818a033c576816d02d205ac38c86c509863244372871b0f8a420462e948b25ee0e8cabf901c82d7176c0628aed02da05ac64689b1019e31ac30d89ad0cca240c44189b92d9a5b4442584e293733234635861b192218dc3d3971f01fe317480b87c51e6e029c5c249ad991a186c53d80a52af21992271ce952101031606780c50e321ac436284c32bce1b9438d87c509c65374a1584e915c5138eaf38aed192231740fd92f92d6903162ed80cf081a138c072801908ee26e406284e915de2b9430d852f1c21031607285db15da3234635960f014a186c332890112061ffc44180eb128e031462e84610f8a3cdc99380bf2171138e06789ad09c6119c2748aef15ca2b9c3218f0f07be56c2271ca7d149e29d430d81fd09c6199453b89010dca235c2e287b7150126b65768c8d14f631ac30d86651206220c3e48c5d0f8a3cdc4d68b850c6e03fc05390b8944b38c485d4a1da77a10524cbd6190549253e1d78f52819f033c4cf43e5a3da30ba067d4d922de033c1f284c2819f033c38c95c50d62253c17a899715da2bbc5718af307a621ec43f88e311ea3f1a4cbc34912f313a462e494f819e1c64358894f12f2265c5764979929e033c38c84e90d62323462e8c910c320e6c0fd91650efa46ca4a7c0cf05eb1f14a614125986a38aa067d16f05ea033c0928c2b15ba30742718a1d184d04964a7812515c60cf456f83c51449049661a8349078a04942b0494f8be6176cb548ee9129e2b8c19e839b15be3a54ac293b70985253e61a8349143a1582067d4d90f8a0f0417a85eb0be617c42ed80cf2c32576c38284c32bce04944bc894f161e2bb24bcc33f09d230ea10dc21b0cc9033e3e283c105ea45bc2f985f10bb625e435887051dae30e45768aef15e6186406795c6987317cc0b68a252996394c81792d9059e40fa512c125098525e63e296a91dd21c5c44486e5190625e45768aef2b66240446b94af2b8d25e619f8c3b09c630e217ad4d905ea25e42748ae3130e2b924cbcaef15c650ac579497985ea265c38285eb0be617c42ed83c112f2253c5778a252c322c3e3308abb0c7a5cd2512c5f312f22bbc4a783c105ea265c8b78af30752130c9fa95d9051a293a4bcc4e905eb265c38286b122de17ac2f985f10bb62bb44d88c8d12f231741cd81fb2d6a21f442c8a2519221af4261812f05ea0a9c97b8c3b26c231341e192c0944b07ec1cd861922ca1df49ef497993622bb44cb870b0e0a45bc2f583c1144a586400d813d13d604bc4bc8b0f04b64492512c3c10be6323457689970e161c148b785f11dae324430c904d02ce449479b813c932f265c3e295da932f2894774916f0bd617cc2f885db132e253c5768aef15c65744579957d0cc1265e5128ee922de17ac2f985f10bb649646158997185a30842719323184e21fc37288f50cc256cc6185259a4b21ee4aedd57d0e2d49668b785f309d2176c62e8c8d19220e6c0fd96b50c3221ec9ef88e30efa1ae492c55d98bd617cc2f8897b21c256e435096072f2d4bae32292eaa58357643304a1d881a528a092c5f1143a575408592f7024a4b9c96095770ca61cdc31055d98dfa0a6aaebcb272bde01eaae8d32310fe23d4ad955b98e161c14adc55c79e6e2aea2ead2e7164e134426985d52bdd50ae99192f9a8564be2ae2d57d200156e6330869f12f5569e1e083c705353f1e1d495a71f8d56ce30c8664ab632aec71c8ae2ab4f1df492c558d821608ecae7823d02a65cb2a65d58d067e532aac6cc3d0c323102ac2caf315de2bb45738ae30c32080c32196a6aafb1b942614c7d98fa45faaa4c11d058d52de76c8e39017d51b6a368bf6a47f42bc8bf8267247d50be162931f1e8d4f1eaef95a6a6c737b42aa52c393c20b242c1968a9bdb4f1c0df4dad88e2357e23782a497d303dca8343d5ad6a0f54afd8dec946328c42988be89a33357c6ca49ff9a320e346a749f5870e0e7c6ba47598e6e0dfa14ed5491ad60e646d6429b853611cc14e402980520f141ae83650eb20bfc36286bf02060f1c4d590870546076c23781e903c61e74086809b036e15544fa84650d024e144ff943c8eb300a41e2836502061e741e38975054500a60818029054a1d64207836529464af62378b5c8eb3040c2078029054a19dc232846f0d0226ac97f87590d0e1a7c39c8e0b0e0e0a4460184d12c1a13fc73ac91922d11d660818029054a1d64209974f053639d4adc83049ceb0be4860492b8d0250849b182a28053040c84389ab003200a41b283671cea11bc151892b05f655f483b8270a1971274944843f219541dead986c12a7d24ae1b3840f06ca) (ReplayFast.packedGroup 6 0x1ee4a0887e10e261e4c06189fb050a163c151817b2f2508e6909879b06ca006431786290dd609bc96b8339047224cc06186af265a4b1421690748473006411c823711c25e4c1515075a712123c2c595e102fe5e4c151823525d110b631786290dd6528c03585d7005e23844998099090e11542164ac9959250443988bcdad4641d2564c85516b20d949cd95ff27c214bc2998bcd09ca2b229f0d3e10a7a13745f1562d8f1258b2a18c91f0ac14e3e9738b5ca56f27fc693495992b20de4354927b24264adc274933ca56f25641bc86a924f6484c94fcc91271e3172842cfa9271125661bc826f210a06fc08d9213253e1ee41b3921306f2421413781bf02364a7c3dc82f912b14a7e9da88a692b30d945ae93b712b22662842c3790d5249ec909929f210a13a44db508586f2484c00c862f210a0d741b396112822030c39894ed26f2266294fc3790d5249ec909963d28611aa67fe965f0d510de61bc929f09324ada93dd27b0962498ab1ed213210a0d9c09e94112cb225c2842c6290c5e58f4182962b06ae5b8c842563d8c5218bc909801905f258f43f0941110963d2ab1ec85506ca2d74affcb5913320a24b1e4ba1abfe14bc2998ba0abff2e9c29e8d348d530dfc1be86a92bfd59663998bb8a0eb41d4291853d17cd3de62978f78ac9f05fc2885649a8623ff4b60563d82e6055400c862f0c521bac1e282a3042208dc13e89330aca07bc243818a884f109c23b56398546527423b56378e661cc4b518bb8ab8b394c23b5213ab8a484ab12d625082958b63c887991cc958ae17c8a0d093d352629785231a9158961fe8476ac47255c5ae5571837e4334ac75213a4260d8c14994a596ba4edc23b521387b20f0400c9213294a18bc314876d10963b72a52d4a50e1255caa52c7130dca120e2418adca4270d641ec83d704de529416f917b027a06f40bf8179146a229c7d49396a2f745ec90954a5941a127c09e90cd294954f61df97988f3755c42db879b00520f5c1ec96230ae254d43b3953cac470f043838fbd13d610aab0fc6431ec1586e69c8ba10732344ab08d65f1ffa4c4ab02d071087244b27ecd5f70ebe3f64161965113dd3f661c190a903c259447ec55f79f52154c7fe82c2aae300a41499087050e0f641e0879b2ae25e0ca5c8fbd081e118ca518921091e3b142a18bceaae300a41ec829307821e6c7de84132ae2421cadb95eb860a283449055b7ab6e0d8aaf4cffd0aa55796b288f72abbf077c9ce55db887246aaaeccc2d185629b4606897d16e946c63018a14a2f745ec8d882d5245d57463c887990f3a39927fbcff705891e6e014879b081e528c1ac8b5cab8f0d54014549d9ca62c9c3e9479b8052040c207801907820f5ca4e80490f3626ac9ca94b903c25c4c0bf8477169211843cc963316b95276a4e95c586b6267a506ca0d2a1552761b183d90782104c081908708ee5274adbc7130dc21b949e6549d8e0e51ac4f5949cab6724d42cd5193acbe464c2494a23ac2a288c16f52b38872111495953e19b1e4f845e84cfd985e2c5c1a78d20961b33d467e834d16192d7e0d78b5eab5b06cc0d689eca1ab129c21b844521a9284e11e895b0e6608ac740823d04763b044ad801d003e284a95dcc1f16ea0e2c6104bf99252145a35bc6b717f230ba936c437225a129c936510fa57631aa662ccc5123e334a676c53f17092f165e28cec9b5331c429f8b7c972b2a140518b94978b443c6d483ad1789443e1d183a117dd0bae14d867705090b4ead681bc85a30b4417582d3221d0b4689b82d1243138ae212854c9c0b1a9c181478d8f1a38aa56bce0515ae2b1a702c3a11c0956c635197a6ab5b4b147bd5585987630ac19f8aecaaf34cac53b445988b207baa9cd3851935532e62e839f19213e0e7408f832dba3b4a9afc7ab2f1d2b5e1d18ad6a5f32a04539838d14e13f86bc0854a8e771b8c39d4fb39fc23eca537ca6f14e529a6707932a82a7054c5344f659eca2eea92dc5fb25f13bde0478ef6954706d4a0b4a6981be5a12530ca691546298292aca7314ba0e945405253805e036c21380989fcb079c8a84d939fca494c6c98b3ea4a70d341a48da6a16b4d7c85a8443088a496a85ad0b9088242d2922d3ed1ffa5bc2886d0d71ffa46e216cc2d905e244327f2cc2f1a4e0d3c58e4d9386962da253bca77248a11049294a77a49a496c21a92549207240c53b8fe48bbb17746c94d9587520e6c6ca54c38516573aa15d55f257d4fd6539888514f521d6164950b10e91c6e9fa87c10d0a1c6c237957ca7eb11bc4cf53df98d631549e58b7ca48b492421d9244a71b273405d535fa49a492422390b0a67b4e345715311af4e049225dc6e500f658340f484baa60b02ecb0152f98b564c4411452c192fe123292cc69f2ee930766118c4516fa31c44078c6a97770c0ca9c8306966b04d43484125824a30724dbc9b71efe2d141c58b34853b2eec14e4c35803e30d27d3cc071f4e302a927c7670c6d405e07f9016818b03149bb8daca47f11bc05f94270c6d47b627f8562a2cb29fc2758a4ea07f2b942758c6ea05f256c8db5017836a02fa7ecc11d05893f1e11a829a8e771e44370873a80db10340364fad881a4d7a7d3c61717fd3e764dc911b096a493a062c0c522dd3c3e419859a90633f64ad68831014a56da729c6591c6303841424e2ba886))) (q (ReplayFast.packedGroup 6 0x50c44fd44b7878a01b4106879b003212dc1ac86e7054622442388467020a1674344c5b30c0617ac8d88bbd18f5167620a8f4b28423a1476344b780da08343cd84b728424dac20a859d08c615bc3444c3982e62916b0892e68d1350847d486890a8a2244205848d0026007c09f89209123255c35492e68d1350841e28553027a3ff44ab840b0b5f30e4490459d8a963ff4b1144b7878a1e6c00c862f0c521d7c3b286eb0ac6116cb21841488db005425b4073a8b21674748406d80da0d6c1e0820d00e616cc9b59643236217244f3429d87820a749b1407380da0a1c3cd84152b9e08341ad835507b20a4c1eb83c1059609bc12a95eb05f201cc7d4829d08c62f3c2bd846d28b24eb42ced48510a915ee9cb84ff1eae352214ec4771d0a0ffc1fd845d13c901ce00c862f0c521d7c22d8e6516ba18a422d8463284e01ca117c3fb16b901ce314862f003224d4732893308162754af2406d80e60d5c106879b003209bc11795eb05f216bc14e8a0f0e121c442bd81ab026a04dc42e8099005e55cc0f4806c8af70a74ab98555078e11c4151429d803257ac2d782cb04de095420a94ff2c2a5084344818d035604d409b81b1148a0a7450480570532102c151802f2826132c07280810a960fac2ce88912a9e1f5c842857b090e434a448c5df096212642bd91ac8d1327542aa84630fb2504a2d7c22b187e3a040338a4513a90faea10950917f108be0398357041a09bc12a833b0c5e18a4af582f900321f84b6989770ebe1abc08d86890bd6396c3a086f50596183c2068f21054609cc1e38e53289a11dc31e856f284e150c9f2813b291a00c426091950b5e08bc94395cd23c108be1f5908b0452208497e87d110a2426c98d926b2452481411792a88b5f12c42d791972332458c8b5931b112223fa2d7c5af1dfe08a2790c7e10f721d7c23885d127a63b7c0029487096250f47ea84391ced3a7e6c28da707162fb2522c1b11489396e1158e8127a6279c13f82a2948b06ac42e81ee88db11b4aa787d71efe2efc36bd085090e4a6494892270dae480a243c49b252a1becb6e446d8bbe12c424c91ad2d664ab21e8c477053b0ffc22e8455148901ce1e8857707a20a74106879b003209bc20a942100e6447c0d881ab026e21741b283c500ae07bc974915080e750847d484150032100c243846d009a0c14490807311c2597c2448209040a45ea236c2f908d9121e9a685d51e42573c13e95cb060a4b347f5939687a30a74106879b003218bc314875f0eca0f44b218e5a87a3006420a91c52376447c0d881ab06ca0f1474f805707a10a7600c8487060a25c4490911f0d5228343568321273a24cc14e4487841a1e6c2438577082a50842a9855508e2118c2b682a323a6275420551d3878e0be42368feb964e0c9c2ea823f23d9121e17c820d0f3618bc314875f0eca121c8e988e926d64e247f58832a3a71d943af801923a53fae00284b109323faa117c601045d474e1b289d507a23a7a8e2cb27047e3a7a243c20d0eca1d7c314862f0032121c9b596430b963b7a243c0190c5208343b2862f2ba21e6c20a84011266121c2a6847105460f1c4f3823f2377487c1b2519596fa3154b388c6ca11712c4aed908a8cc7198c8ee509b8962426c21c91e8a31720b48ee517b8a9611dc0a99252a1c75714151485d90ba1e141515085a38a474c8ed96ed23753f6e2e08fdaa0eb20cc9b54e5b9d3e0d922c9c42d0b2645ea58cc4dd09d62c62216c42d24f5142e285879909923b12285c9eb08b63b142858e5aa0d7462c90782dd24d1342e35593ec99f7349c6858cfb163a3c8c6a6437b83de0decaa4414d829a0ce2833c73129d940f60cb90e29eff09dc2d785a5254536768ca94df24d108e63c98d9c841b08e41068fbd284e3dfc8e48239041a53343c494271efe53547de826f041206f496b81bf00320be409b88e106ca4f0419c5035985e30c46168c25184630a435a8594927f420c3eb89c30452169449f4f7f8aee1f0c384857103b655ca6c3c37f06fa1e1c6b3c1d50ae127be16089ef0586047422f965088d711ac72982a29a9325fc9c44a35a0d640f482b90350dae419a106c2391f7a083224fc49f0a7e14f4638449f971614ec5be420d841a127c6a4961106f328d41bc4d49ac5634ce15b8ba0893f08e424f83670f8615c409e81d505be25c41be92ba97432e845bc842c97432de493d449f860a083411c8ba1146a127c2164ba186f249ec24fc6a9053a1f0c2b881d7210a1b9403d840d0e250a764db84eb05390b6e37582da841b08e43de876d0e620834b2f849f05f204f2106c2390f7a1db4317801901862e841ae9379041a0a8a5d0c2390f7a1db4398872d060a4e5c51a82390f7a1db43968731060a4e5c1bc4ac9a93a0a8a518c43d0886497a4accd491a66146c69a4593895612b4ab591a28473256411c921306ba0d9c2c9961114691b6614282a28b2710b42c986d92f4a2b244fdd2b71ace0e7c1c38d868db304f416f8ba08b271b9c13794111e9658dc36c85928fcb1f844bb85eb090d08e64ac823905f212ac3f242398472484c4ac89fb2f4a10b45188ac98a625372518c4ab095a480c913836b189927ee2169649146214cc7fe84e91efd08e61828959085a484c11c8ac8885b12ac2569268847318a4317830524261e6c00c826f25ae4b1409a81370472) (q (ReplayFast.packedGroup 6 0x3ea420a8f070ada15bc19495d521810ca61e2823f06520cac13e837a834f0fac7c78a450aee04e40368fa9034e26ac843968d058a0b7c61786ff144a348c53041a787d63e3c522813900da09bc0d3846b85be34220d3c26f1f1e15dc7d49421058a0b0cafb8025003e3ff41208b4908d6069a1f5c13900da0c1a168c2d12cd506161f58552827301b4522857713960614a158f8f08f6046496f8139002a10549d6894d14761bfc637447b80da45d46178d871a9106164e5806d148a0c0c699806d0606046415189cb148a3ea45dd818500924e94504878b0f2611ec2b84185948a3ea40368bbb1ffa272c137818516922b244888577034f10544a681a718dd272e4e5813c94cf1054231840a939714645228577025201b4307846306060a9c08c8d6b056e2de437f89cb14ce325ca4d8a7e9ad70c0c7d495e9059106169648ffd0ae2076423194590309352601586fe948b291468bc06d26ed29165228d1700da0c0c6838a0d0fd1345e5228d071221291603687bd003209bc7c78d0922ea18bc31496111a2e574452284d503be075c0f38ed121ae47d268bc13d18fa2cec1ce8bbe9a1330bc09e8d091a2e348e5ba80a31845345e2758a529a1342ec25a906e948b291497b4d0780da18bc31480190dd659ec49982a30dfa08dc5238336961b2c341a78b0a99f32e7c1a78ac099ef34a41a78b1e8cd719ac11c96071cc9320608e82c098cf319c64084df15e1319e26e956e986f2c546838d1f19ee3c8c69b4be583e6028c9ab4ad3a69e4ef414245af8b5e2b4c26f8be5071635f204cc17b0131304e1e2832313d52fc66a58d251a122c6c7918cf8974b54943184a9d9a2e2e946914a679af235ac6c487551539272e5338bc717e21d545ef4515a91a05fc28a4525939614921afc3c506bd09de7bf8277234616848cf4b19963230ba285c11f0a152f56aee8bd52bc524be00c955f125d2cce2758d9e95a72ccc5694a5789ba295a5eac27523652d063c2891696672ccc5a04bbf971213ac55d4bbd8efa426255cc6431559149655c8525156522ee931843924dd1bb637688ba976704dc8a34b35891a2482520c7ad0ccd28765c480a314fd15ee4bf857a84970dac12549fb841a2efa4f7c039008640624e9cc91192e13b457949899f5250842db975b2d1611824b8c0b1016e00ba22fc75b0ec21b0422f496384563a0459a40f1a57e03c4a154955a526347a4a2d4990da114569c4948d0b16145248bc1e103b206da47dc45d0829173e2e7841491bb0c84191837b86f60f8c0f747a597062dccb148b7e834f31945be8c6714ea31c46348c6d15ca30dc066864303e61e940d348af87de3efa1b9c463143900ae45790d106e600aa457c373115e434245dcbd507262eca3f2d18d259641ac21c87e505ba48423cdc64511b91bb61d583911ae91abe01090928d13036c4aa45cf93d6116c2b145c38eae101225fc78b12c5116608e89e083b71e244a2406d8b8601b422c87070e1a1c3c3cd833b28d610542db801904de18a43b3875b0d7a006c2e78a2d07c610041fe83c103b600140bb81bd097e15c423c8fc927bd170e22c835b00da1b1417f82fb05961c1c386870f0f360064137833b0b860a8c1e389888b87402437a84712f12485c4f5882f1c3a3e0a2d7ca41236511e6b29945888b301b42db84590da223a436786290f360d9c1e0828718b2116c20a445980da11e400c84712a7e1d9c7de845906c911e6036879b003211e41e0829307b254fc3ad86c1126620ccb12447980da54fc2db80190c5211e42e8954706c9101620286ec897f12349c2909f0a1d12de3228643182511e600c875b0d821d84871845f92b624ca22cd07705450f3e7c38458853b19141e74079aba21352036c4b700da01e4143835c841b177c24c84b108724ab203cc079096e01b4106879b08e215b423182a307820a74a1391b1082a0d8c38987d90026007c09f95b6853b01e423882a3078208342b784630ada12dc036879b00323f644b8813d0d1210549cf871306fe16bc3ec407992e2083400c826f053a16cc388840d0e1217ac03c845f2362283c2a58fa92d16076c3cb8e7b09764e24766445f80f225c414e85eb0e12103438885b3041a006413786290ebe151c499845f03c6076c3d081b71dbe08b4a4686ae88bf00644b8829d0bd624cc03c9461041a151c3af818d0e121c4425b85db00da146413782550c1e1a345de928b089e119c15183d713de117c357932508f2077c0db812929b2579c33288fb117612fc25889d30b86367225fd06b097e0bbc8bc45c38b8645cc8be89172355170eac882d5111e47bc91590ad0fee170a4e9c4b12116274c16a92752595274e915843921591f9693a90c680f325c414e85eb041a12dc03680190aaa1534314875f12663ff403c94ef0d1901e62d98019177a115c03c82c10fca04f416f8482853b08344b884b700da1e6c00c826f082a5854a7f93d506ba0f5c149829c88bf0064317875f0a8e279ca30845f0eae27bc4e986ae92e312dc036836291230f1413e83250b3b06c40d581ee896f12dc1448287078a01b410680190b3a15bc44885b30c0610348d886eb29461d7ca13854313ce0a043a796bd0d5e04f48604891841a01b425b8287051247242cec3c50a320cec23b90e301c219649db831f064e0c944f385551d0a5e940f781b112e2) (ReplayFast.packedGroup 6 0x273e3d389ce908b2114178492f9e1624ba522c0191681117e10e845e848f05fc123465586ae4ec209cc1391985101632a840494571f0c4fb49fb878245da4e5c26f0d2d264605a8e8892e7053ca44477b8a322462124c77b0491257610e8f18929f0874695493192524a72402c0fd1d6d1f5e0f9940a8c571eec3154785812625ca375c5b712611b5e0fd930e8d5b00644024663805611ea28ac5150b064e2213bd66904ed121e2a48c2e866339ac9f642bb85761bac19b86fd148d0b063569155214d09de25f964a84bb46f4815422f91c206f2106c3a7171e0e3c5d8413987360e3c1d48d6c823b0464ae08d0b058101ce12e90aa8043047409c82cb00424cc431b89bf12ba0cc405f822f0e564ddc231978300e60be49ca89d5272e09049b58277041a40fa13bc0bf04ee2ffa117c021066204749ca894f08ee08bc20a43ff80321d3c522425d84c60972198c019004218dc998811d12ba1efc1e08139040e42f49da829f06620ffca138476886b098cb4b8257086a428a1ffc7850fa60fec1ff8bb2841b27ec106954f0fae098c24390952dba433a13bc27713f60834aa787d70dad047608e80210c6e04e41bdc72b06f60c12267c4cf03dd047623b8139060a0084331895d06aa0f0499889bf053e0f5ca4e80e1023a26441984663860e04e2243c487041a12c424c8f152359121e331954f090e55a2190d6e706c104e619081390279257601082a4864300844df863706421cac15283c1041e4ddc1b1829f1242597c246849302e609f408f437bacbe2482190c0210c6e26fc1f282df05e211dc1b1836706420c8c3df83c1053e0f5c32c80e106f5048616282c30242435a448cb8f1a2244ec652472b8f7a150c9534139804204e4395804b103604fa395c0210272206c4df8637054a1efc9da84278926248209cc0210c6e509c0108637054a1efc1038cef084e26fc39592d703b64e5c09c84768e5718dc152961906c60a7c44895c48d5b454c853454995ee13b465744278a920d8c2134549a36a245c0df8021137e18dc1e2842706ce081c5009549053e50d4193827f13cd109e01083e9932e18da010c06d004104e6b4a8b5c804309bc1f4842702720a741818307041200849bb801910ba0a8c1e386ad0c5e25743de8549097e2782356c307026e50847d48bbb27da1e8c3c995ef1411109e137813907d20a7418384270605162e96292d71ef606f2213c137041200849bb801910ba0a8c21380730c0e4b4c32c8794884f3f9404c9437005d0fa609c84272c321ab414e81370032518418183e913962eeca85858b165258e4198d4591692196419843e987d2109e356829d027204d409b801928423ea42138f37050e1e243c3826f27da15dc5dd872b1fca0cdc9e0933a8e57081c1e0860725a627cc19444279f521ab414e8139026a04dc1378a2b05461cac21395088e574b5c9628019013200bc395943717751cae18182b72c71109e2c092d71f52551418187cd284204dc9698a6117762b24a558337046a109c3954ac9a8b24df432c8e310656158a530c2b727da3ff4922879316920cc61988e30945709bc7d4829d2a8a1ab409c8135026e00640d5854b1ffa2eec51585b31bca0ca2515cfa9284254245d289290de24a72356c307053b01b414e469184563a04348429d84de0a74356813914565214231903494570a741f24331803a090214ec1390d5a3ea414e91752b1e05f4ae093ed0f221e4c19894a504121e540f3947686631ab47d4829d22ea563c09c93ed0f0e540214ec6ad1f5204e4137829d050e3e3c19882092f364ac42498c9a86630bc41f2429d827209bc8da82f10d5a3ea43078a2b04124ddc9e492b1058e0cc414e48479a72347c1c68d12853b30bc2758b1316162c7c5918b11071a0a72198cc2f06822a8467b83310f5a08ac4238b0c85e30bc41f5c3eb14c22e4c8784a6185ca0b8c87c42f198fa4ad48c482f121dd28ae09c86ad04de0a8c1038dec8d5b01b409c942707ca28ac1f4446b8f1257421f4c1392c320a8a09cc6ad08d60a1c09c806d14c23ea45648ba107d23ff4ae0855102164d541bc4ba1983a563c8ba95d8959329847d4806d0d5a11ac143813915923ff42a88f0695933074aec91750586042c5ae4a6180da1ab42358287078204e43df86290c5e0f6c0ea81d721ae298400c8ac90cd72d74ac6866a959317d49d388e90b923b8c19b82c309170b7c2454a61827a1ab603686ad0aee0c1c09c8477045e4e5420a46ad88d60f6c0eb8d910c5e0c1c14386ad0f223d9419b93a7274a573c20a46ad88d60f6c0eb81d51b2218bc3df8287078204e400c86ad12662eec377895b066d1ab63b683030d4e59442c586ad0032115c5fc854c948b11dc51dc40d08c1272e15c82bb139511ae151813900da11ac1838a25145745d423b8e5316ba4edc98f85d4944b0c1c1f248d98a6e5572235c13d11b211aa4e5c62f12661bf411b8a0891b304e40368303056e341c2aa8ba088d704e49ca89d5187e438a1f5c2e705c20ba489b43d194563482194c01907a2105209ccd170271069e01586a9193504e61f58f8f148a04e403681a71356421cb4682a308d609cc7d482c71ffa2d2423d8a3b0aa625320d3c1a707d604e4036832905be4bdc58c4329948a04e41f581a700da0ca223dd17f215e44648f8924111b248da194c2a30aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c7114495892a102a352c47308ce1054998840a8ba713242e986a50de530feadf85e2983b23a4a3f4c0fa9763f825fcd27f0b392f564df93311c052f362dc8edc85c32e84170960297871ccc3de876a9767177cab048e19902570435583828da71c6480086d28a1b14345d091a905aa423a286d1a912460f8e80a88e0812f025c28683e2948f1d9c5234b999e124d62035c21d00d600ba309c6131edd1436286843285af15fc16b450f8e62143a5c9c27f1d052e3623584d8910b2e644424331971a0cc45c94b8d9a72397c69a4885910a2e32386c70d27422dec6078c5f25d63152282c50523712ec6959843f25192e4665d839117210bbe5d0892d05de46a25d2cd27195e0e845d34ba19f3656ba106c20d11212e4e5d585371a9d2d7e694891f1a991c365c28c1518ba1c346464a9f8f2e1daa386c64527d109d613a870c947309d451c81f9153d2c666468c6b0c2e324257cca7514fa185c5404a559bca4f3a1c7c38f0752314a4fac9f51a3128e613a870d167d27c61c483a318a5278e12d91f692c307e4a9e49318a1210ba495d0651472417248bc441086e4522470d06520ba10fc80946e9a9461ba2442d441229921767bc92a08e1b080452a466b9952329c64c8cad2c52328a14ec0bf00962d7a136c29d04da17cc0c282a5053a09b40c283c10be64ee2136c66b10ba0a740c297a904da1d6c383870d0b6e00641e089eb1c165144324829e90c727acad9485d830a0a7433597a90e0e1c342db83c106b627c476b467f88de18da335c29d0cfe3d2c33586e504da217484394b92799217614e867f1e961b8c3dc90b30cd60d74372826d29e2105442e942714ce083c09e80651c7a248242ec29d0cfe55f47a5467f8d0219c60c286368cd71a0414e818506b60a92331cbcd05810a7614e81852f510a76335829d0ece3ef40c28681053e0f04331836308ee4cdc1938e528cc719ac14e87671f7a06143408663053e0d5433889e32b8919c60c293308cd7061434095030539198e1e093331e75195e2ac855d0abe37322b5c56b19da3242313c01b0fc2195a2e1c1df270d16be35f89768afb126487a44bb86660d02093c8e1024d11ee973963488bf532c61543ff9af6137c59843318a6a15045d343299a3e221469a431999f230ba17ac2f51a9e14ec69a42f58a5e14c469c4185830a0706340806c834f15f418341878c5231ea0c2c1850cf6061c010857713b21d6c3b085c90cae554c83a4187830a069c00c85eb030e0f043e282f5030e1f1499a81d703aa069cb898287078206142f585b30cf60064183830313aa0464a03896103825a2c3c692c2830f06142f5867b034e006415183c7030e1c2c17ac7052111061e0c2867b05460f1c2f585b3034e00640c381c18c525b3463d4187834e0c1c1818119030a19ec15183c70bd616cc00c95091f5a18c43e1942925863ff4a2183310aa6359a0c2c681030a0c642db81a7003254fc3b386290ec2117c360818726ee0a8c37e828503b215c20c3c5b72a7e1b045ae80190b36170c23b41858d0209bc0d3831907fe0bd40c286c52f1250840c387c30ae232dc0ec89e321b9061e13781a707fe0c6417a8287030a1b1418085b72d16542435f963903820ae400c804d082a0ca4504847700d6061c9db97010045061636297890d7e16dc18086052a12508400c847b145632dc24889e321ba078448b818488f700642aa8931236a5de423b42f585ea0a8a1ffc3ff05eb4ddc17a43ff834e0c64362978905fa18142db950928421afc37a82cb04de095400c847b0dce32dc97b80832f4e0ffc9c481df274a1bac431447b854600644f1963921ba28ac06e885d272a299a1ffccb725ee24c218cc719053b1a0401041c1881e24aa0d3c1a70b6e006414e831928ea0704314875b0ec20f6c1e0828726ee41d40eb866a863319fc316867129660c6495e41c1853a069c2db860f296251d415186290ec20f1c1ff94cd0ae2075486b813d0ae2075c0ea94cd1f1e006436881c10d421a8c34f977109aa18f458c85af24110ffe15183c7053a069ca3a87611f1e16dc30786d10d3e18f45ea429d834e16dc00c83ff053a0f043e2946b0c521d6c00d87e1106640021ffc6270cf62be214ec1a70b6e00641ff86290ec21f8414e43ffa8d6069a14ec01928d60a8c314875b1c29069e3408019053a069c3e283ff0c5218bc20843ff853a069c3e2933503b24ddc7d487190be254241ff41a7853a00640d386290c5e1ee420841a784de069c23d81bf1f520a8c1e38273053a006438c8ee92d5217c44bb95091f5a1f0ca1490a9024a198a23dc1a705460a741378fa92842006409e92d7258a11ecac791750106049438c8ee929aa17c414295092bae2534aa5447b86624fb42d98cb8834f0a74151826f17261c6450780191f5225dc2f88ee9284209cc20687d308ee1f0c2b794290976049423d95392562069a5c9c29d054604f438c8a0f00323ea44bb840d0fa611dc3e1854528524e5c09287e89683307c618838d184116be2d793d726ce137c588cbc30722358a0a1c85525ea050c5a44a358b4a59fc2f1493f9fca2582431c309066a4b5c5e68ac9146a50f449f816d10c524c62a585551d0a39ec498937a961b58148944b0b837e4b1409a93fe959325348c294df2491298629785230a7637aa523c6290eca381a315c3c50c55) (ReplayFast.packedGroup 6 0x1b62309c7892ed911ee99482470d0a1f941d7932b0d0a1f944748247016a4ca4a138477081a1f4c15187bf0ed61e449f7441184fa2572123c2470b6609c2123c2710d0a18ec2fa85cb0b92590c47493a7075e10443078cc3030a58641238289272e11ec21589e71a12184c002447b82060814b0c88e9284e4b5c23d8337026e04841a08c1d22ea2e4231dc271030a006413886290fc2330c3dc8685040a1c5c3dc80190ece1d6c31d81bd03c620ca48bc18504e11f9600c8d3288231f943dc81bf0d0a00641388629198610ac20847e5837e1f9434285f52c8617244f382708fcb078c9a9476d8ec61d7436288330be91c0e3b1875d0d3e3c3a2e9c7b10e05173eb068b348b1f014c676458b83c205e42c74587a2ae245c89e843b2271159e889843722211436504829e8a174d2407f81bc891711c40c2447b8032162a22cc11515690fa63cc87a1097e4cdc9fb43618c8635aa13bc5470e621efc3b6402d805a09b413b42dda3ae458416e91c284ef1a042db85b30e320084016c103005a0312069d38506f100b634085b70b6618dc238802d1e96267a016c6810c6e569c01682770b0e034c5a186f106c9034e340863708ce040c2d98415005a0a6c13b85d10afe2b4a016c277020616cc06286810c6e03fc1b080f5051a119cb34841506aa0d6c10583c10b6e161c016875f27a62f5414c85d3080607bc069951f2a350d86286804c81a71a0431b85b701a609dc08180c5051a119cb3480f5005a11c42a6402d8f7e0d5410583c1005a116409f830484ef040c2d985b704ee1a0431b8765084e0cb41f4836301a603d40828361051a0f043af84710b9e1bc4191848a87d3109c2d985b704ee1a0431b8765065a0f044e886e508e2130a1b0c3c10a1a159a196c36721660d7213bc42704ee16cc2db939f0d022b7a13bc5b7065a160c2d986810782082c1b183d9051a03d4081857f08ce105431b82772b9e142c0ed88dd08f50cb607280ff06c21a042d9842706ce0d7437389d081a71a0431b832d01a606fc19680d31b120fa434085b70b66161c2c087e502064b4c0ed84bf1e96031414d836706ca166409b823516151f9619680d329b60fa2213c10301890d862db85b3078a0014a7f834106c2341c685432d81fe0fa2069c3e901fe0fa407a86810c6e151c1f484272b52034c2368b490b6616dca138583272e36443af8d89040a07bc1968f4b09c6563c3f2432d8b6616dca1385470b064e5c6c8856508da2d24a96875f0eca1e640ab832d0fcb578c1f28c7d112e0e6c3f2432d865a5702069c6810c6e0fa421395a9026a161c09b80d30b6616dca1385470b064e5c6c88d8902062fe26c8c79d03d253fcb7b4bf98c6e1744ad4875f0eca08149e98bf91b2256ec0624d919b220c0c65685989b230cb422c44278d0218dc2a385b70b06109a6c4c3e90d0216dc2c180ff1b1218dc2a38d91084f06ac0bc84269b23586409f95a89b130fa408180c5027e06fa1f4c26d0d020fa246ec8dd1fed361e2c1857f1e3d35f63b390268afb35f4259857c9afb466c24e90f28cdb1eec2da875b0c4a19b462c8f0e82af22240ab4d7b89fe48926bcc4190ff222ac9f54d7588324faa6b6c7a70c2e531a4c0c643130135ae06681f9069e59bc6b3d1b311021ffc45995c901d5358e303940e827f04fc1ad8bf588e2267a1cacabb15c20e5456c413f87821434105813e973306d4078413f827e03d42b249198a1a082c1e084b88d4b509c09e450d88ce1a9402484150a1a2462352c293051a11cc1f786a515b2301c5fa8471180a1ecc0fe846717fe300429792e28d4b012c0248293081a004c2388b990d4a0a425ccc29300960f042398291173227444cf4b998dca267a498c6031be51436025804905260f042398471082a4ee428688e1852258c2286c2930096012423983c1082a4ee4009828d280e11c423381e703be0f6400a820b06b60d642f585f10e1e1c2447093d905222e6407289310a1a45a2498ccaf09d22bda48cc29300960f042398471277224641ac94a3052228ca48cc29308e60f049dc820b01ea07bc238804b002a358c03d8ee309ae134c1b185f51bea24c409b89189ac70a4c23983c1277211c402582910526300a6a7d64706661a8c2cd4d4998aa2b941a48c229a67212c6a34d2b8bf60942694c62124b1348e9888f8e9a333ba4b214d17807e5244a224b4ba0e6401a59bcb371b1e07ec5a54b3784062cda689cd8f16960d2469a4d0b800a393476796c31e4d3426239842b13ce0f14aa283409a0f39342218f6699f34b6c924849924ad33de08f945499eb1514a664cef807a0892676c0372a2d188e3a68622940b28145064cc38c5a01b265dc05b01c531eea13867e9767505c55194cc8bbf177c5d990d284bb402c12e826322b1067e0f980a3033d17162e2861d18f532b65038dfa994f4f1c7d348c9919223e2652d1d51062499a61bcc4d18e63054b148c8497e326645ae4b9188e62e4461b8cfb0a3a2fc2589cb13163a07ec6934bf9840a06f409a813717f124662aa8919112d326686f929708724aaa640c0a7025641c263ed6311122300a63dc61b1b552e462398b9116bd2c4e0fe82031625314e6578ca5194e26f46594b9188e633ec48f8b1319ea07f4b044b8f876e372430c8dc691231b947a5420d971e08345c888908ddb1bb4b0d46f387c6)) (q (ReplayFast.packedGroup 6 0x6149198223208245f401b85ab04aa022497e882104520b2c16f8b0b244d02260548089246203cc14481852466022c85691ef0bf609541398f4f11fe093c915808102be304491343098152022491880f30512061491982232082022c856917d006e47bc2fd85ab04aa09cc7a78887111e4bf441588ff049e08a4915808105be057e0258cf1035e06a420840a981e63d3c10e827f011248c42e680a9020248cc449827d011642b4184922701fe057c0488f4f0d2a3042184c0890d0a48c2173c8ff106a4b720afcf4f156a5ddc0f741018cf616cc49889d88117013c59a408981160224054d1ef22fa4864181917504ae2fda045c0f305120b9c111904101e647bc139825522fa564c41092fd050e02242fd824d06d24864181917516822a7c95d4089a2fa088c82085a501e647bc1398f511e9a02a412a828b2b2601b4410923325fa17ec598824f0016022c0448ced2c7e07e40af8816815347bc8be8309015245f4111904101e647bc139959310424bf43e888ff06a248a40ee95fd020239b40fc948086a345f4111904101e647bc139959310424bf447f922b015242b404985a504fa3d3c7a88f4d0bae572c1a392330bf6093c005808b011233b4b1f80e503f21a5488b8159102d0d1e04993ac815345f41119041006e169407991ef04fe09cc7a78b9104b233bc410882910464bf43fa88e71662093c91985790bc6178437a865d06a218dc9148b27064e279c90c922f033a02a40728020844745f407991ef04e6088c79790ad17aa5622111d233107245d49198839060647bc111917d17ee0c2612b9218844703cc144822305cf0614919422381e60a2402f91ef04e60d1c906807f22fa011c02490ad222e0b9c48340f3a2fa275c91880f304aa18cc82094091e5e16ec85682232466013c08193a50611088e12a917d0b4a20e49069219060645d41118add1046239c0c285e305261bd4910463381e609544eb923122fa2fe41a8d59310421f44a23810109ca539a1a3c05f107248cc79790ad005209548be804f05264e8c184c2df284a489a0eec5a50c96564a080c5a500aa33b2079c0f303ba45f418490ad007a275c91885a5068e4104a71829b0202280ca56920d107247bc90c82df2466560c02787f3104903ce0799041068f275c918917d2b9e48a408095932bfa208c072834682030c2456f90ac81e707747a78049274a040407941dd860a0b2c18490ad1722275c918917d06a2410402f9409274a08ec14d857f0b12039423995c72da218cc56f9233009e07721a8c2cb13ae48c48be886501ca0d42432c2cb13ae48c48be88cb10460d1e473834686a3264c5fc434793ae48c48be85a52b9e48a464e829e86131a5c7a7830922ea0b7c0d781a9053604fc760832505390c260c689d7246245f4797904124323d3c465882710ca330c0d781a906fa47bc12b8d07241a0c0c1848f1d194248a4a23834715ed0c26184835123fa33342a4c6e729410d461e493770a920d42683c29b17ee0d547604cc39e5e41044eb923122fa232c41188e72432026c2d29117060a330c0b095cf181a2fdc9148265132655347f98e42998745f402085a51196201c414800d0fda01da5fcd5cf2451275e2e6823d13ae2fe414d835506052fe64eb8bf9215a501c00f830518fb258cb1d49d797f242b4a03801f0d0a489c4eb8c110d224c32608c4b3222d2fe6a0380670b9a08f47a78b35009e48cc33d89d9010601b49dc4bd5a5fa2084aa84b3184e62cc25c8c08523dd2cd656f8b34969308740c2829f04fe37ca59ad17d29be489a56fcadf22f92cc6ac491ee96173d3c0278441215a2e649174adf84c6486241cc10304d91fce04288390fe623bc73380ad07323f32569cad307560e946104ad396ea0e7c5bd4a9b8e4e0e649b8483b907621cc1d9462da97a00944f445fd953e212c316961903c6091c00c942715a6026c05a80b701622c2c4a192010bfa14642a3889729060f94af1932b2d1e0e1c598879d196a1c6caee847707f623ec374806f2976247c56f8a9a9663509c9928b308bfb0064a2f96330bfa2cd42448897290655e259ac403005d2cc638d847696172c2c3c48a9f03c6517c569884b265e5c040da90be9617091ca13900116b92b7e9c5894695a7078c1384a9f909618b4b0c81e3048e509c00493290c261464a508b5d07ca578c44b8a47153e3e541c39461123e36142758b30953f006405b80b1036a17f498f82d105b30b64b369126948f5e2c5ae484b909618b4b0c8124944b115420a49d18e5e18324aec0b52b59212e123903b0c5a1c0eb0c8f8e8c771c6c151462d83c6091c7009427133d162e00c89432369078e316824700da18a400c9427030a078c9d4842b148e0b4e1788a2483c706140818185016a0814316806d2c3218a4317860f00320a242c587670ec21d6c96b9793219a119c0f192d32afe52647ae893322da24d41698c11026e04944a6458b8c5a091c03686290c5e0064a139415133d11ee004859d259a2a7a170c2e12351091e123826f048e162c34280b5016e11ecaaa9427036a4fdc31d87030b6a4e9c60e82ff2c3211dc00c86890db11c0e09a8c1c8b171a1412380b508f65554a13858b0c77006438287b908ee212c3b885628b171a1412380b5016e11ecaaa85b5016200641d796430bea4e9c381955b0826162c0dd81d9040e) (q (ReplayFast.packedGroup 6 0x1644a9d84932a0a047a027c10122be43e489b82652286537c21b89211e0e453c35481132216013c16f83051aa90406080823f020640940ee806d224e0fac183816d15b9077611f810302023afc0ee8f530c0603120eec23f01fe41ec081902521f2457411e81dc849709bc3c5423f847e194c19d8185018908f63c7823c847f06143cb423d8676457438c870102da2c1a0eed1270e3a16940ee82552b2644dc8858821010a4bf411e8931228908f6ae7934d04e6092c02741dd8b4a1c7411f91450f1e24c2080d0f90d02457c88591430b520774812865d04b60c5c411868511ce4574aa6871d228a530c08095ce83bb103c8a290f922860114209915d0b4a1974aa688eb10563a9c12a8796820319741478797204a442c89b8257020245740ee9145164e5b8c5fb82df063e0bc2080c101224e0c1ca36410182021a1412641018b9a08f418f804f12d6457c33d81011326442a126c10106d23afc13f910b13a2264c02741019d7e09348af85b30c0620c423889c304fe275c08049c3a65a173410e85db067608f4a3d831f06b20b7c3ac8d1b1a222c4ca278cf2849b09344b5d0f9082640942e6823d063e450c4b5888f105644dc13290ed138509363078413204a3afc139827f0202442c2fd90f9006e28dc12d824d25fa208411482cb13ae361c16f49d78b9a08742fa87370d190406885827f04e63afc4e8804f13ae442c83d827f0b9a09cc0078ebf226e279c080915f200643e24f3c289122d275e209902521f200dc89b830527ba095c651826f22be28dc2fd822926ca09324e8c31f1dc2398400f89e10e221a0c9d3499386d644da4b5cebf22864b74acf8685229e2484783907b0c125462498c055006e33b4112944710421394b9d484582da33b211fd10b2b9e09cc3cb9025047e457412c80852b261a0441092fd049e17dc3d7c02d0c6908fe75f84130cf627e4996823f0d1a03123cbd14321f2104c8ae81030f2e457c13687af11d620ac178957a8f5f104c8ae81030f2e457c13691270e023bf442247978f2e1ebc87c4797820643e4a6f81eb086e41ec3cb914e908b103c8a248318cf616cc2e68b4926591e86bb288a48f2f011c590471da1fe1c748a1858f806e3a9c41188e70b4a170486484eb0b1d1c7687f82550f2e1e8483d826722be1a048a188310e3a3eba3d0c25510891e5e12a90ff0f2e1e8483d88458f16457c3d7c265226d1e2e340878a8f43169401b80a517e51e5e12a865d0c36457c3c5907b0f1f098c89b478b8c6e03fc4e5826d132d194e13691268b07181c27e95872516009424989e90b061d9433e95088c77589c73d84610f225da21afc1b5001108ae32989d0828303fcaaa86850f1e1e5cad3826f02821dac1e083c3078a1e74389822b0c760d7c1a0884516823d5231dc78f0f3a1c4c1e283c106ca0c0a115c78f0f3a0504ad3826f0e261e5c3b583c7078211cc1e1809b045a3c6c6288a7f18c2325c2328d011d650506ace81ed2b4e08ac31d95232b3a05043ce896b0596039474083c3078202d45bc80f71da638347d196ce8c770504ace80e52b4e095407b88388457569c05a813c82830f141e095130456040c0728e810136031412a80b5000a0504022831710521fb43948e090c76548a394c5b1124518ee74083c3078a0f0409280750d8a2de4706422b878e0f04115870f0c7508ae0f683c1234107b6740822b0f4207b41e0871b0db114369ca807f8092040c03f87292b4e01f42864729830a09c40da81af035226a43c795550ae21e742098f91133d14360248103210e4e9439492c505d70bac79b858d0f161432175c2eb05491ca639481032aaa3792394c4731bca245cad34529ac160a543d7451fa84e354a1cbc729055a524a054c5a901510e263748490827304e41cb8d2d19660e2468e43978e8233341cb83a31a210f360ff83cd11021ffc07580cd1262147c6d985291ba1147e4c7851f1b6124c66db8dd50a3a376a46ec5192f66321a432c17d023a0df241cce811d9e38247d18922899f133c2b148359bf61662403c5d11c091bbe2cc85d106cd1a9e35388dc8d2b3be48e0464b85e230ba319c12d025e2dd20e7c6450c32073a311c53b1e5517a64f895b48baf11cc53680a5052a2fda2ddc6e30dde0d8a2bcca6d185630b47f48c0c88231f141ac97b686a30a240c2430980321b142f442a18f7241a2118d3831df25172111d62d09a1070e0068071100d057e0128015141103ce14480c48117181431040898b6e5bacb258e0b1d91013e8be8089246616ac04580e501fe42b402781c323dd022e8be9227011248cc04581eb2159022e913917d011248cc0458829111a03cc91584372b2103ce044923323de17ec8be825b244e16ac045882511de4864054922f1d863042054c4410c4502263408089015242b407f826f139618dca13847704da394c15040a9a44e02a407280f2815302a491884132082022c41487ed07ea103491440f38112472c91391ef22fa02a491884132082014c11882730d0203cc906806d053d03ce04491cb22fa02a491884132082011404588290fda01d2054c08b1046239c41487ed0112472c8be80a9208220e4acd920c815317044ed84eb2191022e045921922fa095c8f7408ba2fa0c5c9134089861202a40798289030a48cc111904122fa16ac0448905244d022605480f30512) (ReplayFast.packedGroup 6 0x166a1d9c4b3253509460c6812d27b62c52044c00500da0222001c36b05aa16ac3a685fb076621bc43992fd104e0944001822889e30bb40208870811700143b385b50115125616a95808923001439f86ce884344a40a0d0f1028244d4881825b0841116e12d9562886b00148c74421800a050489a94df093207ac2208437225e41c4898810122590fd60168458828305041259070828343c489481412262110c21a94de82831a048948141249e116a0a0c00507ea44cc12a826f20e243c40a0901d2b2620a444691292b165c9458691310d02181c2c1842b225e129402743f5882644a421090f10b6209bc5a5907104aa407411288290fda061420680e507ea44aa210c41308420312045c42b0aee5a2c045443584b2440a210c42104da11cc0368103082a001423993b8884310d4002826d08e601b4081912908424ee4899442188e610846b1845a8843001423989bf0c6e4cc42d1901d120a221c9819103225a1084a9084f1089e116c3b394eb09e6132424a445b8962013a21ac26d08e601b421a80ff161910d623986070f5d0f1e14d813f053d0f1684182c1086a124445843c1970e028460343178a5622b20f6c3bf0f3507a633b845a8383549c13841778ae623ac41583172b2624aa086cabb02622b72029c037149500e62d5882c800b05dc7d18053021a07b4ad380e504aa07040378e81000a0f141e08039275620e20e0ce812b4e095407289231dd50436086868100da569a029c10d00a6569c0e08e090283040c0c24053867605dca7995228073014c01c85a30b8230fa086d5a71e5204340a0827082ef05dc0f4879d0e365554206847109ae130a0bbc00502ee0f141e083650e1e12c47794177878e211c0bb8e77096200121e3c729078e53e47068263000a187c25584991bfa389470f94df29ea10e427e8e188e530f1c00294f9096238b21e3c0051d020f1c1e095a704aa1ca407294f6908f026c0a0810c8f2f1734587478f8f1e099412b91088f1f43dc12f90ea8487090cb64469380520f5c4f9416182c205649ae466788aa4ce2316c46f11d1066e316819b0332430a316d03d24f10a5e14b89208c3f12cc002406180c24c2a248ca31117511663038ea0887713f4945862c87bf441c21b9104863b040c4d54243848609944f14243a5f645aa105c31d109104fe239820b05260a3407f8467027e02ec07a8109123210ec2748aef15b22b6c57387b3096e186c1ef8667157623dc9e49345048510ee09f84e915c904fe1498103018a042423880f501fe0a4c48c8c2b15da3014635813f170a0e9c640413f88e231ac07f80f502120f6448c8467051a082c09f81bf036e14640bf8c36821304245fa42b58a5e271a141c10306760312121d6b915c104fe79b813f140104261ad8ed881cf2e8437991a91c460bb456e40bb82060a4c06240ab8c8a09ea046ccc11e9502062cd80c313d61dba018c78f086e10fc867800d81021e3c21b804b227e003425a92a2801b211c3c7843701761e3c21b8081009644fc006849d252900363c78437108e10ec040804b008e005c0188013011a03fc00a913f20c611642d5822910522024006882511de1fb4410930302ce04cc0c680ab0c3e002c1ee40aba27e418c11488291012059c099818d0f2e02fca948f410a021fb44108851000a15bc2a180ab24960bec15a9265136e0d6cbc182871f86090c8c540ab89fe140400280e72506132c26481ef0ac64c94071807505064772006c00d0212488c17d952f24950236423878f086e02ec3c78437108e0204025913f0bf2124491191ff011a02ac93242b5a4460da415a8699252a5e047a04491810200c442385ab0f1e10dc00b804b227e1164114882125fa55dc1b4937f23fd02063c78437000a10ec423808105962e6489f845985da4992040c78f086e211c05d80050876020422c81ad03661dcc984445981f204ee78593088177096c8ff40818f1e10dc0028491010204ec89f40818922211c2d5878f086e418c01b8229104a23bc41093030fa24bf43c7843708b24a8c21d88470b56127494a80ff0f2e00142fc80bb2abe020404895291e82187c8ff84c109fe15bc127938d04e605542658eab25064c6c8ee4491908e16ac3c7843720c600dc114882910121164951843b0bf206340da81b3227e49948ff808d0156488c0028167093a04cc94a81070922584450682fb02aa528c50289cd00d511663c7843708b223f230fc5f90aaa15343a084f10c3e108c32e869291fb12d489f44598f1e10dc00284590875212e08b963a88771e3c21d84372535211e3c78437233d20c67a392e705891e3e3c790d90c1e2ec23cbc56d0ec615523c7d28d08824abc3c784b322951e3e7e7804b08b306d409dc13b022f045c22c955e8dab06d442a8aa2845b08b436a478d807201d23c5c79d19590a760a0829c80fb050403e406380c63e5a3acc33b10951c7606d970c830306049394275947215a413a44a1835e050425042bb8596288a10fc21f05750f5699183d48cff16d4adc465384422622313c0190f190f0e1e190a8845f006411740f1828203c2301c0190eb1164656b8abc8917122c33f445193ea211a085c35702150fae06681710832067c40688ab118e11443be88fc849b2b4c6318c31073a2e2a11fd5a7277108f63ad862683bb17ac52441cf8f4e073a080d51909fa)))) (q (q (ReplayFast.packedGroup 6 0x225444f8113095a3e4c20a81030b4e3eac0c28b991ac5169e7d2859f1db600f413383f92aca3c12256d7551e59128672c85a71cba128471a81130abe156425584991cde39a4a3386a129ea132c54c8e63119a13ec09e8e730b3a151425648cd895639bc24c8e690b4e397454b88a510560b2c71d957b081a39c22d3c4a11c6a044c2d38895113e12ac24c8e6f119a39a22d3c4a11c6a169c5a48e3f2aca37e254bc4a11c6a044c466c6a11532398cbaa8e44895b10dc22e8db2890b1a640888484894312cc72c4225a9d215b42b14113844a044c5ce84ad1f3d017602e805b0941044e1128b9d022612d474c48b19f2617e421146a981262242089c6a92ce6044a354c225173a23321ddc1b50e7d09de6ff8ebb1d462d2421b841c82270eec1128e59022612f471a4113877609dc7398e3b0d5239a40898e630bf210dc20d930311da2a5a354c4a50449044e1dd8e510ab6156427e811315324a2c72286a91c9222c41b5856d1afd2a5e1dd82771ce608949b48e50925f03dc49748cd89363e623edc55d0ab236e22d3c55f0aba2a5a21fc43f088a3e4a1ddcb9d04ee3eac5ce82250b4e1bec2af855d1f1a3e942098e1300aa0fcc44c882b00663b6c1dd8f768df710347d245a7973a08942d3840f1c2612d424d84ad1d323e647cf86fb0066233237dc4552ede534c54c45a7844a2e747c686fb0b4e54742df87da973b12c41124b998abe15642398b4b08ca11bc6d980a5155909de11284b11316157c2ae8277082610347098f8d00aa0fcc44a889f0cf24c9c448cf2d2eaa3e4a13bc2771cb2262c112855f1f4a1bec448847108c631ec136871919ba2f7c0538db49123262c2ac889104da1c646758ab7014a370a448c98b0abe156423984670c6e195c4488dd8972719f43b286368cdf19bcb2048cd919a3b6a5c8c55f0ab6156466c846919c5262e44e8184919b3cb47c98f771722233244ec55f0ab211c42338c7284ef09bc13b48458f86262a13bc0ff04ed147e2ad85590a3d09de340827707eb026c30789cb0c6e07463c1855b038e07443bc8559284e57846f39357156509de3408f030c6e02fc13b82a4844b0894802889d1fae21147178103030a0fd2422c89d1fae3bd41129005108a3f041a38f391cf23ec412c94df0932110c7f685831ff121164228fff1dea00dc2d28225200a1574a8e8e370fa203944728e432a9a1bd432e8020908b22747eb8ef5044a4014209840d0cf24c9c7178fb11f82095403685b100aa21147b8489d913a3ffc209840d1c5e3f045a48895113e5d5479c489d972638bc2078fc11e72547444e975497273bd479c9755114a20acac982571f112e4697897549697157c2ac847308de11940c28cda844b089477a47a18b5238ca112c7a11f62089441080ff2606106c7eb8829111a56442208ff902023b0c4904b498abe1574b9c441b886e5d02112c41b006e16ac5a48224883738bc20d87a19cf207ac7d843f98b7e157c2ae8059044a385c1fc441f8abe1e8420f441b9f6203e420d8fd701262d2c2208ff91546040402784a71fd92d2e2078fc116923e2479c85fb008a16ac2af855d07da509486d888707264bf43e88d2b00160fca20dc55f0ab617e421b841b2606221cac84b4984ca3e225a1c305060e0d5c07d4b4188ce061259ac28b1261082e1058912810704940418f8e96632e746588d370c3a354258ad181088a461a56fcadf0d9d2c3e496843f088a126c9444491a1c21242586d1e500ed29664419702891300bc2448a5896171e9ca064af78c32426256fcc1d0f7610d22ecc5ab27fa089221dd45f0bb20202002c00508750206002808083bb00140ee4101800a0402349c0050d25045e002811681f7001407d4807800a201a2c1c0050b05133e00284ce8973001425c4ad7800a41e234ac0050d292576002895c95a700146bd4abd800a35f2336c0050cd91db6002876c844700141114231800a08c255ac0051a511a9e00286a6953f001467b4945800a2512534c005172529560028a5490c700144314a49800a46da0c3c005030d28e600290748af700142bd459d800a167215dc00505750f3e00283ce946f00149ea4a31800a4b02511c00514d128360028cb4940f0014817467f800a19fa502c0051d89280e002954893f300146f249f5800a30d24f9c005297927c60028b428c13001430449ed800a38f24f5c0051c1d27a6002944c93cf00149e949e5800a4f124f1c00529311ce6002873893c30014a7549d7800a48924e8c0051cc9273600290b6938f00147b94805800a20124e1c0051cfd26d60028e86935300147054993800a31624c4c005140d18e60028638929f00144a74057800a015a4bfc005135124d6002893492d700144da4673800a19ca498c00513d924ae00289ea924700144f44919800a279247ec00513c122ee00289cc916300144bf469f800a1a7a419c0051065047e002811e8ee700143b9468d800a1a32330c0050cc1188600286208acb00142b24563800a158a0f7c00503dd22b60028e4090e700140d49171035e015a438c2a70d6204a4182486f800a59444bf485187221082425c12116b1212602492de908f08dc14d483983fe190c0668d67128d209e8d389108f3b05445dd479b800a54b407184b88e7f0014425472993565a3230fc3a70aef04ac21045738b4a3f6a279c6c10d92) (ReplayFast.packedGroup 6 0x44c26986a1271202842af855907f636ca06fc0a10ab2285c2af8db30226134c35093890286141c2aa80db0b3a037c26585b70ca6192423040df8226134c35093890142157c2ac8db3088e141c2aa8dc50a32050c2ce84cb02aa1f4c23092d919fe1934bc08dc11ae2073c1388cd281b7079c06f80db08ba45c403d86ce8a0f134c22384ff0142156450b855f1b66044c350938902861d9c3b195e10a0e158c37288968a0f1d5c6ab813c89a7111c05081430252044c3ed85070a261d7428b81df0ab2157c6d983fb09a5144e09481430142111c2ac85070abe36cc3ed855507f618ea283d41d0ab235c408986b10efe072c0e387791d72593c6e284d18cae2f42223c55b0ab202842af8dd10286119c232848b1b79098e01384a10872110c7e540a18286009c250855f0ab6118c2378471091636c4552826327f652147de813d17965ab416580a1088d098e2af855b1b622d1c08986b10efe072c2a185451b6e04f41318bca8917009c2508113087211142218fd100763f2a223d4251da9098e17f86d726ee31520a1c26308c6050c131848b290a111a245c55f0ab60a441388cd8888f111c08984d12f02050c13182ab05fe4ddc09486b10efe157c0e581c70ef2141c2458bc11b36358440a450782261ac43bf855f0396071c3bc8acb16ae26dc40a448b84c6122c0a185030556157c6db81130916050c28186b10efe157c0e586d71795134609e811304c6509c870846d0861098e24581430a06157c2ac82631b6511e62558f6884c7115422b848b0286140c3ed81130ab2098ca7a85070e3a285c44b86e50c4258cc0248a2484c7115424581430a061f6c2ad855909a25e5c269879103be144c13141438226181c26685b7091611e4350938929ea141c284801913a2115c32496672c825a2c00a81e3028511e6089848b08f211942cbcb411ac513362db87610cfa18c223cc6070b6e11e4a54448b8916118c2458113164a009c250855b0aba15642668db91bba111421284650856165a266c48b08aa115c0898b25004e12849c997970f122af42d38445112d122e094844702262c9424584cd0abe4e4cbcb869d2a6a0a441388cdd09d62bfa245c4cd29d214143f9856f0ada122ca9d928b099d1fce08980270942157c2ac8db3088a169c3b386f18c0e2e64bc4448b82261414a748381004e1284358877f0abe072c0e387790a8a150c24585a7088a2f2c6b78db70caf0e6440a45a78b2e009a266c4a10abe156c2ae8dcb0cae15143f94447804e1284089855d0ab24b6417e957f088e2c94acc9301002a133422a8463197a36e4222859789323f9a266c505288610c2223c11325b255fc4ca801505fa1a8c26693890de2165c223811325b255fc4ca801505fa13342cb8389275a140c2af85591b65165e08992d90d4655fc26693b72711140e01384a1088a110c7fa44cd8ab615742ac94d7099a11542318cbd1bb913362af855b0aba4b9c6e5444788624b544f5443f80165d0a0dcc0a31565009e089844708ce11942d3803b004e3eaa01dc7670ce1009e25080271d32133428181b9088e119c23285a700760fec089843f27261b9425080271d32133428181b9088e119c23285a7007600641fd855b0ab2165c131cde909d62d8201dc18d0076156c2ac8dbd1b82151c6e286711f56127430c8f9904c613f47c945a7899a128401381bf0a05111e0dc84a1004e3a642af85590b4e36cc2ac855f0ab6374423b8b991f56111c21f8f9f09fa12747cc45a78942009c26685030ab615640dc855f1ba205fcad441b98942009c26685030abe156c231846f284e122c7d581b91ba636c430b8dd48a073a642af850308c611c423788250b4e2f2a412c55f0ab6169c5318bd917ba02945b881851f56111c30b8f9f0a862f82281c55f0ab2140c2d38bda8a07156428185a717a1140e233801908ca044c2ad85590b4e2f9c5328beb014a2dc45a08fab088e10fc30b8f9f08ae10942818bef0ec6158c4e88f771bea3b6c1768ba6899b12842ae8559099a1fcc5f1865708ce36e40518aae8fe7157c2ae847108c62f5c6d780a3155513362af855b0aba13343f984630a8a372a3f9c55b0aba15646ee86570a8e119c2328db91bc619c4bb08dde899b009c2668f9e837315140bf82090371169e0cb8f768b2f044c24e8f990d4213f421f8fab0b6e54d43ab859700f5133628c81be895b118c2a2842e887b088cbcb950c84c75cfc9709514810f12bc7fa40278942021c20786fb1c261254013843d1db6098c7bb443d881e384c21e86fa804f3b6c0898821260612b47c98455099a4bf47968259004e169c7338fab098b16dc5a584c48b4f044c1b4957f1e8a0b547bb402790424c0c2568f931e5a096437d840f1c26169441280331f3e009c7d584470fe63dda013c455022616dc9d68b4b2a12516401393c30eb61d84a3386a10992218a266c55f0ab6156469f8d3d08e22a4469780a5014632a45d181850a8a3eac2238f9e892b044c2ae855905960bfc7ad8edb0e0205b446588c509dd021e7c681130b4e16d42ba8899105612547d580870cf23e4c303950908561d6c3b0801910661334bad847908ae264a2bacb490826384a24ad5511db510f6ac98eda810f044c44a889f113220ac2af855b010e5cfc211843d0aea17dc7cf959912de3b6c7bb8f4504aa12522d3cfa52a3a)) (q (ReplayFast.packedGroup 6 0xbfc7a28f5b010e009c02581110d32121445c885705660c2c08b806b1e09037e07880268143021c013804b036a006443994571f32125c7cf408780ba3e3203ac1130d424e2402e80271176132c7c6402f80ea021c013804b005e037c0d792f4805f009c00c811b00960174047802f00ca028206fc0270096037c0d492f481bf009c08986a1271201740f784cb014359cc2558fba810f009c07f8075004e021c6ff80df01de3aec0a18519014203f2077c185247d037e0438dff00ba3a74013855f0ab25d4c0778ebb04da06141a38e8d017e05b4af080df16a503be03a855f0ab203bc25580fd086e36ca077c05d1d3a15742ac845507f63a8c21b8db881434b7444d841a810f01742078e9c80eb01d424c8ea880eb009c24c84ab07763f7202ec07507de105403a802701de021c75a80a11fc60174b3984ab1fe103be02e951d0fa223942df80870142009c08980ef1d523bec2558f631e263f72077c05d010e03bc73e80272ce612ac77340ef82261a84013805d2a3a226441585a3010e0114255831d25fe095411482cb0f9e3abc07e84fb033a009cba48ff4810f12cc02ec0750142009c7cc8fa52a3a225444f81b900ea3e940508f99004e3e7c02e8e13095e3a64025849528ad017603a8fa52a3a225444f80270d5202847cc80f900325a340438e9900ba03ba043c0751f4a54740138895113e1aa40438f0525fe095476d85a500820fe2043cf2f004d01d60cc80750826073c7148fab169222644158087038a0954089893b1eda3bbcbd18f84810f009c07f8b49112a227c013881b010e3f44baa8f34810f009c0898b2128aa012c0438eba839f01d4013809b0cf6073c4c59511113a074405f419980ea02847f3867b0332073e01381130b2e54da03ac41300e903f60138ea302023aba03ac0a1004e03f47cc8e131692225444f80751f3e06e6080889080eb009c5a48895113e1aa444c87ef01423e640138113095e03fc74c81b91db624ec782803700ea3d6a07ec0a1033a03f425581e081fb06742d4860f01420fbc013811316921f4444389050882098c10e80fd1f8a3f7425980932b4a555c7548aa30c42012c2388a2716b903f613185cd043a044c2da80270d42166c25981cf02261a8410e80271f963abc049860b00964e24a7a81b90912142407e898884c72d2444c87ef004e044c1b684b304ee04041314277969212cc44c87ef022609dc786893b0f1a3d7a1b6cb4911321fbc050802702263f7478884b30f1a3aa47898f6284c73abc78b893b0f1a11e20f0c0271c42389c0808e1a839f0404b3982768373012c08d94170d2202f20cec55f0aba16a421b841b083a4c0c1f988872be1066601380ff01363f9c4e5868103a219c206dc027022603fc2db826f0d0211641fa40a18932009c0898497093a3a6405084851f3e00fc7a240a1916e4bbc24c951d0aea3e9201fc2fd2ca9009e0dc811301b6066401f856f033a028401384b31d5106e624c8026833b13f4a9d8a9e833302840a1802681b7028401380db028712cc2558eae81b700fc0cc85430ada028401384a10226036c21c973f2606221cacb84b30932050c75485b50d0a13fc55a968b0942028475d841f1cf9066601f84a1004e157c2ad80db0872118c6d840db8142036c013403f8ab6156401f819917ce157c6e884a108ce06e46de4199833215646354199894206740538027088a066405081cf03c23aec0cb8f8483c3131408941cf8942009c21c80a11d46065c7be41cb8ece15520cec03f0abe15645ed819d08ce29920cec4a1004e156401f8bd1088a0664050811301ca0674245803b09fa111a0cec03f0ab2157c2328bda833300fc250819908e611942af855917b636cc0518aac8333066412a81cb0ab200fc5e8819d01423a4a0e5c11304c6358c28141998332119c01f80a1004e12842af855917b636cc5a98443025a3aba0ccc199007e12842ac81cf030a140c0e58bd0839f2e546694199807e12840138559088a2f440ce81cf03323e020e7c0a10282009a0cec0a10942065c0ce8eae839702842508ebb03323fd20a1c0a1004e12cc75a403f814206fc0a181130396028401384a10ab6156401f8dbd088a07162598eba807f050c23284670a32063401384a102261ac43c1877f0aba15642a381cf091636e46e08dc507f600fc7e881c50b460db201fc4a1004e00fc2af855d0b521e8430c836d110e345c21f8fb4839f151c0a18465031a02842508027007e157c2ae855908aa13f42d385a9088a1e84674888704aa1f4468b800b07e63a742538fb68287028401384a10abe156c2ac8dd1028636cc22281cf09fa151c0f08447aef63aea0f0c4a10de2044a0e7c55f0ab236cc2ad8dd102fe028425085031d622e6423b41438ab2157c0508027094236cc21c80db89663a8a050c0270942044c2af85590286028406d8439088a098c7e895990ece3d242aa8c0f1efa073c6bb836b1e61073e0a180db04c6044c2508027087211147e881cb8ece037e23384650ce1036e08984d30d424e2422380a10286157c2ac8db3142e037c06d93e32bc2072c35087570d9204f20e5c1e10abe15646d9812987f6118206dc0a10ab2111c0a180df27f635c409481130d621dfc0e581c70ef23714268811309a61a8406f80a10ab2285c2af8db32712111c0a194030f26073c06d8460839f) (q (ReplayFast.packedGroup 6 0x58642e8859882a30ae419d8759284e05442a38a46866b1d743b1856282a30064102961929f60024a2f966102a20cdc19a957f037e3f1c0594151803205448fc4323802600747e3877685730cecb0c8910856b4ed40e8932e853b0a7424e84b320bd0a7680f84992041085e4ad95ca82ef0fbc3e9414f95c20d0c619414193da2482034d5a5064500a638d8069052a1a14014410d8c660432034c68500d210542399506805300a4034841480eb01a4239809b08ca11bc38d833b04da01d405f8687052a530c145836706ca050483482fb17e1050644b89d3204605047c584c282832de483093f527422dec62b943318c501d603a82950e3611bc0348365298605040b98b5c828301d4034871b052a0d9c1b2846f00320ae44b8840316b901d638d847304da01d42378069028258c203ac71b08ca1cfc03a82ff08da0bfc0d7804b08e6053a03ac1af009611cc03a846d029f02f4145879a80eb06bc0da801910e6024c45d837909961452034c47300d2012c23280751e16557c3ec89752f5a5c4203ac46500d2012c0d781a9038e015c4ba971105fe01d40f384b880eb11cc59a829c80d301a403a840f003e1a043e086851ff6053c389974f0dc64ba439d414f8f8201a4207847310361c6c383834700ea0cecaaf81810d021a1410b828b003e0a5412a86f50136119423784c3029e25cc4ae84730cba05dc42e8525056a2984aca83cc82ef5bd42c395bd02ee0eca03ac473003e206c14a87c10d0a530c38d835d216601d47dc8e5708ca102a034c36d00d21a0400c897108de05048b7436d88e602fc034836d08ca1f644ba971100ea395c2058295298630e41ae436d80d21f0400c840d08ca11bc3ec8f910e265b4c35f86c70c9226a41b6854b12521004261436d898610044948923004501a623987c100d201947858a0d299a100c261434793d6199a191c563125227ca18fc0cd08910c2e2b3911485d700dcb6342e18d861af437e8e94858f597c4a04245827e29b456e81f9058e30b414785d7052a30345fb80cb05c2309432394390ff24d14455827928a609146148ffd183d0b86163846918590b1ea138c31058e2634606828705c22fda163d427186204fc5368add03f2240445982e117ee0a1c60683b5013652146149453058d0b86a138c31027e29b456e81f9014a273c163c46318490b0e3dc81b927690ace09f82fb06ce0bec35186c3056611cc0368a1e8567048418f829b038a0f4a13bc70f06cd098e0818415020a03d423380570a9e07ba121d79f018907b656a8ac706962b020e9c95b267505e60dc94270d46074c2c085b50d92518498982c7165200940bc81ed0bfa10cc40d829123fa580c8b441ed83a616d4364946102f206e41b341798d460b0c1638179003e009400b957f040e1efc99a81bb14060c8c349875d0ac60a0447d80e283c30cdc2fe884683a7074c0dc95670e35074e0dc86a30da20becb0c85fd0549021e2cc8087053507460f187670d0206e4a138d63112e58c412583c483731b0c0dc875b0032074431287e112d507460dc80190eb61d9c35e86c50f72509c0e880df1352158cb0c92010dc628dcbad94612bc25c040f081d3180603fc16041e18f721b140dc875b03a2037c00c89a9146e265a0e9c959198e12ac24b926083a306e436181e32c81073e00c8648838f015c3ec41c584e6003c37e41b9a8c206e42fe80c5038e06e43dc86c52c3207140e791b5265e421c7a09577010642fa0e3c1b90206071a0e7c1d1039e07143dc932f284e0a440e986c508da1ee44f98e7483a70714361801903a2073c362846d052206e43dc932f0d7a509c28c875d13e6158c3b886fd22d20b8433541d18f724cbc00c86c30d8a1e443cc86e50fc2517c37381ab036254b448c953b0c19073e0dc85fc838b071479781b9038d07160dc81c5038f17f406241c5837217f407b804725fe206c04782ea8283090c259878f028106e6a1384c30e0e1ee499780190d7a1b0c36281b906ba07143b886fd0c920f1ca13829308ed07163dc8707003221042b141b9ac1a05544ab92e70dfa597c2b18965067106763ad87610cda28e2005c00b03d9058600581608333002c4b0414380164d7208dc00b102d045e00581d28227002c40141118016202a07ec00b11bd03e6005881e81df1b04364875681bf188421a40db8ee226a2050c9890481021e534836480ef13b452840758d86006435e86490e3626a42378841098501ae02580bc80bb1e44239881b017e15fc31c8a09050a012c51f40358e2a32e4373928e805f1a9c16f40278b6a1a7c2cd400b805e12cc02e8f8d005e009c089855f0ab6103c37d8e13006a059c03585810b6e3eac76d8075104220a498187ed00ee199c00588b080eb232c1768f7680d700bc2078e13093a3e6437d802700d601d47c98455269613f42578f9e80d7044c017849d1f321a840b3855d0ab22294450882b118601aa03ac07501b63eaa03ac113005e12747cc86a102ce157c2ad855d0ab217e4211800b07ba1fac3f388c3104601ae27786f50da20b2c4658eda805f00bc74c802f004e01d40d78855004e06bc0354075805e009c04d855b038e021c049809110aa06d405780750162144476d86a91f263cb47bb88a504ae20fc5c88cd10a3e2a0c6738ce5076a23fa043c0a100d7044c013804b25ea037c7cc82cb05fa) (ReplayFast.packedGroup 6 0x266c2388c8e88b304b457844518c2e112629d8447a8325b5221fc99b08de323a219c7a92d3905d6a0283a528e605d20fbc3ad03ee14e430c8af70efa4dc2216c17d056e0df21c4c38916f909465be813d04a10e2609e838881e7040c079441f82165bd2128c251057110768ef928520ca3b947568b0c8837185c585440381ee1ca21fcc4b305710fd656a8349178d0fce872825984b2481a0a7c14f18850f4e3ef9141096a4a921e8c76b0aa9009e33a8026879b040c84342cd85720b34020907e87130944210436d8dce0adc7ba960105121e5c9c1435190de124a08fd61d023d095e34083b308ed01ce039909d20fe095c857433188e60f1a192c7ab2efa5eca040c6c9010108f6183823c834f069c367423d8dfe1c64325408b830a4ddc198829f047a00842db86350c0e022c3e9423d830a0a7c9bb83310f7e08f43039429293908f60c2829f0f7e006419285b704790c9638c832507b607640c285b3053e196422c8a3a866304fc23b4325827e09b49bb847682130d8c1b2810904d90b9603682a485a7028c0528b70802b1a0400a876705a61c64340842700410b8e69f89851a990b4e33d803a855f04f49eb82b884c7584c09e82b8844b0b94171804e844301d420a421d8b56493210bc4630449078e2e6821d0cfe2b7a006c00d22b5072e02289ee8087010c020902c812b0abc8dc842f2d4a02540f741b7ac2e04f4210419381ee25fa091c1232c5d061e1928598805f0b2c01782f08217443c069c52f0a76324205ac25b24b5022e00a840f0189020e2168b9709ce5a82026c015084d006ea328366802b0614045801b1f5200ec1d98015016a4ea4bc992d702fe4e5c3a584c2802b0614045808300da006ca108fa900760d4408280f5009a159400a86e70216593417e80d2802b01340c28b4100360d4407a810504de0ecc0318d0500da095401d860f15ae0054748856b159257b484084b7213101360c28b4100360d445e7826f0766018c682808b010601b4a1082211f52040c12a803b0c1e0c1c02697892eb6181431084152b9e579c2b5893f096e2b2484c90808107022c036801b1f52020c0c98718810700ec00d81851f5201b4031808b010608841d9840d142a1d3c30282890c42061c1c48378830f176c301917500560cc43864083830a2d0410280b527525e4cab890cd25ae4d240bf8083030e10344a6807b08a255644b441878e32487467c4063827e061200dc06d0076061c78381b7003218a40c280631266006c47441b7803218a40c2862f16820ecc34a81b7099a1d6c1a889e3128a24cc2e889351dbe2d720dbc62f0c52006434a818707660b4a0c3c019030a078c314862f168200ec0c381b7003204f442a874503ba3a449f1936b11d2577c28741b7881a18a40c281e30c5e0ecc111813d03ba2d720c3c0190c5e18a434a808b8766267a031c103099a1d6c10b403b8076040c031808b036e061c0e587650ebe1d9c10b8019027a201c49941cb80c60ecc2aa418780c60ecc0e583b300c615540db808b060e0bc401d801902061d943af83b3042e061c38c83e4830f24cc3178d19030e23a210bc833126a10520dbc06d0117018c01d83b3005a493c5c989bf0c6a15343038ffd011604fc11f832d036e0c1460982c92a16060c50d41b7811600ec09f802d0cde2e4c31c806313aa20d2045c4270075018e01d810300c603140db803b00c604fc2fe942104423ea414480b5040a119c1d9860f01ea022cb54871927da176c50780992dae14640d5859d1492085c5018d2322ea5e9c5af8b1319f6247c1e842178f3a45c2045c03b01ea018c2fe942104423ea408180b5040a0eccbad808b01325b5c0d5841500ae45c427d41b780c617f47d490a10766018c01d85fd027e1f342338289179e508405a82050a324dac10b8991036e0bc4183817f185e3e3c4aa86ff123e27fa10bc1030356098c20a89110af61fa2031c03b00da0814016924f172618dc99889bf0c6a19bc09f875f125608fc04385990496018c19686e7042e4b1c357403b830a00ec1b6826d0e320f1620980c4876711c41368471030a4ddc6af436d807600821a3c90d2c661c241d743378bd2568cada433393ea0902195caf315de185c572432391e6558a15cd11b06660ae489283230cf2022c4dc4323a24643bc15c91250646406c19b906f068e447421c958b111e20ac1959592868f0d1c15c91250666181c2158333057244942c18c9a868f0ae43409124866f0ae4125912485730ae4877911904ca537a195c32b21dd0cce88d84ab22410c8e191911a865709648804323a1de040c0c2802d04961164880906f223a0964b594309840e527a15cd11b088a10dc220906f223a448408090be845f1c144f5802683c30d346cc40b395e60d3c631405d8676586402e80b3003205440f086730dce04920f0c33b00ba06e405981512c32152409241518d5a19ec18440b381660cec3ac842681670cecb0c87590549017602e94270676151c52382b880bb0544059801905720cecb0c875903b60a6c15287bb0c9e158c396805d001205e43648333046e020202ec1db0f76193c2b196190c56078411b805d25ad076ea2f81d103b5054619d870281670cecb0c8f8f05721d6419d815103a20cdc05989e706560c0a059c019040a5864a7d81db064602cc0df8137045d0cde23987590676))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c26f8cf518fe25dc37283752c1a10044d241b781122e1c5779713017902260dd8aef034a317c0448c4f02ea05c47fe8c8681130694577808918bd06961128c5f192a06945c38aef047e30b41ce81b6847f579c64a81370d8a2bbc11f826d908a137c63f423f992a06945c381370d8a1cac64385270676089462f8aef192a06945c3812d010e29f40fc82e51786313c76597192765089664a81a5170e06ee06d95e6834b509caf341a38e464b3a06dcaef017a06340438a7d01b60f04603820f03e63a5c6168c6d074e02cc09881a510221ff40c1c08714fa118ca388c7481b7063409b900d185a2bbc06d81bb1929036e09b900d031a5e745778c2d26ee021c53e8019030a31b40db82ab0722321c627828f0e662f0c06d8c74826f03ac06bc4eb15dd02660598c6c811305bc0ba408788e2579a041c1710146068c3a1880d0eea231c27c40138026007411a877680db030c3df876a809b006c136402da72a031200dc04d027e0224016847101320894036823f0036035c8d28e9b010500b60448099044a01b411f802d01ae3a6c2e884730eca021a06bc3670f7242ca016c23f08e64cc400c8089005a030a04cc473047e4cc400d808906ba0d942e880990e661cc408283330b310266044847300da00eca08401b80da08fc044813f0536035c23989bf28c20814112801b01321ee45a1832c813311cc0c1401b8112509c4cf823f00da081409f806908ce022414d8273001e035c2399331284e08943dc82c328b2026419685d1026e27c4142843f180606ac00d82c08307327c3774089847e11cc31b406d88e601b404482b30eb60dfc3b381d1044a040c2398467266227846b184150532060cb2d82d10816132475c4183820611cc112841501121d9c6b189e1137e4cc400c82790dd63ae40c184c92a5109e623980890eb61d9c1f489a908e2074413c42d1976e201213cc6632c6102262db84730032022411f96fb268e2734365423f88e601b2044c47301110896026847300da08fa109c5eb0cfd07d62a0873c83770eac0db417ba19a01a4a4f414d844a0b4208fc3b703e9042608f835081a707cc051841a8037146400d824b037d006e125805d0a32074425f801901a61e1c3df87bb0f720a6c1528205037a16640bd80730212006c11a917081a70744a1393b5016631a428d8c6a8167045405994270a3214bc2918c850e62267c0dc94108167045428c814d01a606ec29d8a81041211bc64a83e718c603ac059819588c606520ddc1bb022a034c28c817f26ed06ee29d8523191505fe103817f061a01a40dd4195907231e20a6c4710215045624f853d20da14645c2852317062efc55d811516ea118c2388fbd08de2dfc52e8b7b170e0d2441c41158d8a1caa05ec4eb01d502be489948f04f101ae1d782da80d303fc0da811500d21f1c035829506ce0d941f98b5c80d702bc0354069822a02bc00c81b5035e012c05e80691f7a15c41b383650f123af44b1814c80d301a405781af0352064c00c804b08ee105447d88730971045603481af0352064c20a80af003206a40d7804b10e6015c75e8ea50972515c08a845d1e8e102c0ca81c7299e0d743e287130372395a09ac7d3078d01a609a87110e121c3c0da80af0032012c20685f10bd658cc034851506f104d605781af035200640da804b04263ef472581ef068e04d41b1840d211904d600c804b026a1a242f78476868f012c00c80af036a084c7de8685081a0d1c5ae4213815e06bc0d4801900960d9c7e9813503de084ca7b40af835e22ec23c8893015e02c40da8685090a118423b4479835e06a40c9822108f1121672983c688f302bc23c8477012602c4236848506aa52741e34485815e02c41524479816206d4230cfbd1b590fce00c81af2946055445d887284cf1efc997425b94220fcc12d82672149116e3a98a59123911663278a08887f09f44c4894e87d70e741cd8b7085271e2c149404d88e6013216cc5ab08b50a363c3828c844b089416c409793d6025a07bc0f726850f560e8817885d70114175422b8c5208aa18bd3ed02fa1aac1be42bba1660aea0eec5f103b9055e0ab8562860b0f241ea42938db6281a147c52b07d50a363c98ad281f703ec18241f5971e33520c4ca4f01462aea075cc6f01d630244cd8c8f031207d460c828f19260a4c64b828d14fe029457881f9139e11e2149c99b191e06241078a0b1336323c0c48c6f03ea30641478c93051a29fca1380eb1812186c5c48c8908f2190c06683170eea2f920fac99b191e07d42388a7e83eb266c64781f508de324a0fac0e504e64bcc075c18901d6325c578829519260a4c1438a7f183207e40c28c6f033f3ca41da40eb9336323ca138b8908b206244cd8c8f284e2e241498a7f03e631bc50e82871832032c07587fb267e061429e82ab033e05c4644418998de0624630843f03ea2bc40fd8c9308a2325a0c4c43f03ea31844cd8c8f15e207ec6498c970c2e1ed490d839f185e118c63b8981298e244448081890b0a32220fac99b191e11c44cd8c8f284e2e2463081f50742302421f8c9314fe06141558c8908c220344558d7508f3118c63b44619336323ca138b8903ea31841d08c09030a0aac644817107163144a2d8519143a51f457841f598c2266c6479427171207d421f8c930f6a1f8c440846114fe11a629e873c88c3) (ReplayFast.packedGroup 6 0x9c209802b0d0a10342da93a702be00dc1728039105a09542d8829b04e610720afc03702be015449b82b323bd057e8ec84b3093243eca3391e281772c5483f404b8032104c015806b018a091c013868501e60a8c139806b0826031412a802b0b6a590c05d819d00324e9c16d804b02be33c41219183007e46048c382e722cd03ce0358413018a0674013868501e6070205dc0bb00d60fe48c040bb833a009c2da802b0d0a4e9c03581a70176517c0eb83010975075e035802b0b6a069c0138685274e1a8ca3f80232cbe26b49fc8910817701ac01585b503c6069a031c27500c602ec55c8a188177018c50c956d0f0209dc6ec40639b2e2cfc6d38d592bf602a448594c4804f075c0158027005616d434285f500d60f6c2e4964313f602ec9bb81d90612018c20684771dee09c2184c02b0d0a0ebc2da9643081a260c23b40bb80d602ea0f1c68503c502ae08b884d01550b0e30b85351c21090e342802b00d616d41d793a7104d084e26f84eb1561067606d819c83c71d743b188331361075e03583c4833b1a1401589d9033a5bea079c06b01e500ae342802a81b3194451d402b8e1600ac035933503ae4ddc38284c3081a135a048d663025a04bc5d3408f81fe580a015c02b011e036c0e0408f80d6090a015c273001e17ac2da806b00560244310892903c60bdc16d870500263c94062870b058603cc0478213002e012c05b91930aa611dc06c85708123071413f95b0811f00ac16d806b0e0a004c79280c50b6a09cc00785eb03c603cc310892905ee084c32a81b7004a2154048808f23260c043ca80d908ed0bde0708a3a85b7104c03580c5045f036c13841e384e6003c382870b00d616d411789eb04fe353a015c273001e01ac2da802b0e6e188414081c504fe0c24350838502fa04f40f1821d850e0f120f1c12505ed00ae209806b01e61c2c062802b04fe5c8c34f801f0592078c48b8c7d060103662b78022805716d43828273001e17ac161870b00d600ac0f380dd01b20a04310869f0cfe24a416d84d510ea087216dc06b01e6031448b8273001e5c0403580c501b60c3416d829d1fbe05b4195430d80d642fc16dd1710e7d00ae03580c5050e16d43828273001e17ac16180f30612049448b806b12f61a8406282db005602c485f8aa319f10c26139800f21ba16ba17bc06b217d0b9601b931513b50b6e91c849924690b0e35e81c50cc10b065f68dc31b0a3a7c1a242778ba6243c681406b80d61c3c2da82770d9e3f0ca8685f508de0b0a13bc06b0e1e16d413b86d105823ef4237876c858301ac38785b504ee1b441618685075d09de38786a10d820b04387862c80d71c3c2da82db08de17fc16d846f0e1e16d4ab380190f7a09dc1b2876d2d3201aa16dc40d0e1e425a168d50f08790b0e00c85b516ba11ac01384f30d820b0a013c019004d0b0e2e585c713f64fba160d38f06c5091e12380278b6a3f0ca8680270be90aceb6288290fda00e4a9891d885631e3c21040a98c8602a2021c04321e50876a7a830081531eb4334403f818a036c01f90451d16403c8268441209610dc82381010932412201fd045018a036c826821d111623bc12a9029284a0ac4807904320620bb416a85fb057240e4054803f20950ac606282552052509402280db209a087444787f7110e4bf444585a9206223bc12a952b29fa558c7e68e6703e61e9c4a5421dab2240a20cec2b1033906262d8821c81f70d5407d40e581ca062455d8aeb063e2b9a13cc737270509b62c28901298d08fe3d485351ab508966a380090fca518a0e8c63703a202fa0ddc0691d1d013e35b810d009d033e3d380ce834b01a409e41a3841a1ccc44241858ee25912013c683004d060e1d58576829704f452682b8826f185c41d8d2a81b7006c0c240d78d020a4205ec207061201a486640b988de021a04cc245184502261c78c0b07262fea043c08714fa2bbc0fc81a5011230b404c84e9191a02e41d58393073e0ea45c38c4f18be301c104828718da305c7de84630a8a31d46439453116a2004432818301364f2205cc1a515de026461e8089185a0cfc2748c8d010e04bc27580eb0f861ae405c8c5f01b62e1c05e854518da321c4348c4f08c60ecc922842108da2ecc5d040bd8172317c57784e91f7a323205cc1a515de026461e8089185a0cfc2748c8d010e29f427580eb079204dc1ae8b8729aa14640dd409995de02f40438a7d15de06940448c2d013202e462f813701ae2e1a09bc3490d7204bca5f887d10b20bdc43d88e31102204c3d5853f0bda58844dd814b0345035eaf387c315de06940448c2d0172317ca5f887b11c6026435c94d519ea237205cd5e7026e0d649bb4099834a02246168aef07560e7c5c38c5f1bee02f2044caef017a2bbc05c80d701122e1c0d2808714fa07e4b898c5f2bda2424440887b10ee238c2748c8d01321f0c67a8c6d190e118c39297b318ea126c9df41bb834a2bbc0438a7d03f224242748c8d10f6238c91d8545190e5ecc358826c817302e4af341b7816e02c432a40b981ae06940438a7d2f06317c3d581b7189e1c9c04c80b90676362c37380d50d62116a05cc1a50e4e5e0c62f87ab010e29f457781f9121221ec471875301721ac407583572f6106de044842d170d035eaf38089170e06dc06b80eb034a317c1c68c4f02fa510c15f8aef0032)) (q (ReplayFast.packedGroup 6 0x4fc23880a7021e06e4007811900362dd40dc87b9250208340d184e30edd04e609f800f08e22b9409c84e91a2504e6053810f03722df408c813f001e11c49e5816b0711043e0878471112d043e087813908ce0464238815302f6067430d81e0833b11c4602417b82a604e42338119014e04fc007847102d6081407a817b195e2c14675838709ca32fc66f94bb0f460554a64417b823204fc007847108e6186c1cd8b1302f505ae1f58ba482a704e42338119014e04fc00d800f123e076429b816b02a64434106416b803604e408c891f03b2146423382050a15054e1018b7112da2b2c2768bde82730464053813f001e11c402e8d93169a00ac94083eb00560e842434119827211c409f8119199104e609f84e915f6046600d816a820b11ec21040a7850604fc0078105110a029c1c4410588e2029c09f8b3715ca041423984e91b1e370467484672daa190c6d94105820a03fc08c80a7027e003c2388139219a14646ca8cc48233054c053813f001e11c417a811882f70b8c6934153827e003c2388c5282330ca468f83a31a71029e213813f014e0cec2388473180e119c0a9819c814f11cc23880a719d204fc007847108e6117c62e8aed192202cc08c8086814f0754239813f0b8a006c238885d014e03fc8728259235d029e09f81d508e2158405384711d0a081409f800f01ea07bc0aa835c814f11cc09f85c50036003c44280ff218a029c0bd8bc883ab0cec4c3415795ca04b45be400f82ae003c3628bf4801f070407f815703aa01340078471054211c447041d981fe1dea0ebc61b0435055e00781d9027e075c087815705122e2c2388d0516e619142f28b7c83b3078c09f8c63001e07745bc81d883bb077409f81e318c6075c0ab81ed123e14dc63841ed86760db46f041e383ae14e442981d7295e233c463813f021e119c62b8c5506ee185c62d8a9b1ffa310a0eec99b03ad07660eb800f08e215ac9d041d7827e11c462e8471192211c40078b85074a043c68284731632003c238856b088d055e007847108e6055c0eb8c071bde2fac5b383ad03e204fc6d287ab0fc6220440984671bae33a46e083cb0a823ccc6f38ffd1b05075e0ab800f027e11c45e28d0508e633a46358c5d1922408c2234157827e07740ec800f08e211cc682817b03ee0eb429c81d712a635a40ab94c11ffa36820bdcb7b074605ec9d041dd801e04fc2748591169e2d120eccc0b001e2dc4a5788db1106501409f8bfc83af2a6ca5788d1267e14e49cc826110d905ee29a8b7c82af11cc2e2400f88e6070409f8157194e04fc0ab81c108e211cc043817b03ae09cc00781d5009a36fc3dc86c50e5e07745e6417bac62186c44b415782f603d40ea804d040a0764004854703c6167495c948d051a05546df815683c7075402683d303b305ec07f81d5009a0bfc36095a902463f7a0bdc1d9040a07540bd847101fe4f2417c8c0e83b3119c0ea833b038211c42398087066e076462e81e1adfa31ca0ecc473010e11c40ce8473010e247c98e80b318c9075e0e0833083ab0704213414f9bc20e340a741c18036287a0cecc6318aa2b8c62e8c5717fa02cc0fe864315ed054e5ff8c0b0166247c576815318e5055e09f836481ab32dc373802701a90076a748505085e4a2ca9d81ef003a00940ab4189806257e20b6c5df161e4ae20a9c1fb130104de30b844681071064041411d8b5608a208cc1fb088d043e23980868207021409b810e81e70d2c5aa40d995e60e7c56e40d183c233f205cd09123a211148e64063820642d412b90b5129a181c06d84650f5d013e0318ed90be602e414f80db0f8a009c0278e3926ee5aa41e88f0681730874031c13f009a03cc13880f3009a0d6c1438027009e17cc78385190fca0d6404d806301b215e45368add06b607e405c8c31184a12dc6118c0d01a23d8206cc5f3003204644bb8609004e013c78380d90ca2079c3469779052d0466013804f06b20d6c2f98063013603cc1438f070a320464231857882331f14437892081e7009c027835906b617cc031804d0fca2cc41e9406385be4c7c490404f8f8a018c1ad813d00d21a141ac952d2e4604742368709009a009c07983c71ca60a445fb804f13ca164a027c291009d03ce031835b027a04fc034891680c7009c3e28e39266a04f40ea8303023217ac2f884111dd2189c47e404f97ee0bbc5ff404b850e0f5c498403f827a013a01cc039173e2b041a18b9a807300e4563833d158500e61a4833f175d00ae18c81ed069a0fd2013c06b0b6a00ac34293a7004e00e4aea89110b6a00ac00c80390d0a1034168816d01e6012c0ce802708264e9c03585db007e06240eb80370d820b2caea84c10d620fe425582fd00c612649cb91cf03824942031c01905565e0413a95e32bba0c1448f8a191102018c3c0863d1026054c38e827722e20b0455b41d782da0b2c01c84c100960674209802b0d0a10342da93a700d600fc0c491cd248600dc0e0d3e7044d05b62da802b0a4100e60158685183a00ac5ae8463004e2cec34285db059600e40fd81c102da2ccc27584df1432190c6e741c1859600e40158b5d08c6009c59d80f308261a1403585db007e0d3c59984df1b9e4d44558403980562d742318027167603cc34285db0072057c0d3935116b613745b641a794ae296a0afcb5109ba2d5201cc04b033a) (q (ReplayFast.packedGroup 6 0x3c52641dd803225da0ecc00f1035075600c884083a7006451641d1801e2a820e0c00f1e1506fe00c8756836b003cb0740c38032030a071c00f01c506be00782108353003c54541a7801e2a320d1c00f152506760078a528337003c5354187801e29d20bdc00f14d905ae0078a5c82a7003c5394151801e29c20a6c00f151104fe0078aa88277003c5484139801e29ea095c00f149d047e0078a8e81a3003c52f40bf801e2a0203fc00f08ed01f60078a9480eb003c53c406399fa0d240684025962e04c4565401796ba0ecc00792bd08c6018c1d880751676005ca338cf90daa01cc1388c0710722bfc26f8cd6802f0ae485f84af07f254a4b8086a12492005c01285452a664c1203ad37716b9018e10981a680bb26a419a84ff0aa5011609888508043413c815802104ba0084808804520ae110ca6f4045804204ac01d813f105222348089597093207ac82990550b064162010d04f0042416402e90330bf60954095803b20561694031804502a6414c03a905708820fb486d874920b6105449c866680eb003c761807e80bb04ac01d902b0b4a003c02e865d021e01d405f90510b7e01f42f088eb105655d4827407da05601f482d82f305d21084034904280fb0b2c03186ce80bb003c05f805d036a04ea02ec00f017e415c08f805d208601a403e411fa0ae008482c8063023e413c2208ae5028613b47de8ce88043018c007868104de0544010406382721084031814c82a710dca6f414d8256053438c4151801e07420a6c13b0256413c24c84ab20aa415ca338f01036a3bc45158554825704ac258904e8287003c152413f8b4a564c67790108277108409cc4b3209d04ae013905a824b52b4131410f8d0a0884023810f08e604ea08cc1d304761d74b7140f781ee0312087c10f035a06cc0c986850441043e38d846f0d02002408c86c908e6043caaf91eb0e621eec45393f70d0a02fc1458f0b00521a7c00c938f047601d421d411988e6043c05f829500520d9a087c681001211cc9fb810f052a01a4aad83d5284e00a48f587310f761a7ca2f83650672530c9f7410f8d0a2fa4110410186ce0d949bc84f2817306d4201407d895e108201dc07d007648f402680b880fb430c932807d00ff12cc210407d807648f4031c0690e7d00ee03f803b084249940318445218600c422092790202129c93b4063a4ca00ec19d927d0d0201fc03190c300fa10e49388607085608f203fc03b084205a4572407da4f2499401d84212186066c0df844316f900ee01d927d017646447f792650776537c2209278807700ec19d80db018900ee01d927d00fa49948c8807f021e111420190c2821f095403e9265284a0b2c1678849242901fe02480ba80774994340803b095649e203ec33b00fd0126024807d261502ee86180b9a32249f40f5926480c7092c93e405f817211cc4d595ab00be1a0423280bb2c06018c21789f909fa42fa05dc46f112e1a1c209846f13ee50f202fc05f0d0a19dc343858d00ed02e623285fd052a017c237847300de104c08780b901762b942ee828b023237245548d011451046629484ed027e2a9a05dc0b900be104c087840f08ca17f4237847313560a2c65d8b5d0dd202ec21886cd07ca52e40a640bb80321a04b018a771286283205cc05f0826043c12a846f0d021bd43e089f705163e4401486e3281201fc166943d24ba02ec52580b8821f0a5433b868700ef3e3c09293831111017e09c812b0232163402f846f19d633243d8847300de47ec232810e80bf04e4095811908e6017c03b8a8680bf119409c812b00be046423781432baa28ca0a1c139025604642c6806f0d76050c0a8820128f24c620a8cafb09da332a0a1ccdd09da2bfa09cc58d02320a6c2398139210e017caea858d025624443408459008e09a209fc9fd1b6504e695e812b8232163423784730d021f040a885f308ca27dc01487190d6209d46018c830ac250f409583a3248a2e82095cc830ac250f430e83a3131e4d7c39383fe80bf046423786811e5e017c470411982321a04797827080bf017c2f987c10461046603f8681023200a413841198232575495e4119860e0c043518473210e0b2408c879127d90466237840f16ba162c26b40f5a5f203d2087ccc9150a27f466d4105835e06a40c940ff85fe06ea07ec4eb15c903d653993a114f5029e0519470810324cca2f87bd01020022048c0cb01fa050c427830f1225023e00782a280372ef40a2400f83820a0c238808f112e0a0c0478ae509d2029c048801b001e1464004400f850604640478ae508e611c46e087c910f2219c0078d3519a60e6c05387b90122006c0878e4f01fe03d46b8825b0a8e36f409784df294e36e46ae81550209043e1418119011e2b9423984711b821f244408813001e34d4669839b014e1ee4048801b16fa04acbda85e71b79023e04880a700360024087808f01223e7404880a7027e003c1ae83670f721b9c0028920821f023c048801b01fe388c25a892c811f043c04880a7027e006c0078471027a11b41af80f508f604e40a9808f05de0d7458e815503c9054e053854708ce10ba09cc01b0122029c007813d01ea11ec1af813f08e61da485a818706b9043e4c38118812304fc23880a7021e06e4007813d023204e4048816b084104e609c80a7021e06e408c815307d614bc9d041538272) (ReplayFast.packedGroup 6 0x48c0228126804704d400f806503aa419c01140658186020400fc01f0d8a06e409e806480730d2448f401f8d8a02c400f803909d230aa01cc0b10d8a2b7200fc0b10d7a1b0c03b81cf037e1b140dc8543003e2b040ce8b1f162e2b940948b1a803f1b0c35e8077037e150cb5280b10d8a06e409e81c50a32137c01c804f175a4ddc0908b75025a03440d1813b029a01f408f9629003d03466148c25051e308a01cc4df01621af43618077039e06fc36281b9021e04c40688ba917462df401c88388263137c08786bd0d8601dc0e780b10d8a150c3cc812d071605540b981310346052c0d441738d861af40df87990d8a34ec0a58d1482ab150c03b87990d7a1b0c36281b91a625ab40a5d60d058e074c418882e8263029c14787f91a8a352c45588af2c19043e2a180b10d861af403b81bf0d8a06e49eb8d25021e34845cf828f034d043e03b87990d7a1b140dc96ad1b1a0b1c26a88310b8502c608786bd0d8602c403b40398676035401c40b1839e02c2087c6bd0d8601dc0e781bf00fe04c403b804f175a1af436181c50d8a1e6436981b9037e1ee41078543003a04845be813d021e2aec086801f09be2e02098c6bd0d8a1b0c03b8799009e1b4c5d681b9027a06fc3dc81310722052c1078543003a048400f884b1892137c570401f8f321d9c00f81551c4631120aac9412eba4e1a0a5c0770d7a1b0c0e781bf00fd049e1ff84db09d22cb203bc75d135201dc9bb87b92afa158a091d07d09b613a456640778eba1ee403b86c5024d01de091875d0f72158c37286c503722a7403b84db177101de362875d0f72158c37281350c4226a42a1970100ee42fa09ac6c5037204f2091c75d0f72158c37286c5037204d41c3839d024e2ed426f8122826b1d743dc85630dca26a444486c50372049c58882af00720e4426f8b2a825335e4053412791120f0a091c387073a2b12053c1f3014d01b6045806c8233196417b4015809a005208ac681284104460458266821f04543d240958c0e0252080c75b04e103c6130832281df087c10d400384be000a072c8ad04b62812055c3bf06220c4c05540e183a2052a061c68101b6050a045c6810462036c340804d0116050a05bc92703925cca058c1c5011d02063dc876e80cb0434210405b877e032c08840578a964cac0c2854c8097299c02b8414806f00dca138403006e509c00f86c1009a0aac24681c10f7a0bfc035841514ce24d43ae8022806f1b145ae801f806e003400c86c10d9201ac087801f02860f1c3df8207038a012c09480e1035a1d7426784148097043c134401f8032003417d86c10d920bfc026858b016e02c40258b29024e007c02d8065080e1024506934b01864c849fb860c80b72ca411384d90e5e1e640ed860d141a084c9a5404b803202c405b810f001a013436286c10d920bfc091804b147e4fdcb4f808f06ca08a411b823501864c84121822b276e4d2a025c00d0d8200642a38493003e0bec3ae81230ec606cc149817305fe162c506806b006e1b141b288fb009500de00c800d05f61b0417f8be9008e0c742c58037024608e201bc047024e338402d8a0d03b50066201800d0d82550c02680370556124c3de81c105f61b1436482ff00d61d04040875d020203c4077932108c617dc075869700860954776934b0afa0a742ec8031003207b427580e48203046453489b481e3013400686c12a8600dc155849305fe01347ef404383960bac0214019a4da10dc2c7801881df1ef42c489350445020600686c1009a00dc3de8697021e02043b785891f7a0bec3628101011d00de077800d0d2e00dcaa182fb0d8a1b04364810f011e04d40b98155035e09f411b88bb03c64c840c580f1045504d6077800d0d8a0d92077c00d009a1a5c0e086c900d60d54143823b026a03bc108937481df043c19a80ef00fd04d6026810f0f221e64a2f820d0a9a1834078c42500fd00de00682fb16b100360068b5904ae550c35182c51ffa3d04973400d821e05fc006808e8033471c8f396ed237d00363df817f026a05e4aa1957701e20954035810f0e8201341eb8403103a266450983630d861af412c80192cba00347a08a0b00fd003677686f52f2e0a742be8fdf03a617dc01b810d0bb21084006830b07be014c1b5874721f90966361806b13d20cd4202857100fd05fe0bf835d050e04d20bfc13502f2550cabb828702aa0c843a58f6b04b105e602681b902f205fc143832082ff06e41b1804d02f2266209ac10f0d2e509c0bf8547030a4cac03f83fb026905fe1378129809a4fdc34b8069147e04a434b810f02860f640bf878484df043c34b8269a84e01fa0c2c1b92905024e04987390d9a4ce200cc0190309040600c8100801f003c28640f5801e03d2040c0190101049e00c81268097003c0254263803209e20c8c00f0321052e007814a8213003c084425d803213ca036c01900d900b6007802c84b7003cb0e408b801e022a12cc01905c1095e00783d482f3003c0bc4247803225c2121c019091103be00c80ee847b00648b84239801e1a4a118c00f0ce108a600786d8844f00645c642238032088a110c00f14a908760078af884370064613421380321a2203cc01900f1084600c8238841b00642354205801e29ba101c00f138907de007925483e3003c97c41ed801e45920f2c00f13f1078e00789c283c3)))) (q (q (ReplayFast.packedGroup 6 0xc0068017001200dc0358057009a0b2c2a19427174200041e68f41003100060c48e2323523bb437983e3119620a43f683dd000212cc064805103860b4c0f9818f1caa046a012c003001a005c01b804d04e1006671180251fbd005e1bd8002801b000c1838019003e4ddc00b8911003e006400b800d00064ddc1808003056e509c0048767003e015c2a1970102ae118c28c8fdf004a026c0b484b3093a2cec0af928908322b3c597903716c5009686a90ca8033003400193770012150ca13815700325e2c00f89108033015c3b396032a86464c85f400d8012000c9bb82b9003e150c180965f122200169738c66800700640128003003e018421040038006006401282b90012022c3de89210e2e00140158e23001900ae004808b0a86509caa193771786123c1f883408007009400c80090006022c2a1856f0f7a509c3c8879901be248451889d712462114a9d95431c460212012c0090006150c3de806b124200943cc881d146100960048543000601ac04587bd0ed61cb420685ce801b4ddc4e440038012150c28c942708c6003403b937701c201841c4842101f64f5c00180250056020c01e4061a84e4ddc07084630012150c0308c2f01f60ae44e4802b007a0e741478da280c3509c9bb80e108c600242a1801905722724015803d051e0094610834d167900961a5834f16350066a13810c800702e400180c31072059c012400d801a2b94a138b7d00460064078861f18450066004854306ce0d8c143919d07610036011808b284e006403181c10806018416b800d14cd018e045810d1c450066004805700c6184c10b400981161ef40808107020a509c155945f1446002408685868013008c045945b0202036c0839427001200645be8ae5071202ac27280f28203022c00487bd0ede040423041078116002406d87bd0ede118401b8100820b036c045800901df0bfc35240dba6ee01fc23080ef01b60aaa077c0ef01b61182077c1050f7a509c004876f0e5e041c364825d0212550c39f8301277608dc077410984e21182083c0230f7a517c082937708c2509c1388a231f1e29dc1284105809a00242308023050e09c401b836681f750ec61740f389d636ea078cae509d63352055cc2f072235ca042d42701e101f65728b7d025a3154b5684eb010a04fc6c0807c80e70a1c03940918c8a032c1df80ab0121003e3228474800701bc007800281e3257c1284097810203c402b809681e3008c08887bf284e022c309876b00be1cb422a93ee812f022ca2f93f702221efc1038785012e06f2043c255010100a6014808681af00a408440d18052301a05cc0292f3902d6014832a816300a465340ad80522c62050c02904390256014865a811f00a46a0408d80523542042c0291b8d015e014876700c6015c04285432a760a140c880850a86118c9a54085803e267a03fc029011d01ce138806d80520f1a02bc0290ec61d744ad805704ba1d9c00f806d04ae509c03f8429010a0c0401b8072810b53940d880b080db1d8c3ae895b00ae09740368085005215bc2a1801f00ae1d9c03183351bea4e9c3b1875d12b6097404a832f05324e4420a40858ec61d744ad805704ba118c036c0291c5601fa02bc0290ec6015c15a806d00fe115400f8063086a02144978414810b08bc3b18057056a007c031875d12b6520c7c383350ece0a440408125064e0f5c05040818052050a02bc06d003e1d9c02b807384e22382036c01f2906018c19a87630eba256c2b78081065e57ba031c02908ae4a2c2a1807e80c3018402685b90f7a1daca13840312ca1cac3de804d0ed61cb4309960d06e501860268009009a591403080630f7a509c155954312462482031c04d0b7259140318047808e100c0d6823880c700a420a805f08ba0ff4036822880c30eec034804d2b42002202fc02900fd016600f808c805300a4340827100b211bc8b740598052035a001c3f9000501064e380fa805311bc014899e807b018c67e80f31671000e00184130185000e0618003007a42c402380732302492c02480610572490c0208f2f239a01642b98273078e017c201403d810a000c045924d00e64604347809b007a4b448f980b504e602b448340858006030c7d091f3010a02e405ac08b249a47cc2fd9181216200f4039868f078e197407882d9016a23b497e8d0d072248d205cc0851f4242c403980b905a6066a05cc05f078d0216045924d0bf63e848588085230201cc1398bd5049d02b62fd808504e6093c97e88ed107a1fd40568fcd075648d2001c0c30006063420190b10172034415c40b98186000c0c691810d1e01cc20190b12aca473467788210fa25dac20792471382490a001c0c30116493403991812496043c8589235000602e420182b9036606b402082ed0ee6103c08e8247248620a408385bf101204cc2758a34800748d48f9808b249a01cc8c0868f24921d34001920b1e5e473420792430806041415c84f1094657cc1b49247104208cca85410f813608ba039c10f049601ca087d181249a099491a40d1832e48d2061d0450186022c82640c3818612ac82540c38186403c0f5902881870eec1fc90448163262411e40819f0e0f3cbc881ee80fb1ed451e4077803e1c62032c0cd2c3d011626f8cce8047007c0458224803f008c00f86c501163d0c7de813503721ee43b781d50906) (q (ReplayFast.packedGroup 6 0x1b42b4805f0022186c00383fb0fa6105c095800d0a5e4f42006c8d1115214bc225400795d2004430d800d0256080400388c1117a1ff447a88cf01d219949e88f3f0f6e01bc2ed8519144a0052003c12b002214bc00340158ad2022c08c84e1002a5784641401596ca01645b140078c3651bc10087b327a2075c6b297332d3623440e680c70192001c3c086410c7e210c4548017089a112c2d18015082e05dc2634011825608044a8801116122bf430b8433076a234c4688af5117e22a4226844b082e00ac22787d307de0fec580823f003617940e680c7019216b43c086410c7e131c2ab8007002900ae095820100222c2421988d511ea185c3d994c715fd0046006812b0ad2017c0088097160614747f48af50fa6008c1fd95d3160d00362b4800d0c2e186c58480232c6100362b4812b05a6017c060800d16e22bd429b8a2111a222a422584170fa60fec601400d825600ac29b9341074e0032015c56900be14bc09580c1157e252422782010f664f440eb8d652d365ccc46988d10f02190431f81cd018e032400388bf1152113422585a3082e00543e983ef07f6131c5664025a95e2344471933f119e219c29c87270732203ca6884f5270221c4004401f841205f41be8383085a0af43c9801f0f460a1403395ef048e0454138401f81ba091c5224009a9b20004618802529b2007c610800300021b3c0048c2e804b536400f80991841007e01280290f6a05ec00f83c929b200041269702804b22043ff817b003e53640008025175634e405384631a850096a6c887f11ea00a400f802b16fa35b4012402b805205ec9768c22804b118c5d1401fa9b2118ca6c8001003e2c8c0158d42803f007c0bd81ff004a023c2288d2e804b009461787ab003e06340bd81ff019a00a432187551eb25c0c30c8617110221fc3ff88b311ea4c64a008fbf015200cc02a80ed2a2a16fc3f887d12a81009600f94d929aa146401680290dea05ec0ff83c9088e009430b8d48805b05ec0ff808f026e34ba00fcc2529b2000400f8b23005734e4a6c8001011a05ec1b08839185e0cec1a180d51a1d007e1c68c1f003e1bd4015833b004a00a2015c26327d900960bd8947107255b44ee89df003a2b9200fc17b185e00a400f883901f9007e0bd8c2f29b207fc1e4946913921ad403285950136521458d401d819a190c3da81ff0772220443c887f0ffe22cc47a931908a6531c03885bf0c2a1844a4a85e30e42239407c87d10dba0fda00cd36d119e4d1446b88db0c8a42643ea87b31fd224f49b989130066040c1b7837100b6002c048815d0df20d4c4308e468023025caf0400d8f6608049e8969b1c2202946b288d3119e234446d944b0f021df432186410c7e5ccc43388c7108622a40e481cd018e0324003844b089a0f842d18017002a13dc2119317114a228c0068819055a0e5c008869a802b0f8400a8423262e228c2408818802f085410c826a802b11fc23e936e80230f8400a882b001a232c135821906d6004425284bd0fb900564528423094a13da006c83f1056094c465826a80131bd43a0803e80074ddc7de800d06b600240d2804d045e000a004c00d06b60004004855307123ff43764009809e5e6c00b846306b20d6c026820f0f96000420a801521c2395c00484910d3e05f4025942f2f4900260f48281050e002435095f4802f0034572835b009a00040238221081e005c5be91b500f608bc1488044802f2b946388183184500361ac800d009e3ef4023841506b606940218463009a0cec37a8001002a024c00b8fdf0afa00c405a80b1014200a412a82870cbe185ca248a4b1882306c36f81490415005e1ad800108c63ef400681a5009e011c20a801521c2083c3e580170a5a3d0406b828703b1005e383869700ba0a1c0f44015841e1f2ca0983752c2a24840e38501146100367de835b002a088400640159f7a118c10787cb002a007427e89210e720c740064015809a388c5d0801505da46a200ac029009a46a40268ba11c46118c1ac835b048a000400b81670029005e0ce8b1715822c8c0f9819700c90056000816302b600540f080cd26321fe43ff89011ada343c5d583bd031e044a00ac2ed025a2e8a006c463041e1f2c2b8804f06b20d6c02686f50002003472b8707002a54b4236813d25b209044f2852d07c606245d091a929ea00a412282d5062a423c24c80530c36326200ac00d0e0e0d6c231804f009a000472b90e1041e1f2c2b8841507de005404a82870522034460080b11816033c0cd4015842e039a006c463041e1f2c027835906b61bd4a0983752c2a4e7c2dd86e1001a248420a8141269e0392006c20f0f9615c402680012a5a11b409e81ab045a37ec25689190702038c14382911956022405d918d0042014c16e400981623f7a001c29117fd0006a1380090a32150c000800d002a0eec00b80190046000c03e807317fd000e0008015002e1ef4004801f0a86000c1dd816c802f00040778016803f005400080090a861ef4a13861310aa27ca00cc0151785005e00a80010012509c01683bb04e1005600a8008801b022c004800104aa405c1484003a72e53d4396876a8003000c3de8009001a005c0008543058e007c01b8057009a006200fc2fb270e077c364801f105e01e41d840018002509c0128017003e00ac0ab8420805703f45e94001804a) (ReplayFast.packedGroup 6 0x43c0cc401b805206d44d987250016032c32283bf135e00ec3d387d7013a027c00d801f101a23dc48a81a10cd253849c0930702c216f430886f70d16525200fc0cb0c8a0efc9a288c702264dcc27c81470c0202ba005c0cb0015007606589b3036a00a47fe8c4d1e7a002e1cc800b003704b4478400b8732032c32283bf0f4e01c400d884d10d6246c005827b260e092200dc813022e056427a4019800605c40b78c851ffa313200ac2870019003e0148025004652bc46a88f50ffa233c9a287a70c8a003cb9b80cb26e6538413d859f0b82399c41b88e709da178a009c031033e01b2001c00d00060062006c007005200840fd800d0032006c0138013003e4fcc43f88f50dea00a44d189a708c600746324013804e004c00680190f8600840008029071a33d4231802d275e312c00a8c46805b0004006801301020084013839f00820022013c019001a006c010800118e2009c19d80d51bc1009e0ca80288027006c003802103f60004014801327e622040138b8b08d231c2013c021000e07ec009801f16fa00a49f988811026009c09697b509ea31a47fe8c44804f008400381fb0026007c0008da8803f1144014401380fe0064003802103f60004014824d16f2004c00f83a516fa2ddc30b8343029246ccb5a89810f0221f45bf885f2836394a00fc019000209345bc801300360034010802918e237840ca401b800202fc003802103f600a400d93f310f6238c00f81510c46061a00fc0bf1ffa061c050942d00e9006e0008021001a006c03f8087033602fc1cf801f03e1006e0038021000202fc0b581fb02ea00b40b7801a803f007c004401b80ea3ff40a8401981d613ac0034013856e0aa40ef837c801b00840008037001200e4006889700661e7c00993af02164e82009d48b2879003601c80370012022c003802103f600a43da8087000202cc01e8343274202040098b7903ee3ff403f855104e600640068b8b16ee185c2f2801b056e18fc492922c801b028c00688d8803302cc0458029240e185c5c580a3004d004e0438007004207ec01c818d0166000401e834f274200dc0148043003200c4004833b068603ac01a802f01161b9c00981b704e100d60598029057e05f421693ed06fa31040c0871f0f0e185c16181450bb61ac401a4043800e008400081fb007200f40598037001203d42168204807b00a4059936d11b6220cb5a8020807300dc0048007004207ec0008029015a31ac648813901664bb42238b85253e05f4216837d210230ec15391b3128e05243c0831a806f001c01081fb000200a41658349006602cc01b80ad1922117c223403780720082019c41f0003000401e4023850e00c2003c023006e0a1c0034023808e0114010802301b24cf40218aed00522bcca0f8abb057e05f4a2181dd00662b9405a80b3137a006c19d86b119724fb2023c043133d0116021803d00862bb401093a10a622bca021c00700860a1c01b4043800e00040108045267a0364579802902562b949768042808b04ac0ff8af3005202d42248ae480872aec020c01f00fd00fe0c6856a8077022c12a818d0d2e0a4201bc037007600f6011899e807700a401b8aed006600c43228af30bca2b9201bcae50256000c0008031005202d457980eb0c8a2904a5a87a711f22aec471852d2b862baa013c533025a02da00ec01d004d00ce10081fd025500c603f8031182a000c07584eb15b500c62748ada805f0084840879f029e263c6f0402da80a220443b8813074a14fc39283252f6a12a4a4b402b98160a1c60d40278c864b92010c02109d62b8a010c15315c607e40148c550166008462e802b18c6185c708801b0b421794320863f133a26843599494804300a40158c6302a600846218c5501a62dec05980eb0f8633d42318c5b18ae508c4648d6c80433ff401080268057008c075402792f22b8a010cc5b005200046318c5508c6315c00ac0151ad90046045803b0042431404580111949005e0028a00802300440458290802300440138255002e0204797802b06aa2c9c20a402b84aa004400b80ff00120134158812f000d005e79782550116005c158890300563eca008c255010201b400b800504fe09f400883d907ae00bc0208008805705940034017acae01a402480c4800b00140be8696800b00140628017040e064a00bc0f7000b1a5c00297a503020d549f6806d0f261e4418b8ffd017a005c10184930056079c26a8c668057283414285d51485001600b83171ffa0764249800506c5005ea5b835b037607641ad800906b21f14027837d0e6a0aea008c2f1060e0022006c165016d001e57280290256001c00b802d005600c4019800d158e2cfc01b800116890036003802b006200cc016812b002e00345b48ad1002200de3d38541075a07d4480891b27e10036003802b006200cc01680170d2e04ac1698001000637c456a943f001900ce5828afb00062c1a015c02d005500c61e48080805b001c30b861b160a0004584402b800e2bb40008af3000237c437a812b002e0b4c34b853b0d6a439487485530d9e009c873870121720bec86297810729005e040801700560004579402b800e2bb200bc007002e14b4576401795b200ac575801715cd00ae003846315d9005e3d3861b04d900562c289008023008c5b5400d96de00045b440078256001c0528ad8800f))) (q (ReplayFast.packedGroup 2 0x5f40028017037a0794008401589d2001a007c0070002000c2748c90801700040058003017e00ec0148c91001a31c44be802a8017001c001800b09d204e2005c003000e00ec00584e91809002e014818d000e000c0da800d0002003c4d98015006200fc00c801d190a1c940058c4d003628bc4b38c3b0292) (q (ReplayFast.packedGroup 1 0x267c0018015180a00a4000935b00162e1400787a7001a001cb89804f00122eb41d486b9025e30ecac28005189a3cf49b0885b0ea100160368273040e) (ReplayFast.packedGroup 0 0x1c27480010052003c0038003036a022c0068139050e004c63540018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35225 : (runProg 6 (evenMask 217) (s35225,get4 s35225 0) p35225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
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
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h84 h85 h88 h94 h98 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,Z6708,(R u1 Z3 1)⟩,⟨(R u15 Z767 15),Z4498,(R (R Z7451 u85 85) u98 98),(R u15 Z767 15)⟩,⟨(R u100 Z1799 100),(R (R Z5200 u20 20) u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2719 49),Z5960,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3618,(R (R Z6906 u82 82) u94 94),Z194⟩,⟨(R u88 Z1165 88),(R (R Z4783 u20 20) u84 84),(R Z7733 u98 98),(R u88 Z1165 88)⟩,⟨(R u42 Z2093 42),(R (R Z5301 u20 20) u84 84),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6106,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z396 88),Z3831,(R Z7070 u85 85),(R u88 Z396 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4946 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2328,Z5486,Z2328,Z2328⟩,⟨(R u44 Z3091 44),(R Z6252 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4146,(R (R Z7228 u82 82) u98 98),(R u79 Z656 79)⟩,⟨(R Z1496 u94 94),(R (R Z5067 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2526 113),Z5700,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),(R Z6519 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3488,Z6742,(R u65 Z26 65)⟩,⟨(R Z885 u20 20),Z4640,(R Z7593 u98 98),(R Z885 u20 20)⟩,⟨Z1896,(R (R Z5224 u20 20) u84 84),Z1896,Z1896⟩,⟨Z2776,Z6007,Z2776,Z2776⟩⟩,⟨⟨Z261,Z3666,(R (R Z6936 u85 85) u98 98),Z261⟩,⟨(R u88 Z1232 88),Z4857,(R Z7766 u98 98),(R u88 Z1232 88)⟩,⟨(R u42 Z2142 42),Z5327,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2946 113),Z6138,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,Z7114,(R u65 Z449 65)⟩,⟨Z1370,(R Z4977 u76 76),Z1370,Z1370⟩,⟨Z2352,Z5534,Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z6290,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,(R (R Z4211 u20 20) u84 84),(R (R Z7255 u82 82) u98 98),Z694⟩,⟨Z1514,(R Z5106 u102 102),Z1514,Z1514⟩,⟨(R u49 Z2543 49),Z5744,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),(R Z6556 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,Z6817,(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4714,(R Z7642 u94 94),(R Z967 u84 84)⟩,⟨Z1941,(R (R Z5246 u20 20) u84 84),Z1941,Z1941⟩,⟨(R u63 Z2811 63),Z6040,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z298 u102 102),Z3721,(R Z6988 u94 94),(R Z298 u102 102)⟩,⟨Z1282,(R Z4907 u76 76),Z1282,Z1282⟩,⟨Z2189,Z5361,Z2189,Z2189⟩,⟨Z2998,Z6168,Z2998,Z2998⟩⟩,⟨⟨(R Z510 u106 106),Z4030,(R Z7135 u98 98),(R Z510 u106 106)⟩,⟨Z1398,(R Z5009 u76 76),Z1398,Z1398⟩,⟨Z2368,Z5563,Z2368,Z2368⟩,⟨Z3177,(R Z6409 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R Z723 u94 94),Z4266,(R Z7305 u85 85),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5140,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z5811 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3295 127),Z6599,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,(R Z6844 u98 98),(R u65 Z118 65)⟩,⟨Z1086,Z4757,(R (R Z7691 u94 94) u98 98),Z1086⟩,⟨Z2029,(R (R Z5266 u20 20) u84 84),Z2029,Z2029⟩,⟨Z2870,Z6070,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3773,Z7026,(R u79 Z346 79)⟩,⟨Z1299,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1299,Z1299⟩,⟨(R u44 Z2248 44),Z5406,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3045 127),(R Z6210 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z576,(R Z4092 u76 76),(R (R Z7177 u82 82) u94 94),Z576⟩,⟨(R Z1443 u76 76),(R Z5047 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5655,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,Z6470,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z748 79),Z4406,(R Z7361 u98 98),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5171,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5858,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3335,Z6662,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3418,Z6713,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),(R Z4518 u102 102),(R Z7567 u94 94),(R u79 Z788 79)⟩,⟨Z1811,(R (R Z5206 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u113 Z2738 113),Z5982,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R Z6915 u82 82),(R u1 Z206 1)⟩,⟨(R u88 Z1211 88),Z4799,(R Z7742 u98 98),(R u88 Z1211 88)⟩,⟨Z2122,(R (R Z5305 u20 20) u84 84),Z2122,Z2122⟩,⟨Z2912,Z6118,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R Z7080 u85 85),(R u1 Z414 1)⟩,⟨Z1341,(R Z4951 u76 76),Z1341,Z1341⟩,⟨Z2339,Z5516,Z2339,Z2339⟩,⟨Z3106,Z6260,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),Z4174,(R Z7237 u82 82),(R u79 Z660 79)⟩,⟨Z1502,(R (R Z5071 u20 20) u84 84),Z1502,Z1502⟩,⟨(R u113 Z2530 113),Z5705,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R Z6531 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z6752 u82 82),(R u65 Z30 65)⟩,⟨Z889,Z4648,Z7604,Z889⟩,⟨Z1913,(R (R Z5230 u20 20) u84 84),Z1913,Z1913⟩,⟨Z2788,Z6023,Z2788,Z2788⟩⟩,⟨⟨Z268,Z3672,(R Z6960 u94 94),Z268⟩,⟨Z1236,(R Z4874 u102 102),Z7775,Z1236⟩,⟨(R u42 Z2146 42),Z5332,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2955 113),Z6147,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,(R (R Z3907 u20 20) u84 84),(R (R Z7118 u94 94) u98 98),Z459⟩,⟨Z1381,(R Z4989 u76 76),Z1381,Z1381⟩,⟨Z2356,Z5539,Z2356,Z2356⟩,⟨(R u63 Z3137 63),(R (R Z6308 u85 85) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,(R (R Z4222 u20 20) u84 84),(R Z7270 u82 82),Z702⟩,⟨Z1518,Z5112,Z1518,Z1518⟩,⟨(R u49 Z2547 49),Z5749,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),(R Z6562 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,Z6823,(R u65 Z63 65)⟩,⟨Z1038,Z4726,(R Z7648 u98 98),Z1038⟩,⟨(R Z1946 u40 40),(R (R Z5252 u20 20) u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2834 127),Z6051,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3735,(R Z6993 u98 98),(R u15 Z305 15)⟩,⟨Z1287,(R (R Z4912 u76 76) u102 102),Z1287,Z1287⟩,⟨Z2229,Z5369,Z2229,Z2229⟩,⟨Z3009,(R (R Z6176 u82 82) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z518 15),(R Z4049 u76 76),Z7148,(R u15 Z518 15)⟩,⟨Z1406,(R (R Z5023 u76 76) u102 102),Z1406,Z1406⟩,⟨Z2390,Z5577,Z2390,Z2390⟩,⟨Z3194,Z6419,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4282,Z7330,(R u15 Z732 15)⟩,⟨Z1606,Z5147,Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R Z5816 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3299 127),Z6614,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3593,Z6861,(R u65 Z129 65)⟩,⟨Z1096,Z4767,(R (R Z7696 u94 94) u98 98),Z1096⟩,⟨(R u104 Z2064 104),(R (R (R Z5280 u20 20) u84 84) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6079,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3799,Z7036,(R (R Z376 u24 24) u40 40)⟩,⟨Z1303,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1303,Z1303⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5412,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3056 127),(R Z6220 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4106 u76 76),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u44 Z581 44)⟩,⟨Z1447,(R Z5052 u76 76),Z1447,Z1447⟩,⟨Z2454,Z5660,Z2454,Z2454⟩,⟨Z3224,Z6479,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z752 79),Z4426,Z7376,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5186,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,Z5864,Z2678,Z2678⟩,⟨Z3353,Z6668,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R Z6720 u94 94),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),Z4542,(R Z7580 u94 94),(R Z810 u76 76)⟩,⟨(R u100 Z1854 100),(R (R (R Z5213 u20 20) u84 84) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2755,(R Z5990 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z225 65),Z3642,Z6920,(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),Z4818,(R Z7747 u98 98),(R u88 Z1218 88)⟩,⟨(R Z2133 u106 106),(R (R Z5309 u20 20) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2926 49),(R Z6126 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R Z7097 u98 98),(R u1 Z426 1)⟩,⟨Z1350,(R Z4967 u76 76),Z1350,Z1350⟩,⟨Z2343,Z5521,Z2343,Z2343⟩,⟨Z3115,Z6271,Z3115,Z3115⟩⟩,⟨⟨Z682,(R (R Z4190 u20 20) u84 84),(R (R Z7245 u82 82) u94 94),Z682⟩,⟨Z1506,Z5077,Z1506,Z1506⟩,⟨(R u113 Z2534 113),(R Z5722 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R Z6538 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z6781 u85 85),Z35⟩,⟨(R Z940 u20 20),Z4684,Z7631,(R Z940 u20 20)⟩,⟨(R Z1920 u102 102),(R (R Z5234 u20 20) u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),Z6028,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z281,Z3684,(R Z6972 u98 98),Z281⟩,⟨Z1257,Z4892,Z7813,Z1257⟩,⟨(R u44 (R u42 Z2150 42) 44),Z5337,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z2965,Z6156,Z2965,Z2965⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z3982 u20 20) u84 84),(R Z7124 u94 94),(R u42 Z478 42)⟩,⟨Z1388,(R Z4998 u76 76),Z1388,Z1388⟩,⟨(R u42 Z2360 42),(R Z5553 u102 102),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3153 127),(R Z6319 u85 85),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,(R (R Z4238 u20 20) u84 84),(R Z7289 u82 82),Z710⟩,⟨Z1522,Z5127,Z1522,Z1522⟩,⟨(R u49 Z2551 49),(R Z5791 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3271 63),(R Z6567 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3553,(R Z6830 u94 94),(R u1 Z90 1)⟩,⟨Z1048,(R Z4735 u76 76),Z7654,Z1048⟩,⟨(R Z2001 u40 40),(R (R Z5256 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6059 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R Z6999 u98 98),(R u15 Z320 15)⟩,⟨Z1291,(R Z4917 u76 76),Z1291,Z1291⟩,⟨(R Z2236 u108 108),(R Z5385 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3015 u106 106),(R Z6188 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4057 u76 76),Z7159,(R u79 Z555 79)⟩,⟨(R Z1416 u20 20),(R Z5030 u76 76),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R Z2398 u102 102),Z5585,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3199,Z6447,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z739 15),Z4302,Z7341,(R u15 Z739 15)⟩,⟨Z1629,(R Z5161 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z5828,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,Z6623,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3601,(R Z6890 u94 94),Z146⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),(R (R Z4772 u20 20) u84 84),(R Z7709 u94 94),(R (R (R Z1127 u82 82) u85 85) u94 94)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R (R Z5284 u20 20) u84 84) u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u88 Z2889 88),Z6091,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3816,(R (R Z7042 u82 82) u94 94),(R u88 Z382 88)⟩,⟨Z1307,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1307,Z1307⟩,⟨Z2295,Z5417,Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R Z6228 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4114 u76 76),(R (R Z7200 u82 82) u85 85),(R u15 Z622 15)⟩,⟨Z1456,(R (R Z5057 u20 20) u84 84),Z1456,Z1456⟩,⟨(R Z2503 u108 108),(R Z5676 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3228 u94 94),Z6491,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z759 15),Z4458,(R (R Z7423 u85 85) u94 94),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),Z5190,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2687 100),Z5872,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3372,Z6691,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z6731 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4616 u102 102),(R Z7587 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R (R Z5220 u20 20) u84 84),Z1873,Z1873⟩,⟨Z2768,Z5998,Z2768,Z2768⟩⟩,⟨⟨(R Z244 u85 85),Z3651,Z6930,(R Z244 u85 85)⟩,⟨(R u88 Z1228 88),Z4844,(R Z7758 u98 98),(R u88 Z1228 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5313,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u49 Z2932 49),(R Z6131 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R Z7107 u94 94),(R u65 Z440 65)⟩,⟨Z1357,(R Z4973 u76 76),Z1357,Z1357⟩,⟨Z2348,Z5528,Z2348,Z2348⟩,⟨(R Z3121 u108 108),Z6280,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z689,(R (R Z4202 u20 20) u84 84),(R (R Z7249 u82 82) u98 98),Z689⟩,⟨Z1510,Z5087,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z5730,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3257 127),(R Z6547 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z6806,(R u1 Z39 1)⟩,⟨Z963,Z4698,(R Z7637 u94 94),Z963⟩,⟨Z1931,(R (R Z5241 u20 20) u84 84),Z1931,Z1931⟩,⟨(R Z2804 u102 102),(R Z6034 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z294,Z3706,Z6980,Z294⟩,⟨Z1264,Z4900,Z7842,Z1264⟩,⟨(R u42 Z2154 42),Z5350,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u42 Z2984 42),Z6162,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R Z506 u76 76),Z4006,(R Z7129 u98 98),(R Z506 u76 76)⟩,⟨Z1393,(R Z5004 u76 76),Z1393,Z1393⟩,⟨Z2364,(R Z5558 u102 102),Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R Z6347 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,(R (R Z4250 u20 20) u84 84),(R (R Z7296 u85 85) u94 94),Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5134,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z5803 u102 102),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3291 127),Z6580,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R Z6837 u94 94),(R u1 Z104 1)⟩,⟨Z1082,(R Z4747 u76 76),Z7677,Z1082⟩,⟨(R u104 Z2007 104),(R (R Z5262 u20 20) u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2852 127),(R Z6063 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,Z7013,(R u79 Z340 79)⟩,⟨Z1295,(R (R (R Z4921 u20 20) u76 76) u84 84),Z1295,Z1295⟩,⟨Z2241,Z5392,Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R (R Z6194 u82 82) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z567,(R Z4072 u76 76),Z7169,Z567⟩,⟨Z1427,(R Z5043 u76 76),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5604,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,(R Z6454 u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z744 79),Z4374,(R Z7353 u98 98),(R u79 Z744 79)⟩,⟨(R u88 Z1650 88),Z5167,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2645,Z5833,Z2645,Z2645⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3614,Z6899,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z4779 u20 20) u84 84),(R Z7727 u94 94),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5291 u20 20) u84 84),Z2083,Z2083⟩,⟨(R u104 Z2897 104),Z6099,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3827,(R Z7052 u82 82),(R u104 Z392 104)⟩,⟨Z1317,(R Z4939 u76 76),Z1317,Z1317⟩,⟨Z2319,Z5426,Z2319,Z2319⟩,⟨Z3080,(R Z6234 u85 85),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z645 79),Z4126,(R (R Z7217 u82 82) u98 98),(R u79 Z645 79)⟩,⟨Z1471,(R (R Z5061 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z5685,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3235 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4470,(R (R Z7440 u85 85) u94 94),(R u15 Z763 15)⟩,⟨Z1791,(R (R Z5195 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z5955,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3392,Z6699,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3405,Z6710,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4502,(R (R Z7452 u85 85) u98 98),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),(R (R Z5202 u20 20) u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2727 113),(R Z5964 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3619,(R (R Z6907 u82 82) u98 98),(R u1 Z199 1)⟩,⟨Z1174,Z4794,(R Z7738 u98 98),Z1174⟩,⟨Z2095,(R (R Z5302 u20 20) u84 84),Z2095,Z2095⟩,⟨(R u88 Z2903 88),Z6108,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3832,(R (R Z7071 u85 85) u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4947 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2329,Z5509,Z2329,Z2329⟩,⟨Z3093,(R Z6254 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z657 79),(R Z4154 u102 102),(R Z7230 u82 82),(R u79 Z657 79)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5068 u20 20) u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2527 113),Z5702,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),(R Z6522 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,Z6746,(R u65 Z27 65)⟩,⟨(R Z886 u20 20),Z4642,(R Z7594 u98 98),(R Z886 u20 20)⟩,⟨Z1897,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1897,Z1897⟩,⟨Z2778,Z6008,Z2778,Z2778⟩⟩,⟨⟨Z262,Z3668,(R Z6938 u85 85),Z262⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4858,(R Z7767 u98 98),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2143 42),Z5328,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2947 113),Z6139,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3884,Z7115,(R u65 Z450 65)⟩,⟨Z1371,(R Z4978 u76 76),Z1371,Z1371⟩,⟨(R u42 Z2353 42),Z5536,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3126 63),Z6292,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,(R (R (R Z4217 u20 20) u84 84) u102 102),(R (R Z7256 u82 82) u98 98),Z695⟩,⟨Z1515,Z5107,Z1515,Z1515⟩,⟨(R u49 Z2544 49),Z5745,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),(R Z6558 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R Z6818 u94 94),(R u1 Z44 1)⟩,⟨Z969,Z4716,(R Z7643 u98 98),Z969⟩,⟨Z1942,(R (R Z5247 u20 20) u84 84),Z1942,Z1942⟩,⟨(R u63 Z2814 63),(R Z6042 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z299 u102 102),Z3729,(R Z6989 u94 94),(R Z299 u102 102)⟩,⟨Z1283,(R Z4908 u76 76),Z1283,Z1283⟩,⟨(R u44 Z2191 44),Z5362,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3002,(R Z6170 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4038,(R Z7136 u98 98),(R (R Z511 u76 76) u106 106)⟩,⟨Z1400,(R Z5010 u76 76),Z1400,Z1400⟩,⟨Z2377,Z5565,Z2377,Z2377⟩,⟨Z3186,(R Z6410 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z726 15),Z4267,(R Z7321 u94 94),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5142,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),(R Z5812 u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3296 127),Z6600,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R Z6845 u98 98),(R u65 Z126 65)⟩,⟨Z1093,Z4760,(R (R Z7693 u94 94) u98 98),Z1093⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5267 u20 20) u84 84),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2881 u24 24),Z6071,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z3774,Z7031,Z349⟩,⟨Z1300,(R (R (R Z4926 u20 20) u76 76) u84 84),Z1300,Z1300⟩,⟨(R u44 Z2249 44),Z5408,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3049 127),(R Z6212 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4098 u76 76),(R (R Z7178 u82 82) u98 98),(R u44 Z578 44)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5049 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5657,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,Z6471,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z749 79),Z4410,Z7364,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5179,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5859,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3341,Z6663,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3446,(R Z6714 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z4522,(R Z7568 u98 98),(R u79 Z792 79)⟩,⟨Z1817,(R (R Z5207 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z5984,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3635,(R Z6916 u82 82),(R u1 Z211 1)⟩,⟨(R u88 Z1212 88),Z4814,(R Z7744 u98 98),(R u88 Z1212 88)⟩,⟨Z2128,(R (R Z5306 u20 20) u84 84),Z2128,Z2128⟩,⟨(R u49 Z2914 49),Z6120,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R Z7081 u85 85),(R u1 Z415 1)⟩,⟨Z1343,(R Z4952 u76 76),Z1343,Z1343⟩,⟨Z2340,Z5517,Z2340,Z2340⟩,⟨Z3108,Z6262,Z3108,Z3108⟩⟩,⟨⟨Z669,Z4178,(R (R (R Z7238 u82 82) u94 94) u98 98),Z669⟩,⟨Z1503,(R (R Z5072 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z5707,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),(R Z6532 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R (R Z6753 u82 82) u94 94),(R u65 Z31 65)⟩,⟨Z917,Z4676,Z7611,Z917⟩,⟨Z1917,(R (R Z5231 u20 20) u84 84),Z1917,Z1917⟩,⟨Z2790,Z6024,Z2790,Z2790⟩⟩,⟨⟨Z270,Z3680,(R Z6961 u98 98),Z270⟩,⟨Z1247,Z4877,Z7806,Z1247⟩,⟨(R u44 (R u42 Z2147 42) 44),Z5334,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u113 Z2956 113),Z6148,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z471,(R Z3939 u102 102),(R Z7119 u94 94),Z471⟩,⟨Z1382,(R Z4991 u76 76),Z1382,Z1382⟩,⟨Z2357,Z5540,Z2357,Z2357⟩,⟨(R u63 Z3140 63),(R (R Z6310 u85 85) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,(R (R Z4230 u20 20) u84 84),(R Z7271 u82 82),Z704⟩,⟨Z1519,Z5114,Z1519,Z1519⟩,⟨(R u49 Z2548 49),Z5751,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3268 63),(R Z6563 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,Z6825,(R u65 Z66 65)⟩,⟨Z1044,Z4732,(R Z7649 u98 98),Z1044⟩,⟨(R Z1948 u40 40),(R (R Z5253 u20 20) u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2837 127),Z6052,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,(R Z6995 u98 98),(R u15 Z308 15)⟩,⟨Z1288,(R Z4913 u76 76),Z1288,Z1288⟩,⟨Z2230,Z5371,Z2230,Z2230⟩,⟨(R Z3012 u106 106),(R Z6182 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4050 u76 76),Z7149,(R u15 Z519 15)⟩,⟨Z1407,(R (R Z5025 u76 76) u102 102),Z1407,Z1407⟩,⟨(R (R Z2395 u102 102) u106 106),Z5578,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3195,Z6444,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z734 15),Z4290,Z7331,(R u15 Z734 15)⟩,⟨Z1619,(R Z5157 u102 102),Z1619,Z1619⟩,⟨(R u113 Z2623 113),Z5823,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3300 127),Z6615,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z6870,(R u65 Z130 65)⟩,⟨(R Z1099 u24 24),(R (R Z4768 u20 20) u84 84),(R Z7704 u94 94),(R Z1099 u24 24)⟩,⟨(R u104 Z2065 104),(R (R (R Z5281 u20 20) u84 84) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6080,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3800,(R (R Z7038 u82 82) u85 85),(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1304,Z1304⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5413,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u127 Z3057 127),(R Z6222 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4108 u76 76),(R (R (R Z7192 u82 82) u85 85) u98 98),(R u44 Z584 44)⟩,⟨Z1452,(R Z5053 u76 76),Z1452,Z1452⟩,⟨(R Z2478 u40 40),Z5661,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3225 u94 94),Z6482,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4434 u102 102),(R (R Z7412 u85 85) u94 94),(R u79 Z753 79)⟩,⟨(R u42 Z1729 42),Z5187,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u100 Z2681 100),Z5865,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3355,Z6670,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z6721 u98 98),(R u65 Z19 65)⟩,⟨Z811,Z4550,(R Z7584 u94 94),Z811⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5214 u20 20) u84 84),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2756,(R Z5991 u98 98),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R Z6921 u94 94),(R u65 Z227 65)⟩,⟨(R u88 Z1222 88),Z4820,(R Z7755 u98 98),(R u88 Z1222 88)⟩,⟨(R Z2134 u106 106),(R (R Z5310 u20 20) u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2927 49),(R Z6127 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z429,Z3868,Z7099,Z429⟩,⟨Z1351,(R Z4968 u76 76),Z1351,Z1351⟩,⟨Z2344,(R Z5523 u102 102),Z2344,Z2344⟩,⟨(R Z3118 u108 108),Z6272,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z683,(R (R Z4192 u20 20) u84 84),(R (R Z7246 u82 82) u94 94),Z683⟩,⟨Z1507,(R Z5079 u102 102),Z1507,Z1507⟩,⟨(R u113 Z2535 113),(R Z5723 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R Z6539 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R (R Z6782 u85 85) u94 94),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z4686,Z7632,(R Z941 u20 20)⟩,⟨(R Z1922 u102 102),(R (R Z5235 u20 20) u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2801,Z6030,Z2801,Z2801⟩⟩,⟨⟨Z284,Z3686,Z6974,Z284⟩,⟨Z1259,Z4894,Z7815,Z1259⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5339,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u42 Z2971 42),Z6158,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z480,Z3986,(R Z7125 u94 94),Z480⟩,⟨Z1389,(R Z4999 u76 76),Z1389,Z1389⟩,⟨(R u42 Z2361 42),(R Z5554 u102 102),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3154 127),(R Z6336 u85 85),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z712,(R (R Z4239 u20 20) u84 84),(R Z7290 u82 82),Z712⟩,⟨Z1525,(R Z5129 u102 102),Z1525,Z1525⟩,⟨(R u113 Z2568 113),(R Z5792 u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3272 63),(R Z6568 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,(R Z6831 u94 94),(R u1 Z91 1)⟩,⟨Z1049,(R Z4737 u76 76),Z7663,Z1049⟩,⟨(R Z2002 u40 40),(R (R Z5257 u20 20) u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6060 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3760,(R Z7000 u98 98),(R u79 Z328 79)⟩,⟨Z1292,(R Z4918 u76 76),Z1292,Z1292⟩,⟨(R Z2237 u108 108),(R Z5386 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3016 u106 106),(R (R Z6190 u82 82) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4058 u76 76),Z7161,(R u79 Z556 79)⟩,⟨(R Z1418 u20 20),(R Z5032 u76 76),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5587,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3200,Z6448,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),Z4306,(R (R Z7343 u94 94) u98 98),(R u15 Z741 15)⟩,⟨(R Z1630 u24 24),(R Z5163 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z5829,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,Z6624,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3602,(R Z6891 u98 98),(R Z162 u20 20)⟩,⟨Z1129,(R (R Z4773 u20 20) u84 84),(R Z7710 u94 94),Z1129⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5288 u20 20) u84 84),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u104 Z2891 104),Z6095,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z385 88),Z3817,(R (R Z7043 u82 82) u98 98),(R u88 Z385 88)⟩,⟨Z1308,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1308,Z1308⟩,⟨Z2300,Z5419,Z2300,Z2300⟩,⟨Z3068,(R Z6230 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),(R Z4116 u76 76),(R (R Z7201 u82 82) u85 85),(R u15 Z630 15)⟩,⟨Z1464,(R (R Z5058 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u49 Z2509 49),(R Z5678 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3229 u94 94),Z6492,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),Z4462,(R (R Z7424 u85 85) u98 98),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),Z5192,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2690 100),Z5882,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3375,Z6694,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z6736,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4628,(R Z7588 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1892,(R (R Z5221 u20 20) u84 84),Z1892,Z1892⟩,⟨Z2769,Z5999,Z2769,Z2769⟩⟩,⟨⟨Z247,Z3661,Z6931,Z247⟩,⟨(R u88 (R Z1229 u84 84) 88),Z4845,(R Z7763 u98 98),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z5314,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z2935,(R Z6132 u98 98),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R Z7108 u98 98),(R u65 Z441 65)⟩,⟨Z1364,(R Z4974 u76 76),Z1364,Z1364⟩,⟨(R u42 Z2349 42),Z5529,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3122 u108 108),Z6282,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z690,(R (R Z4206 u20 20) u84 84),(R (R Z7251 u82 82) u98 98),Z690⟩,⟨Z1511,Z5102,Z1511,Z1511⟩,⟨(R u113 Z2540 113),Z5731,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3258 127),(R Z6548 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z6808 u98 98),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4700,(R Z7639 u94 94),(R Z964 u84 84)⟩,⟨Z1932,(R (R Z5243 u20 20) u84 84),Z1932,Z1932⟩,⟨(R Z2805 u102 102),(R Z6035 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3710,Z6981,(R Z295 u102 102)⟩,⟨Z1265,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1265,Z1265⟩,⟨(R u42 Z2155 42),Z5352,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z2987,Z6163,Z2987,Z2987⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4014 u102 102),(R Z7131 u98 98),(R (R Z507 u76 76) u106 106)⟩,⟨Z1394,(R Z5006 u76 76),Z1394,Z1394⟩,⟨(R u42 Z2365 42),Z5560,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3165 127),(R Z6348 u85 85),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4258,(R (R Z7297 u85 85) u98 98),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5136,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z5805 u102 102),Z2594,Z2594⟩,⟨(R u127 Z3292 127),Z6587,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3570,(R Z6838 u94 94),(R u65 Z115 65)⟩,⟨Z1083,(R Z4749 u76 76),Z7683,Z1083⟩,⟨(R u104 Z2009 104),(R (R Z5263 u20 20) u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2855,(R Z6064 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3764,Z7014,(R u79 Z341 79)⟩,⟨Z1296,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1296,Z1296⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5393,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u63 Z3025 63),(R (R Z6195 u82 82) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4078 u76 76),Z7170,(R u44 Z569 44)⟩,⟨Z1433,(R Z5044 u76 76),Z1433,Z1433⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5606,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,(R Z6455 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z745 79),Z4378,(R Z7356 u98 98),(R u79 Z745 79)⟩,⟨(R Z1655 u94 94),Z5168,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,Z5834,Z2647,Z2647⟩,⟨Z3326,Z6658,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3615,Z6900,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z4780 u20 20) u84 84),(R Z7729 u94 94),(R Z1154 u24 24)⟩,⟨(R u42 Z2084 42),(R (R Z5298 u20 20) u84 84),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u88 Z2898 88),(R Z6102 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3828,Z7059,(R u88 Z393 88)⟩,⟨Z1318,(R Z4941 u76 76),Z1318,Z1318⟩,⟨Z2321,Z5427,Z2321,Z2321⟩,⟨(R u44 Z3085 44),Z6242,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4134,(R Z7223 u82 82),(R u79 Z646 79)⟩,⟨Z1492,(R (R Z5062 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z5694,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),(R Z6500 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4478 u102 102),(R (R Z7441 u85 85) u94 94),(R u15 Z764 15)⟩,⟨(R u100 Z1796 100),(R (R Z5196 u20 20) u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),Z5956,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3393,Z6700,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3410,Z6711,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4506,(R Z7460 u85 85),(R u79 Z786 79)⟩,⟨Z1808,(R (R Z5204 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z5968,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R Z6909 u82 82),(R u1 Z200 1)⟩,⟨(R Z1181 u85 85),Z4795,(R Z7739 u98 98),(R Z1181 u85 85)⟩,⟨Z2109,(R (R Z5303 u20 20) u84 84),Z2109,Z2109⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6110 u85 85),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3837,(R (R Z7072 u85 85) u98 98),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4948 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2330,Z5510,Z2330,Z2330⟩,⟨Z3099,(R Z6255 u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),Z4158,(R Z7234 u82 82),(R u79 Z658 79)⟩,⟨(R Z1499 u85 85),(R (R Z5069 u20 20) u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2528 113),Z5703,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),(R Z6527 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z6747,(R u65 Z28 65)⟩,⟨(R Z887 u20 20),Z4644,(R Z7595 u98 98),(R Z887 u20 20)⟩,⟨Z1911,(R (R Z5227 u20 20) u84 84),Z1911,Z1911⟩,⟨Z2781,Z6014,Z2781,Z2781⟩⟩,⟨⟨Z263,Z3670,(R Z6942 u85 85),Z263⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z4868 u102 102),(R Z7768 u98 98),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u42 Z2144 42),Z5329,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2952 113),Z6140,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,Z7116,(R u65 Z452 65)⟩,⟨Z1375,(R Z4979 u76 76),Z1375,Z1375⟩,⟨(R u42 Z2354 42),Z5537,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3127 63),(R Z6300 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R (R (R Z4218 u20 20) u84 84) u102 102),(R Z7263 u82 82),Z696⟩,⟨Z1516,Z5109,Z1516,Z1516⟩,⟨(R u49 Z2545 49),Z5747,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3265 63),(R Z6559 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R Z6819 u98 98),(R u1 Z45 1)⟩,⟨Z1025,Z4722,(R Z7644 u98 98),Z1025⟩,⟨Z1943,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1943,Z1943⟩,⟨(R u63 Z2815 63),(R Z6043 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3732,(R Z6990 u94 94),Z300⟩,⟨Z1285,(R Z4909 u76 76),Z1285,Z1285⟩,⟨(R u44 Z2198 44),(R Z5364 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3004,(R Z6172 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z512,Z4044,Z7144,Z512⟩,⟨Z1401,(R Z5011 u76 76),Z1401,Z1401⟩,⟨Z2378,Z5572,Z2378,Z2378⟩,⟨Z3190,(R Z6411 u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z728 15),Z4270,(R Z7322 u98 98),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5144,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z5813 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3297 127),Z6607,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3585,(R Z6846 u98 98),(R u65 Z127 65)⟩,⟨Z1094,Z4764,(R (R Z7694 u94 94) u98 98),Z1094⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R (R Z5277 u20 20) u84 84) u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6072,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3793,Z7032,Z353⟩,⟨Z1301,(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),Z1301,Z1301⟩,⟨(R u44 Z2252 44),Z5409,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3050 127),(R Z6218 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z579,(R Z4100 u76 76),(R Z7186 u82 82),Z579⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5050 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5658,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3217,Z6472,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z750 79),Z4418,Z7368,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5180,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),Z5860,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3351,Z6664,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3451,(R Z6716 u85 85),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4534,Z7577,(R u79 Z793 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5208 u20 20) u84 84),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R Z2750 u85 85),(R Z5986 u94 94),(R Z2750 u85 85),(R Z2750 u85 85)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,(R Z6917 u85 85),(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),Z4815,(R Z7745 u98 98),(R u88 Z1216 88)⟩,⟨(R Z2130 u106 106),(R (R Z5307 u20 20) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),Z6123,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3861,Z7095,(R u1 Z423 1)⟩,⟨Z1344,(R Z4955 u76 76),Z1344,Z1344⟩,⟨Z2341,Z5519,Z2341,Z2341⟩,⟨Z3110,Z6263,Z3110,Z3110⟩⟩,⟨⟨Z671,Z4182,(R (R Z7240 u82 82) u94 94),Z671⟩,⟨Z1504,Z5074,Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R Z5719 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3251 127),(R Z6535 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z6754 u82 82) u98 98),(R u65 Z32 65)⟩,⟨Z934,Z4678,Z7628,Z934⟩,⟨(R Z1918 u102 102),(R (R Z5232 u20 20) u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2794,Z6026,Z2794,Z2794⟩⟩,⟨⟨Z272,Z3682,Z6970,Z272⟩,⟨Z1254,Z4879,Z7807,Z1254⟩,⟨(R u44 (R u42 Z2148 42) 44),Z5335,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u113 Z2958 113),Z6154,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u42 Z472 42),(R Z3976 u76 76),(R Z7120 u94 94),(R u42 Z472 42)⟩,⟨Z1383,(R Z4996 u76 76),Z1383,Z1383⟩,⟨Z2358,Z5541,Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R (R Z6311 u85 85) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,(R (R Z4234 u20 20) u84 84),(R Z7282 u82 82),Z706⟩,⟨Z1520,Z5115,Z1520,Z1520⟩,⟨(R u49 Z2549 49),Z5752,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),(R Z6564 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3542,Z6827,(R (R Z87 u82 82) u98 98)⟩,⟨Z1045,(R Z4733 u76 76),(R Z7650 u98 98),Z1045⟩,⟨(R Z1950 u40 40),(R (R Z5254 u20 20) u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2840 127),Z6054,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R Z6997 u98 98),(R u15 Z309 15)⟩,⟨Z1289,(R Z4915 u76 76),Z1289,Z1289⟩,⟨Z2231,Z5372,Z2231,Z2231⟩,⟨Z3013,(R Z6184 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z550 79),(R Z4052 u76 76),Z7150,(R u79 Z550 79)⟩,⟨Z1410,(R (R Z5027 u76 76) u102 102),Z1410,Z1410⟩,⟨(R (R Z2396 u102 102) u106 106),Z5581,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3197,Z6445,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),Z4294,(R Z7333 u98 98),(R u15 Z735 15)⟩,⟨(R Z1627 u24 24),(R Z5159 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),Z5824,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3316,Z6616,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z139,Z3596,(R Z6884 u82 82),Z139⟩,⟨(R Z1100 u24 24),(R (R Z4770 u20 20) u84 84),(R Z7706 u94 94),(R Z1100 u24 24)⟩,⟨(R u104 Z2066 104),(R (R (R Z5282 u20 20) u84 84) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2886,Z6086,Z2886,Z2886⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3810,(R Z7040 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1305,Z1305⟩,⟨(R u44 Z2261 44),Z5414,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3061 127),(R Z6226 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4110 u76 76),(R (R Z7198 u82 82) u85 85),(R u44 Z585 44)⟩,⟨Z1454,(R Z5054 u76 76),Z1454,Z1454⟩,⟨(R u104 Z2494 104),Z5662,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3226 u94 94),Z6487,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z754 79),Z4438,(R (R Z7413 u85 85) u98 98),(R u79 Z754 79)⟩,⟨(R Z1735 u36 36),Z5188,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2684,Z5869,Z2684,Z2684⟩,⟨Z3357,Z6671,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z6723,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4600 u102 102),(R Z7585 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R Z5218 u20 20) u84 84),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2764,(R Z5992 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R Z6922 u98 98),(R u65 Z233 65)⟩,⟨(R u88 Z1223 88),Z4821,(R Z7756 u98 98),(R u88 Z1223 88)⟩,⟨Z2135,(R (R Z5311 u20 20) u84 84),Z2135,Z2135⟩,⟨(R u49 Z2929 49),(R Z6128 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7105,(R u65 Z434 65)⟩,⟨Z1355,(R (R Z4970 u76 76) u102 102),Z1355,Z1355⟩,⟨Z2345,Z5524,Z2345,Z2345⟩,⟨Z3119,Z6278,Z3119,Z3119⟩⟩,⟨⟨Z685,(R (R Z4194 u20 20) u84 84),(R (R Z7247 u82 82) u94 94),Z685⟩,⟨Z1508,Z5084,Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R Z5724 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3255 127),(R Z6540 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R Z6789 u85 85),(R u1 Z37 1)⟩,⟨Z960,Z4688,(R (R Z7633 u94 94) u98 98),Z960⟩,⟨Z1929,(R (R Z5236 u20 20) u84 84),Z1929,Z1929⟩,⟨(R Z2802 u102 102),Z6031,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z287,Z3688,Z6978,Z287⟩,⟨Z1260,Z4897,Z7817,Z1260⟩,⟨(R u44 (R u42 Z2152 42) 44),Z5340,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u42 Z2977 42),Z6159,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z491,Z3998,(R Z7126 u94 94),Z491⟩,⟨Z1390,(R Z5001 u76 76),Z1390,Z1390⟩,⟨Z2362,(R Z5555 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3162 127),(R Z6343 u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,(R (R Z4242 u20 20) u84 84),(R Z7291 u82 82),Z715⟩,⟨Z1526,Z5132,Z1526,Z1526⟩,⟨(R u113 Z2569 113),(R Z5794 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),Z6571,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,(R Z6833 u94 94),(R u1 Z92 1)⟩,⟨Z1076,(R Z4740 u76 76),Z7665,Z1076⟩,⟨(R u104 Z2004 104),(R (R (R Z5259 u20 20) u84 84) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2849 127),(R Z6061 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3761,Z7010,(R u79 Z331 79)⟩,⟨Z1293,(R Z4919 u76 76),Z1293,Z1293⟩,⟨(R Z2238 u108 108),(R Z5388 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3017 u106 106),(R (R Z6191 u82 82) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4060 u76 76),Z7162,(R u79 Z557 79)⟩,⟨Z1421,(R Z5034 u76 76),Z1421,Z1421⟩,⟨(R (R Z2400 u102 102) u106 106),Z5596,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3201,(R Z6450 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),Z4310,(R Z7351 u94 94),(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),(R Z5164 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z5831,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3321,Z6626,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3603,Z6893,(R (R Z164 u20 20) u36 36)⟩,⟨Z1141,(R (R (R Z4775 u20 20) u84 84) u102 102),(R Z7711 u94 94),Z1141⟩,⟨(R u104 Z2076 104),(R (R Z5289 u20 20) u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u88 Z2892 88),Z6096,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3823,(R Z7047 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1311,(R Z4937 u76 76),Z1311,Z1311⟩,⟨Z2316,Z5420,Z2316,Z2316⟩,⟨Z3071,(R Z6231 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),(R Z4120 u76 76),(R Z7215 u82 82),(R u15 Z634 15)⟩,⟨Z1465,(R (R Z5059 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u49 Z2510 49),(R Z5679 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4464,(R Z7432 u85 85),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R (R Z5193 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2695 u84 84),Z5883,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3378,Z6695,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z6737 u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4630,(R Z7589 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R (R Z5222 u20 20) u84 84),Z1893,Z1893⟩,⟨Z2773,Z6000,Z2773,Z2773⟩⟩,⟨⟨Z249,Z3663,(R Z6934 u85 85),Z249⟩,⟨(R u88 (R Z1230 u84 84) 88),Z4847,(R Z7764 u98 98),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5315,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u113 Z2940 113),Z6135,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7110,(R u65 Z446 65)⟩,⟨Z1366,(R Z4975 u76 76),Z1366,Z1366⟩,⟨Z2350,Z5531,Z2350,Z2350⟩,⟨(R Z3123 u108 108),Z6286,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z691,(R (R Z4209 u20 20) u84 84),(R (R Z7253 u82 82) u98 98),Z691⟩,⟨Z1512,Z5103,Z1512,Z1512⟩,⟨Z2541,Z5739,Z2541,Z2541⟩,⟨(R u127 Z3259 127),(R Z6554 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z6814,(R u1 Z41 1)⟩,⟨(R Z965 u84 84),Z4704,(R Z7640 u94 94),(R Z965 u84 84)⟩,⟨Z1933,(R (R Z5244 u20 20) u84 84),Z1933,Z1933⟩,⟨Z2806,(R Z6036 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z296 u102 102),Z3716,(R (R Z6982 u94 94) u98 98),(R Z296 u102 102)⟩,⟨Z1267,(R Z4905 u76 76),Z1267,Z1267⟩,⟨(R u42 Z2156 42),Z5358,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2992,Z6164,Z2992,Z2992⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4018,(R Z7133 u98 98),(R (R Z508 u76 76) u106 106)⟩,⟨Z1395,(R Z5007 u76 76),Z1395,Z1395⟩,⟨(R u42 Z2366 42),Z5561,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3166 127),Z6404,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4259,(R Z7298 u85 85),(R Z721 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5137,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z5807 u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3293 127),Z6588,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z6840 u98 98),(R u65 Z116 65)⟩,⟨Z1084,(R (R Z4751 u20 20) u84 84),Z7685,Z1084⟩,⟨(R u104 Z2010 104),(R (R Z5264 u20 20) u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z6067,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3765,Z7015,(R u79 Z343 79)⟩,⟨Z1297,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1297,Z1297⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5395,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u63 Z3030 63),(R (R Z6196 u82 82) u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z573,(R (R Z4086 u76 76) u102 102),Z7171,Z573⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5045 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5621 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,(R Z6456 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z746 79),(R Z4385 u102 102),(R Z7359 u98 98),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5169,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),Z5853,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3327,Z6659,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3616,(R (R Z6902 u82 82) u85 85),(R u100 Z174 100)⟩,⟨(R u88 Z1161 88),(R (R Z4781 u20 20) u84 84),(R Z7730 u94 94),(R u88 Z1161 88)⟩,⟨(R u42 Z2089 42),(R (R Z5299 u20 20) u84 84),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u104 Z2899 104),(R Z6103 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 Z394 104),Z3829,Z7062,(R u104 Z394 104)⟩,⟨Z1324,(R (R Z4943 u76 76) u102 102),Z1324,Z1324⟩,⟨Z2326,Z5462,Z2326,Z2326⟩,⟨Z3086,Z6246,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4138,(R Z7226 u82 82),(R u79 Z647 79)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R (R Z5064 u20 20) u84 84) u102 102),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2524 49),Z5695,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),(R Z6503 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4482,(R (R Z7442 u85 85) u94 94),(R u15 Z765 15)⟩,⟨(R u100 Z1797 100),(R (R Z5197 u20 20) u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2713 49),Z5958,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3395,Z6706,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z6712,(R u1 Z6 1)⟩,⟨(R u79 Z787 79),Z4510,(R Z7484 u85 85),(R u79 Z787 79)⟩,⟨Z1809,(R (R Z5205 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u113 Z2732 113),Z5980,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R Z6913 u82 82),(R u1 Z201 1)⟩,⟨(R u88 Z1210 88),Z4797,(R Z7740 u98 98),(R u88 Z1210 88)⟩,⟨Z2121,(R (R Z5304 u20 20) u84 84),Z2121,Z2121⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6112 u85 85),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z406,Z3847,(R Z7074 u85 85),Z406⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4950 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2338,(R Z5512 u102 102),Z2338,Z2338⟩,⟨Z3101,(R Z6256 u98 98),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R Z7236 u82 82),(R u79 Z659 79)⟩,⟨Z1501,(R (R Z5070 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u113 Z2529 113),Z5704,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R Z6528 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R (R Z6749 u82 82) u85 85),(R u65 Z29 65)⟩,⟨(R Z888 u20 20),Z4646,(R Z7596 u98 98),(R Z888 u20 20)⟩,⟨Z1912,(R (R Z5229 u20 20) u84 84),Z1912,Z1912⟩,⟨Z2783,Z6015,Z2783,Z2783⟩⟩,⟨⟨Z267,Z3671,(R Z6944 u85 85),Z267⟩,⟨Z1235,(R Z4872 u102 102),Z7774,Z1235⟩,⟨(R u42 Z2145 42),(R Z5331 u102 102),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2953 113),Z6146,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z455,Z3886,Z7117,Z455⟩,⟨Z1376,(R Z4980 u76 76),Z1376,Z1376⟩,⟨(R u42 Z2355 42),Z5538,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3128 63),(R Z6302 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R (R Z4219 u20 20) u84 84) u102 102),(R Z7268 u82 82),Z697⟩,⟨Z1517,Z5111,Z1517,Z1517⟩,⟨(R u49 Z2546 49),Z5748,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),(R Z6560 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z6821,(R u65 Z62 65)⟩,⟨Z1037,Z4724,(R Z7646 u98 98),Z1037⟩,⟨Z1944,(R (R Z5250 u20 20) u84 84),Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6050,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3733,(R Z6991 u94 94),(R u15 Z302 15)⟩,⟨Z1286,(R Z4910 u76 76),Z1286,Z1286⟩,⟨Z2215,Z5368,Z2215,Z2215⟩,⟨Z3006,(R (R Z6174 u82 82) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z513 15),Z4046,Z7146,(R u15 Z513 15)⟩,⟨Z1404,(R (R Z5021 u76 76) u102 102),Z1404,Z1404⟩,⟨Z2384,Z5573,Z2384,Z2384⟩,⟨Z3192,(R Z6412 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z730 15),(R Z4278 u102 102),Z7324,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5146,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z5814 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),Z6608,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,Z6859,(R u65 Z128 65)⟩,⟨Z1095,Z4766,(R (R Z7695 u94 94) u98 98),Z1095⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R (R Z5279 u20 20) u84 84) u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6078,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z3794,Z7034,Z364⟩,⟨Z1302,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1302,Z1302⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5411,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3051 127),(R Z6219 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4104 u76 76),(R (R Z7190 u82 82) u85 85),(R u44 Z580 44)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5051 u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5659,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,Z6478,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z751 79),Z4422,Z7371,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5183,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5863,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3352,Z6667,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,Z6719,(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z4538,(R (R Z7578 u94 94) u98 98),(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5211 u20 20) u84 84),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2753,(R Z5988 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z6919,(R u65 Z221 65)⟩,⟨(R u88 Z1217 88),(R Z4817 u102 102),(R Z7746 u98 98),(R u88 Z1217 88)⟩,⟨(R Z2131 u106 106),(R (R Z5308 u20 20) u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),Z6124,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R Z7096 u94 94),(R u1 Z424 1)⟩,⟨Z1349,(R Z4966 u76 76),Z1349,Z1349⟩,⟨Z2342,Z5520,Z2342,Z2342⟩,⟨Z3112,Z6270,Z3112,Z3112⟩⟩,⟨⟨Z677,Z4184,(R (R Z7244 u82 82) u94 94),Z677⟩,⟨Z1505,Z5076,Z1505,Z1505⟩,⟨(R u113 Z2533 113),(R Z5721 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),(R Z6536 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z6762 u82 82),(R u65 Z34 65)⟩,⟨Z935,Z4680,Z7629,Z935⟩,⟨(R Z1919 u102 102),(R (R Z5233 u20 20) u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2797,Z6027,Z2797,Z2797⟩⟩,⟨⟨Z275,Z3683,(R Z6971 u94 94),Z275⟩,⟨Z1256,Z4890,Z7812,Z1256⟩,⟨(R u44 (R u42 Z2149 42) 44),Z5336,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z2961,Z6155,Z2961,Z2961⟩⟩,⟨⟨(R u42 Z475 42),Z3978,(R Z7122 u94 94),(R u42 Z475 42)⟩,⟨Z1387,(R Z4997 u76 76),Z1387,Z1387⟩,⟨(R u42 Z2359 42),(R Z5551 u102 102),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3152 127),(R (R Z6312 u85 85) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,(R (R Z4237 u20 20) u84 84),(R Z7288 u82 82),Z708⟩,⟨Z1521,Z5116,Z1521,Z1521⟩,⟨(R u49 Z2550 49),(R Z5790 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3270 63),(R Z6566 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3543,(R (R Z6829 u94 94) u98 98),Z88⟩,⟨Z1046,(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7651 u98 98),Z1046⟩,⟨Z1977,(R (R Z5255 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6058 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3758,(R Z6998 u98 98),(R u15 Z317 15)⟩,⟨Z1290,(R Z4916 u76 76),Z1290,Z1290⟩,⟨Z2235,(R Z5384 u102 102),Z2235,Z2235⟩,⟨(R Z3014 u106 106),(R Z6186 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4054 u20 20) u76 76) u84 84),Z7151,(R u79 Z551 79)⟩,⟨Z1413,(R (R Z5028 u76 76) u102 102),Z1413,Z1413⟩,⟨(R Z2397 u106 106),Z5583,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3198,Z6446,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z738 15),Z4298,Z7337,(R u15 Z738 15)⟩,⟨(R Z1628 u24 24),(R Z5160 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),Z5826,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,Z6618,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3598,Z6889,Z141⟩,⟨(R u88 Z1118 88),(R (R Z4771 u20 20) u84 84),(R Z7708 u94 94),(R u88 Z1118 88)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R (R Z5283 u20 20) u84 84) u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2888 104),Z6087,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3813,(R Z7041 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1306,Z1306⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5415,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3062 127),(R Z6227 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4112 u76 76),(R (R Z7199 u82 82) u85 85),(R u15 Z621 15)⟩,⟨Z1455,(R Z5056 u76 76),Z1455,Z1455⟩,⟨(R u104 Z2495 104),(R Z5672 u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3227 u94 94),Z6490,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z757 79),Z4454,(R Z7422 u85 85),(R u79 Z757 79)⟩,⟨Z1765,Z5189,Z1765,Z1765⟩,⟨(R u100 Z2685 100),Z5870,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3359,Z6672,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z6729,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4606 u102 102),(R Z7586 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R (R Z5219 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2767,Z5996,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3649,Z6923,(R u65 Z238 65)⟩,⟨(R u88 Z1224 88),Z4825,(R Z7757 u98 98),(R u88 Z1224 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R (R Z5312 u20 20) u84 84),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u49 Z2930 49),(R Z6130 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,Z7106,(R u65 Z437 65)⟩,⟨Z1356,(R Z4971 u76 76),Z1356,Z1356⟩,⟨Z2347,Z5526,Z2347,Z2347⟩,⟨(R Z3120 u108 108),Z6279,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z688,(R (R Z4198 u20 20) u84 84),(R (R Z7248 u82 82) u98 98),Z688⟩,⟨Z1509,Z5086,Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z5728,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R Z6546 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z6791 u85 85),(R u1 Z38 1)⟩,⟨Z961,Z4692,(R Z7635 u94 94),Z961⟩,⟨Z1930,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1930,Z1930⟩,⟨(R Z2803 u102 102),Z6032,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z290,Z3699,Z6979,Z290⟩,⟨Z1262,Z4899,Z7839,Z1262⟩,⟨(R u42 Z2153 42),Z5341,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u42 Z2981 42),Z6160,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨Z502,Z4002,(R Z7127 u94 94),Z502⟩,⟨Z1392,(R (R Z5003 u76 76) u102 102),Z1392,Z1392⟩,⟨Z2363,(R Z5556 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3163 127),(R Z6344 u85 85),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4246 u20 20) u84 84),(R Z7292 u82 82),(R Z718 u94 94)⟩,⟨Z1553,Z5133,Z1553,Z1553⟩,⟨(R u113 Z2572 113),(R Z5795 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3274 63),Z6579,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3561,(R Z6835 u94 94),(R u1 Z101 1)⟩,⟨Z1081,(R Z4745 u76 76),Z7674,Z1081⟩,⟨(R u104 Z2006 104),(R (R Z5260 u20 20) u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2850 127),(R Z6062 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3762,Z7012,(R u79 Z334 79)⟩,⟨Z1294,(R Z4920 u76 76),Z1294,Z1294⟩,⟨(R Z2240 u108 108),Z5391,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R (R Z6192 u82 82) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R Z4070 u76 76),Z7168,(R Z562 u76 76)⟩,⟨Z1424,(R Z5035 u76 76),Z1424,Z1424⟩,⟨Z2401,Z5597,Z2401,Z2401⟩,⟨Z3202,(R Z6452 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z743 79),Z4370,(R Z7352 u94 94),(R u79 Z743 79)⟩,⟨(R u88 Z1649 88),Z5166,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2636 113),Z5832,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,Z6627,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3613,Z6897,(R (R Z165 u20 20) u36 36)⟩,⟨Z1142,(R (R Z4778 u20 20) u84 84),(R Z7720 u94 94),Z1142⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5290 u20 20) u84 84),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6098,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3826,(R Z7051 u82 82),(R u88 Z391 88)⟩,⟨Z1314,(R Z4938 u76 76),Z1314,Z1314⟩,⟨Z2318,(R Z5422 u102 102),Z2318,Z2318⟩,⟨Z3073,(R Z6232 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z643,(R (R Z4122 u20 20) u84 84),(R (R Z7216 u82 82) u94 94),Z643⟩,⟨Z1470,(R (R Z5060 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z5683,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4466,(R (R (R Z7434 u85 85) u94 94) u98 98),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R (R Z5194 u20 20) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R Z5915 u98 98),Z2700,Z2700⟩,⟨Z3380,Z6698,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z6738 u98 98),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4638,(R Z7591 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,(R (R Z5223 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2775,Z6006,Z2775,Z2775⟩⟩,⟨⟨Z258,Z3665,(R (R Z6935 u85 85) u94 94),Z258⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4855,(R Z7765 u98 98),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u42 Z2141 42),Z5316,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2943 113),Z6136,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7112,(R u65 Z447 65)⟩,⟨Z1369,(R Z4976 u76 76),Z1369,Z1369⟩,⟨Z2351,(R Z5533 u102 102),Z2351,Z2351⟩,⟨Z3124,Z6288,Z3124,Z3124⟩⟩,⟨⟨Z693,(R (R Z4210 u20 20) u84 84),(R (R Z7254 u82 82) u98 98),Z693⟩,⟨Z1513,Z5104,Z1513,Z1513⟩,⟨(R u49 Z2542 49),Z5741,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),(R Z6555 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z6816,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4708,(R Z7641 u94 94),(R Z966 u84 84)⟩,⟨Z1934,(R (R Z5245 u20 20) u84 84),Z1934,Z1934⟩,⟨(R u63 Z2808 63),Z6039,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z297 u102 102),Z3719,(R Z6984 u94 94),(R Z297 u102 102)⟩,⟨Z1268,(R Z4906 u76 76),Z1268,Z1268⟩,⟨(R u42 Z2161 42),Z5359,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2995,Z6166,Z2995,Z2995⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4028,(R Z7134 u98 98),(R (R Z509 u76 76) u106 106)⟩,⟨Z1397,(R Z5008 u76 76),Z1397,Z1397⟩,⟨(R u42 Z2367 42),Z5562,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3175,(R Z6408 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z722 u94 94),Z4262,(R Z7299 u85 85),(R Z722 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5139 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z5810 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3294 127),Z6596,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R Z6842 u98 98),(R u65 Z117 65)⟩,⟨Z1085,Z4754,(R (R Z7689 u94 94) u98 98),Z1085⟩,⟨(R u104 Z2013 104),(R (R Z5265 u20 20) u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2860,Z6068,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3767,Z7025,(R u79 Z344 79)⟩,⟨Z1298,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1298,Z1298⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5404,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u63 Z3036 63),(R Z6200 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4088 u76 76) u102 102),Z7172,(R u44 Z574 44)⟩,⟨(R Z1442 u84 84),(R Z5046 u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3211,Z6463,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),(R Z4387 u102 102),(R Z7360 u98 98),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5170,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u20 20),Z5857,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3328,Z6660,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3617,(R Z6905 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z4782 u20 20) u84 84),(R Z7731 u94 94),(R u88 Z1162 88)⟩,⟨(R u42 Z2090 42),(R (R Z5300 u20 20) u84 84),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u88 Z2900 88),(R Z6104 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3830,Z7067,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1330,(R Z4944 u76 76),Z1330,Z1330⟩,⟨Z2327,(R Z5477 u102 102),Z2327,Z2327⟩,⟨(R u44 Z3087 44),(R Z6250 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R (R Z7227 u82 82) u94 94),(R u79 Z648 79)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5065 u20 20) u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2525 113),Z5698,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3239 63),(R Z6512 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4494,(R (R Z7450 u85 85) u98 98),(R u15 Z766 15)⟩,⟨(R u100 Z1798 100),(R (R (R Z5199 u20 20) u84 84) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2718 49),Z5959,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3397,Z6707,Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35225 ok35225)
