import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 1062964968028782628) (lf 57349)) (node (lf 3154436103) (lf 102265050841116) (lf 3154436103) (lf 3154436103)) (node (lf 120410416439435) (lf 1135017065582264392) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 7453115184498247565320) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885804043) (lf 3342701) (lf 8117513246216660074546) (lf 2885804043)) (node (lf 131954281660560) (lf 131954818023496) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038939215151126) (lf 909801897895477256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 828737104132898824) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10403094675) (lf 622659) (lf 990900776652734534) (lf 10403094675)) (node (lf 101717107859607) (lf 900805692481929244) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 122606686879780) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 8117396131735627300876) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 1080987066810892384) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 900818886621462580) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 101162049855544) (lf 7181262891) (lf 7181262891)) (node (lf 3408145) (lf 945837292588253204) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3408207) (lf 828753594928267302) (lf 1204363)) (node (lf 7046897703) (lf 11677564974) (lf 7046897703) (lf 7046897703)) (node (lf 13893198023) (lf 1135020364117164108) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867123) (lf 666607517547266056) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 42333143965709) (lf 3375481) (lf 1062950674377441336) (lf 42333143965709)) (node (lf 133603213598867) (lf 119861129461846) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297288) (lf 76972189581324) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 140754200477880) (lf 8707754990291166740488) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537312403) (lf 1008892084880957468) (lf 134148204068952) (lf 10537312403)) (node (lf 4362543157) (lf 8265105201110486532124) (lf 4362543157) (lf 4362543157)) (node (lf 942183) (lf 120952655151140) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 76972793987084) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 123154966773776) (lf 778273) (lf 778273)) (node (lf 1876169) (lf 9298239976024551850036) (lf 1876169) (lf 1876169)) (node (lf 62129722662989) (lf 1004423676470984774) (lf 62129722662989) (lf 62129722662989)) (node (lf 3473695) (lf 990883183660941348) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1220741) (lf 3342681) (lf 7453313361573549899818) (lf 1220741)) (node (lf 12550791339) (lf 123157382692916) (lf 12550791339) (lf 12550791339)) (node (lf 131955221397648) (lf 9150548944137946316878) (lf 131955221397648) (lf 131955221397648)) (node (lf 16980582645) (lf 1062924286098178056) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301985295) (lf 3383707) (lf 1062950674377670712) (lf 5301985295)) (node (lf 64324987412501) (lf 7600842270470639566876) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 76972793782284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 990866691792273416) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232299) (lf 7600869301964008489006) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315726437) (lf 105014501015590) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 1098959680723779604) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 8043591143241168617488) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 9298167921729048674362) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 122609640079442) (lf 7584211023) (lf 7584211023)) (node (lf 3326251) (lf 990889780730806308) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3539297) (lf 909824986230259762) (lf 1122313)) (node (lf 11142328850567594852390) (lf 136351925076026) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1810643) (lf 9298276029010826690656) (lf 1810643) (lf 1810643)) (node (lf 7986667575) (lf 765686709349597192) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 1008895936393117712) (lf 120952453791804) (lf 9731956877)) (node (lf 134702322573461) (lf 7379535384781250838556) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103322218715) (lf 891794096455729172) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792886373586534460) (lf 76971719819276) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 1008911876090257472) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 7084369478396991160372) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 1004411579963850794) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 828743701202665492) (lf 3252619) (lf 3252619))) (node (node (lf 15100813457) (lf 981863889644388368) (lf 15100813457) (lf 15100813457)) (node (lf 1646791) (lf 9298086860234290741312) (lf 1646791) (lf 1646791)) (node (lf 70926084186217) (lf 122610311299164) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473719) (lf 5906071588) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 134148203937828) (lf 548869)) (node (lf 127005875364007) (lf 113260167282716) (lf 127005875364007) (lf 127005875364007)) (node (lf 128656686538890) (lf 9150548940839411433544) (lf 128656686538890) (lf 128656686538890)) (node (lf 8255332403) (lf 630578721601978376) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476770955) (lf 3441009) (lf 97863514914866) (lf 11476770955)) (node (lf 32439150206995) (lf 14362001484) (lf 32439150206995) (lf 32439150206995)) (node (lf 999917328870719638) (lf 74773166751752) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943320) (lf 9002839845076273135624) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013756563) (lf 16107044899) (lf 1098989367538155594) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8265042150715703230492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555800609) (lf 105015708942372) (lf 53332555800609) (lf 53332555800609)) (node (lf 974943) (lf 76971720015884) (lf 974943) (lf 974943))) (node (node (lf 121506840682637) (lf 1135039058432458864) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 9298059832039456702516) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 115455096930364) (lf 15906726059) (lf 15906726059)) (node (lf 3522833) (lf 1098959680724205588) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3162451) (lf 990883183661121574) (lf 1089541)) (node (lf 7046733833) (lf 123156980039726) (lf 7046733833) (lf 7046733833)) (node (lf 13893165199) (lf 1117010363385823308) (lf 13893165199) (lf 13893165199)) (node (lf 68727329300533) (lf 9002677715489687502856) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86321394720907) (lf 3473785) (lf 891813888269008952) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 138552827412566) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 828739303625916428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 8117477194329896861704) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147990677) (lf 819754099167117364) (lf 9003074078436385194076) (lf 12147990677)) (node (lf 106115288719541) (lf 8855419025868775440412) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 14966128676) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 8707854071681992327180) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 6641530507245635469328) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 864793388137316410) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590604) (lf 1062972120894373958) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195173) (lf 801734195516096548) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 909820590197129258) (lf 4765048839)) (node (lf 15772115115) (lf 105565330604086) (lf 15772115115) (lf 15772115115)) (node (lf 63228026216531) (lf 9298167932724164952142) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549861) (lf 747672308961034248) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 3539327) (lf 9003002001051137835064) (lf 11745222795)) (node (lf 31339638464533) (lf 7084360458003596869660) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555816989) (lf 1099000914021089292) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 666609713080860684) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1946378251) (lf 864793393975787578) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 8265006131814288850990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 1004418176765280294) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 765693307493105684) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 7600878292670588829712) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865450695) (lf 8855337980866691924032) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7449731119) (lf 115455701016658) (lf 7449731119) (lf 7449731119)) (node (lf 3506479) (lf 101159096746020) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1140924421) (lf 3260771) (lf 1098976173398392882) (lf 1140924421)) (node (lf 11745452175) (lf 113262583201856) (lf 11745452175) (lf 11745452175)) (node (lf 16443400341) (lf 666607515869544456) (lf 16443400341) (lf 16443400341)) (node (lf 16712130743) (lf 7305712368694143107080) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 11677319203) (lf 1062970465587003452) (lf 10805715085)) (node (lf 1098979476296319124) (lf 8855274910680699322396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766813) (lf 945837291984273428) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 1098955282677268492) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1135017068199903304) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 7379535397975390371892) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720617126) (lf 1004411580500721714) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3482023) (lf 9002839851673342902292) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 7896134284241535614992) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 129757338239080) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391803) (lf 134148203708452) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 129749620686884) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 131951865233436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688525) (lf 9298140907827865796680) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846332147) (lf 6124985639985762959368) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 3539313) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 16643981388) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348809) (lf 74773770526728) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445145505848) (lf 74772696760328) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29139004465171) (lf 16912769148) (lf 115455700959314) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 927827290380402716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 108858027065380) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 1098955282677465100) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084564) (lf 100065222246416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 1080962874132234292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 134155384815676) (lf 16846250155) (lf 16846250155)) (node (lf 3277077) (lf 1098959680724336660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 7748542329347709157414) (lf 1409392645)) (node (lf 1333122668064718856) (lf 100067638165556) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 13893181585) (lf 1117012562409111628) (lf 13893181585) (lf 13893181585)) (node (lf 13724936101522781798452) (lf 828737101985251336) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537246853) (lf 3375485) (lf 909828286778523704) (lf 10537246853)) (node (lf 31339638579237) (lf 138553095848026) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733373595) (lf 909804096918732812) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 945830694444744712) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 1008905283517022260) (lf 3691175955) (lf 3691175955)) (node (lf 105565532897460) (lf 9298167905236374257692) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925351) (lf 134155384815652) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 801722100888141844) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 8264843985735028801552) (lf 1319063) (lf 1319063)) (node (lf 56630687883271) (lf 9150449853951027707962) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104396091621) (lf 111057050468426) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326245) (lf 93464394285092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3342685) (lf 990885383489945642) (lf 11208302727)) (node (lf 1400973) (lf 123157516910646) (lf 1400973) (lf 1400973)) (node (lf 12470512451469747699730) (lf 9150593984532266614870) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513076) (lf 8117315064743311228936) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892968591) (lf 10939924496) (lf 990900775847247932) (lf 13892968591)) (node (lf 64325524299813) (lf 8043591149838238384156) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057741) (lf 747678908379611156) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366109) (lf 8707529812508821061644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644171) (lf 1080966176089964602) (lf 3959644171) (lf 3959644171)) (node (lf 138001260109979) (lf 927837185985052718) (lf 138001260109979) (lf 138001260109979)) (node (lf 2007269) (lf 105014501376038) (lf 2007269) (lf 2007269)) (node (lf 17248952545) (lf 7748434233061047418900) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830173) (lf 7600923328666862616592) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442438) (lf 1008911876090331200) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943823) (lf 120952655151192) (lf 16040943823) (lf 16040943823)) (node (lf 3277107) (lf 101160975794212) (lf 3277107) (lf 3277107)))) (node (node (node (lf 900799099506311300) (lf 3178857) (lf 891810589734125618) (lf 900799099506311300)) (node (lf 131403384971431) (lf 131954281152576) (lf 131403384971431) (lf 131403384971431)) (node (lf 2007189) (lf 860278797419986952) (lf 2007189) (lf 2007189)) (node (lf 16577781943) (lf 8117369107938839773192) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 12215148598) (lf 7748542346939895201862) (lf 1319057)) (node (lf 65424633258007) (lf 864776895462899740) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353181) (lf 990873288258060308) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975724) (lf 765688908372852748) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51131384569877) (lf 136350381572172) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584161865) (lf 101161445589048) (lf 7584161865) (lf 7584161865)) (node (lf 3211529) (lf 990873288056471572) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 8265123208911926280208) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 9298239982621621616704) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974511) (lf 1099008066416705644) (lf 1974511) (lf 1974511)) (node (lf 3277117) (lf 1098987168514752548) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 765703200144965670) (lf 1335429)) (node (lf 3825524773) (lf 100067235512366) (lf 3825524773) (lf 3825524773)) (node (lf 1695823) (lf 9298239987019668127816) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 666607515668217864) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 3277173) (lf 909828284765143096) (lf 1155085)) (node (lf 133602945179827) (lf 123159127523406) (lf 133602945179827) (lf 133602945179827)) (node (lf 12691900407449987498056) (lf 1098953083654496264) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200477940) (lf 1098953083654209544) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1243022085866012676) (lf 864780749122306076) (lf 120953259130968) (lf 1243022085866012676)) (node (lf 66524279136309) (lf 1134992876326453276) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821409) (lf 115455096930340) (lf 17248821409) (lf 17248821409)) (node (lf 2056439) (lf 909804097522712588) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 9664299024) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 8265123228703135580212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930667) (lf 1004418178912763974) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391773) (lf 828753594659684388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 990883184466690086) (lf 10000343173)) (node (lf 58827831894059) (lf 12080218164) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101141137) (lf 1135039055815114828) (lf 15101141137) (lf 15101141137)) (node (lf 16980549875) (lf 945830694041714696) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973575) (lf 3473789) (lf 945857083797553208) (lf 1140973575)) (node (lf 33538661834773) (lf 136355548954736) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 76972190007308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 990866690986934280) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261812) (lf 6715425586424339398702) (lf 136352328261812) (lf 136352328261812)) (node (lf 1925283) (lf 801731999512805414) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 909808493555646484) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 6862999522521609830416) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 9298086856935755857978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399416036) (lf 111057654505546) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162411) (lf 891810587452260388) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 828760193877082162) (lf 11208417415)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150593986731289870426) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 6567806576947399835656) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224988445433233416) (lf 837759150552727568) (lf 1098989367538040892) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 7084369465202851627036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861196) (lf 1004400583371014164) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658419804) (lf 76969840771084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 105564055633984) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078618) (lf 9298086850338686091310) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 1098969576328912934) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 8707664924895688933396) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 9150449830861283524624) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 7896134310629814681664) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040714415) (lf 129749620613208) (lf 16040714415) (lf 16040714415)) (node (lf 3424565) (lf 1098979471933243428) (lf 3424565) (lf 3424565)))) (node (node (node (lf 109960827576452) (lf 3178861) (lf 8117477217419641045042) (lf 109960827576452)) (node (lf 1974447) (lf 113263120072776) (lf 1974447) (lf 1974447)) (node (lf 65426915254355) (lf 74771019038728) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440393833) (lf 828737102253850632) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422773267) (lf 12885450816) (lf 990900775847395398) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 8265006121918684200988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 122605479460884) (lf 778327) (lf 778327)) (node (lf 1153060609204256988) (lf 7305739392490930634764) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736280076) (lf 1008923975214694486) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 8043645206227906461748) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 105015709204536) (lf 7315742795) (lf 7315742795)) (node (lf 3244301) (lf 9002902902068126203924) (lf 3244301) (lf 3244301))) (node (node (lf 6778429477) (lf 9298239956233342550032) (lf 6778429477) (lf 6778429477)) (node (lf 99740291179273090748661770) (lf 981894675969966152) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105585) (lf 6567671468958578475016) (lf 2105585) (lf 2105585)) (node (lf 3408193) (lf 1062960569982205988) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 120952453791780) (lf 90117)) (node (lf 6912598055) (lf 105563585773596) (lf 6912598055) (lf 6912598055)) (node (lf 129207314768011) (lf 8855365006862502707272) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 7748263089678137262088) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 3285391) (lf 945853785262669874) (lf 5033517067)) (node (lf 1466419) (lf 136352864600136) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1004413776705437704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528306077753) (lf 8117396129536604045320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 14362632278) (lf 1098987168515031110) (lf 12013707411)) (node (lf 135802102669479) (lf 7600959364060951412764) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 93464864047140) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 828739304229896204) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 1117015863829921888) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 8043681235024925491252) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 1098983324787834936) (lf 16040960235) (lf 16040960235)) (node (lf 3440913) (lf 8707809040083765051412) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3457359) (lf 828753596807315494) (lf 1335435)) (node (lf 7046750217) (lf 113261375242286) (lf 7046750217) (lf 7046750217)) (node (lf 16040714443) (lf 981902372551442508) (lf 16040714443) (lf 16040714443)) (node (lf 68727329415221) (lf 8117233999950018412552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 1098979471933276216) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 123159664394326) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 860278797688422412) (lf 1794139) (lf 1794139)) (node (lf 140754200461496) (lf 9002902895471056437256) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12147925139) (lf 1080953531236483100) (lf 1099008059235991640) (lf 12147925139)) (node (lf 66524816023605) (lf 8855401011470265925660) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 122610311200804) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 1062926485121859596) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 131951059927056) (lf 221207) (lf 221207)) (node (lf 1646725) (lf 8855274924974350483510) (lf 1646725) (lf 1646725)) (node (lf 68727060930637) (lf 108858631045183) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490079) (lf 91266444738596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3359067) (lf 828755795830571050) (lf 1105927)) (node (lf 11745452171) (lf 131953475846196) (lf 11745452171) (lf 11745452171)) (node (lf 131956429406352) (lf 8265123242996786741326) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104933028021) (lf 1098953083654012936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956875) (lf 3408255) (lf 1098979471933505592) (lf 9731956875)) (node (lf 33538930286629) (lf 8264925057125391384604) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 76972794044428) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 8707854069482969071624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870385950048390) (lf 1080963977066709046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 32439015923739) (lf 8264952088618760306734) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 7453232284685629177876) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 8264952072126085890064) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 9298239979323086733370) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 990907373118521426) (lf 7584210991) (lf 7584210991)) (node (lf 3359023) (lf 97863514603556) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1140924423) (lf 3162467) (lf 97862440943666) (lf 1140924423)) (node (lf 11142328850567594852366) (lf 138550948364346) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832787605) (lf 9298276037806919712880) (lf 14832787605) (lf 14832787605)) (node (lf 16712130803) (lf 765686710423339016) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187983) (lf 1080953530431176720) (lf 6980042812) (lf 1187983)) (node (lf 134702591025301) (lf 837755297698627612) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890977949) (lf 1004411578487455764) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245805) (lf 990868890009763852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 1080969474624847936) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 819754093328646196) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 122606955724842) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 8117396136133673811988) (lf 3285391) (lf 3285391))) (node (node (lf 15101075617) (lf 1008885487811264528) (lf 15101075617) (lf 15101075617)) (node (lf 13490512009) (lf 8265123235300205346880) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242088) (lf 1062970465587003455) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506487) (lf 120952453562404) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 120953259130916) (lf 155655)) (node (lf 127005338427527) (lf 117658213859356) (lf 127005338427527) (lf 127005338427527)) (node (lf 128657491845258) (lf 9298122893429356281928) (lf 128657491845258) (lf 128657491845258)) (node (lf 7718199347) (lf 8707493781512778776584) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 3457393) (lf 1098976173398622258) (lf 13624254603)) (node (lf 63225878454323) (lf 14630469708) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553951382) (lf 122604674023432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 891787497708158984) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161436819) (lf 16107462768) (lf 990902975675990090) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 8855337961075482624028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695256) (lf 101161445556260) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 909407) (lf 990868890009960460) (lf 909407) (lf 909407))) (node (node (lf 121506572181645) (lf 85771570872336) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 927840484519936052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 120952655151164) (lf 16040943819) (lf 16040943819)) (node (lf 3178773) (lf 990873288862040084) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3195219) (lf 91266444918822) (lf 872488965)) (node (lf 7046897673) (lf 131953073193006) (lf 7046897673) (lf 7046897673)) (node (lf 8781650092016033906830) (lf 1135024762163740748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 747672307484622856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246859) (lf 3539321) (lf 8707755016679445807160) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 123159932829786) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 76972189777932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 909801898499457032) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147925125) (lf 837768497676632116) (lf 1099008059235991656) (lf 12147925125)) (node (lf 136901614297269) (lf 9150566931048665137180) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 129749620613156) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 1062926485121990668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778255) (lf 6862891436130552741904) (lf 778255) (lf 778255)) (node (lf 47834058006599) (lf 7600923351756606799930) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091627) (lf 1099000917913403462) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227941) (lf 828755793682972708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79187223900077411688054791) (lf 3244381) (lf 945849387216158762) (lf 79187223900077411688054791)) (node (lf 15771984011) (lf 109963377180726) (lf 15771984011) (lf 15771984011)) (node (lf 50033618214931) (lf 8265123247394833252438) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664461493) (lf 7453232278088559411208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706443) (lf 102265520676922) (lf 1062950674377801784) (lf 13892706443)) (node (lf 64325255864357) (lf 7379508363183486566428) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605901) (lf 81370236092436) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727731888189) (lf 6789068428839538032652) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 3959660571) (lf 900822190994817082) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 900815588086579246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 105014501244966) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 801722101559345172) (lf 17249018097) (lf 17249018097))) (node (node (lf 1318945) (lf 7084387473004291375120) (lf 1318945) (lf 1318945)) (node (lf 963883583378350214) (lf 9150485886046581620800) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175194347) (lf 122609640210514) (lf 16175194347) (lf 16175194347)) (node (lf 3522863) (lf 891813885987192868) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4899086345) (lf 3309923) (lf 7748524321546269409330) (lf 4899086345)) (node (lf 11745419407) (lf 117660629778496) (lf 11745419407) (lf 11745419407)) (node (lf 2007261) (lf 666607518017028104) (lf 2007261) (lf 2007261)) (node (lf 16577880279) (lf 7453286321284087955464) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 11678277678) (lf 1098999263142838332) (lf 1187981)) (node (lf 134152566751380) (lf 9150422815860589019164) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980386013) (lf 1004418175557320724) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 747674507984289804) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537319477261) (lf 117658683621452) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977629) (lf 837768491838160948) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584161895) (lf 1004423675128807474) (lf 7584161895) (lf 7584161895)) (node (lf 3383707) (lf 891794094777925652) (lf 3383707) (lf 3383707))) (node (node (lf 319523) (lf 8265105194513416765456) (lf 319523) (lf 319523)) (node (lf 50033081294923) (lf 9150593972437638709312) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723048) (lf 134153237332072) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440955) (lf 108857557303332) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 134148204068900) (lf 1106053)) (node (lf 1035923583015338118) (lf 136349911810076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710733) (lf 8855446071655795523656) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 6272559592575707807752) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 3539315) (lf 1062947375842918450) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 16912449612) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769431) (lf 74773770788872) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 990866690986704904) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29139004465157) (lf 810737553593761820) (lf 990907373722501202) (lf 29139004465157)) (node (lf 1515577) (lf 963856087936237596) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450662432) (lf 122608834625572) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 891789697939456012) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 102264245534736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 1135006070465986612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 909835982755938374) (lf 15772246187) (lf 15772246187)) (node (lf 3293461) (lf 9003074038853966594068) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 909818391173873702) (lf 2483134469)) (node (lf 1333122668064702472) (lf 102266661453876) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 16175079631) (lf 1080987063388209228) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250566708) (lf 74770817515528) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 702640716170477700) (lf 3391869) (lf 9002920936257845018680) (lf 702640716170477700)) (node (lf 31339638579221) (lf 131956428636256) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139035) (lf 1004413776973873164) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599019) (lf 945830695518486536) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175943) (lf 1080962877555081268) (lf 3691175943) (lf 3691175943)) (node (lf 1116998273120780468) (lf 9150666010240467468316) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990887) (lf 860280998456541222) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 828743699055018004) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 8855139796094808195088) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 9298023806540972556346) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175177957) (lf 122609103208522) (lf 16175177957) (lf 16175177957)) (node (lf 3375401) (lf 93465468026916) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 1098971775352242218) (lf 13355786375)) (node (lf 1941675) (lf 131953610063926) (lf 1941675) (lf 1941675)) (node (lf 12470512453668770955282) (lf 9298167937122211463254) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 747672311913824264) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 108858631045180) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 8264952078723155656732) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555702301) (lf 1004393986301149204) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329366077) (lf 747674506507878412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 1116994973108994106) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 1116988373153185838) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 1062954526560845862) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 801722103438393364) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346513) (lf 8043645186436697161744) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 1080969471202000960) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 122610311200856) (lf 16040943791) (lf 16040943791)) (node (lf 3309875) (lf 990893079265738788) (lf 3309875) (lf 3309875)))) (node (node (node (lf 900799099506311300) (lf 3211625) (lf 9002902918560800620594) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 136352327729216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184259220) (lf 1004393985495842824) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577650871) (lf 801715507442368520) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 12483584058) (lf 909835983359918150) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 7600923335263932383260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1135030266232520860) (lf 1004423673115541524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153060609606975708) (lf 801717703512834060) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569869) (lf 138549404860492) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658630518499585720348) (lf 7379562419573154644020) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8121032777) (lf 891817741928415288) (lf 8121032777) (lf 8121032777)) (node (lf 3293449) (lf 81370840268820) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 9298140877041540218896) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 9298276011418640646208) (lf 50033081278475) (lf 50033081278475)) (node (lf 17248952557) (lf 5460866824533992112136) (lf 17248952557) (lf 17248952557)) (node (lf 3309885) (lf 111056580591652) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 765703203097755686) (lf 1138823)) (node (lf 2617548809) (lf 102266258800686) (lf 2617548809) (lf 2617548809)) (node (lf 61028197556295) (lf 9298276015816687157320) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 7305577260705321746440) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 3309941) (lf 101160975827000) (lf 15944059559947)) (node (lf 102816485367955) (lf 131955220676686) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549291054346977352) (lf 1099000913752653832) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1153058410315284664) (lf 7748524298456525225992) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836931262867980292) (lf 89620667269148) (lf 1062970465587003480) (lf 10182836931262867980292)) (node (lf 4362543159) (lf 7896134290838605381660) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564941984) (lf 122609640030244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 945832893468000268) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 113259361976336) (lf 270359) (lf 270359)) (node (lf 581699) (lf 9298140896832749518900) (lf 581699) (lf 581699)) (node (lf 62129722712141) (lf 108858027212870) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473693) (lf 91263491948580) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122437) (lf 3227993) (lf 1062940778773151782) (lf 1122437)) (node (lf 10994736881380318601250) (lf 113261777895476) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16175079569) (lf 1135043453861691468) (lf 16175079569) (lf 16175079569)) (node (lf 139104664576181) (lf 74772696563720) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 3506557) (lf 8707809059874974351416) (lf 3154255887)) (node (lf 64325524299827) (lf 138554572243056) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191345281055680184474) (lf 122604942458892) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 74773770731528) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 900819991971561526) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 7084360467899201519662) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 8658034753) (lf 81369766330388) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 7084360451406527102992) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 8855401027962940342330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1062972121162809418) (lf 1957999) (lf 1957999)) (node (lf 3244331) (lf 909824986230177828) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 828760194950823986) (lf 13355901063)) (node (lf 25841409253391) (lf 12482871354) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309248211) (lf 9298276025712291807322) (lf 16309248211) (lf 16309248211)) (node (lf 7986896951) (lf 765686707470549000) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971784716) (lf 864780748316999696) (lf 115454627168316) (lf 1224996691971784716)) (node (lf 93091568025198314593222676) (lf 8855256896282189807644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12839366271999406604316) (lf 860288693830090772) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 114852675792889672658419772) (lf 891789696731217932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998013082) (lf 9298122879135705120814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 9002812830075578630164) (lf 3195139) (lf 3195139))) (node (node (lf 12953329821) (lf 9298023783451228373008) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745161) (lf 8265069192104676802624) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855513644349823500462) (lf 129757338239064) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359031) (lf 108856349261860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3244397) (lf 909824988243640370) (lf 1138699)) (node (lf 1581201) (lf 117661166649416) (lf 1581201) (lf 1581201)) (node (lf 48934106587159) (lf 74773166522376) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393785) (lf 7305739390291907379208) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570256915) (lf 13423108168) (lf 108858631192646) (lf 5570256915)) (node (lf 101717107957927) (lf 8855301932278463594524) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 1062972117538930708) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 7453313345080875483148) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663780156267462668) (lf 1008926174237950042) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 8265006135112823734324) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 122607895248952) (lf 7315742763) (lf 7315742763)) (node (lf 3293453) (lf 8117477200926966628372) (lf 3293453) (lf 3293453))) (node (node (lf 10773348927598900822020) (lf 9298275985030361579536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233316286277107722) (lf 1008916274136842312) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990771) (lf 6789032397843495747592) (lf 1990771) (lf 1990771)) (node (lf 3440961) (lf 1098989367538040868) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 6980042788) (lf 155653)) (node (lf 56628003266567) (lf 109961632350236) (lf 56628003266567) (lf 56628003266567)) (node (lf 128657491869899) (lf 8265105225299742343240) (lf 128657491869899) (lf 128657491869899)) (node (lf 7986896979) (lf 630578720528236552) (lf 7986896979) (lf 7986896979))) (node (node (lf 9597722763) (lf 3375473) (lf 9002956961756329164850) (lf 9597722763)) (node (lf 32439284441139) (lf 138551887888456) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 945830694914506760) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 828737105206640648) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161191059) (lf 14631067738) (lf 945866979402203210) (lf 14161191059)) (node (lf 100617327796375) (lf 7896107269240841109532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 122606955348004) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 8707691942095406694412) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 1135030262339436640) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 8265042163909842763828) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 122608834625596) (lf 16846266603) (lf 16846266603)) (node (lf 3457297) (lf 990873288056700948) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3490127) (lf 8117396146029278461990) (lf 1335443)) (node (lf 3825508361) (lf 117659421818926) (lf 3825508361) (lf 3825508361)) (node (lf 13893197967) (lf 1008923970718318668) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867109) (lf 666607518621007880) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887797105876965343236) (lf 3424633) (lf 891813887195267128) (lf 9887797105876965343236)) (node (lf 8929061901273753084066) (lf 131955757547606) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 1004393985764278284) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 7748542312855034740744) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626117) (lf 1116982328255512604) (lf 1062970465587101788) (lf 99516339626117)) (node (lf 8120639541) (lf 9298122869240100470812) (lf 8120639541) (lf 8120639541)) (node (lf 942115) (lf 12818645028) (lf 942115) (lf 942115)) (node (lf 2023615) (lf 1098955282677694476) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 136349106503696) (lf 221199) (lf 221199)) (node (lf 1876101) (lf 8855401025763917086774) (lf 1876101) (lf 1876101)) (node (lf 13429788193594314408036) (lf 108858631249990) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522847) (lf 1062940778772611108) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 93465468174378) (lf 2617319431)) (node (lf 15772016811) (lf 136351522422836) (lf 15772016811) (lf 15772016811)) (node (lf 131956429357200) (lf 9298140911126400680014) (lf 131956429357200) (lf 131956429357200)) (node (lf 16712114405) (lf 6272640657369000624136) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956871) (lf 3473791) (lf 990893080071340088) (lf 9731956871)) (node (lf 33538930286613) (lf 6715425576528734748700) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555817037) (lf 1062926485121916940) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072701) (lf 1062924286098735112) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1116992774085738550) (lf 1269787) (lf 1269787)) (node (lf 67623924949035) (lf 9297969756748374245422) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 1004413778718703654) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 747678908983590932) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 8855247882485865283600) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 9298276008120105762874) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960495) (lf 1004423677276291154) (lf 7449960495) (lf 7449960495)) (node (lf 3440943) (lf 1062947375842476068) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40133315338247) (lf 3195235) (lf 990889780730888242) (lf 40133315338247)) (node (lf 11142328850567594819598) (lf 109964048269376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007251) (lf 630578720997998600) (lf 2007251) (lf 2007251)) (node (lf 16712130791) (lf 8707628889501600137224) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 1134996725959720976) (lf 134148203937852) (lf 9731940489)) (node (lf 101167217918100) (lf 7600896313666168111132) (lf 101167217918100) (lf 101167217918100)) (node (lf 16980353243) (lf 909808494965243924) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 76972793561100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 1080969471201927232) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 9297978767246163886132) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781927) (lf 990885382885965866) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 828743702276407316) (lf 3293443) (lf 3293443))) (node (node (lf 1008911880453062800) (lf 1116971880478769168) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512009) (lf 9150566950839874437184) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242088) (lf 1099000919389798492) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522871) (lf 6979813412) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 1062970465587003428) (lf 155659)) (node (lf 127005875298439) (lf 119857237147676) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053962173398212746) (lf 8265123239698251857992) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 111830139851395719213236274) (lf 9002641686692668473352) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476787339) (lf 3482023) (lf 990889781536456754) (lf 11476787339)) (node (lf 32439284424723) (lf 15033172044) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553853078) (lf 990866691188293640) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950812216) (lf 909801896486076424) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 1062960569982451786) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9150485866255372320796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600517664) (lf 6375833636) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 115457138689183988937637950) (lf 76972793757708) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720662262378037388) (lf 95667175669776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601592) (lf 981883680853688372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 6980100156) (lf 16040943787) (lf 16040943787)) (node (lf 3195157) (lf 8707854076080038838292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 1062940778772791334) (lf 1409359877)) (node (lf 1333096278577676296) (lf 136351119769646) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 15101190345) (lf 1008926169741606988) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250681396) (lf 765686706262540296) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 86321394720901) (lf 3187075) (lf 909828285704781880) (lf 86321394720901)) (node (lf 1482805) (lf 131956025983066) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 891789698409218060) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 8707773004689676255240) (lf 8389615675) (lf 8389615675))) (node (node (lf 810733704834072708) (lf 98966985867316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 8855446047466539712540) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990885) (lf 129757338239012) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 1098955282677825548) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 7084252365015470014480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 8265006138411358617658) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177963) (lf 945866978798223434) (lf 16175177963) (lf 16175177963)) (node (lf 3260709) (lf 93462515236900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3277149) (lf 990885382684606506) (lf 9597689991)) (node (lf 129205167055019) (lf 12214435894) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668972421186) (lf 9150566962934502342742) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 7748380183268449107976) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222791) (lf 10939367491) (lf 1098979471933636664) (lf 11745222791)) (node (lf 64325255864341) (lf 810733699934355484) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398229021) (lf 122605478903828) (lf 51133398229021) (lf 51133398229021)) (node (lf 70926889558077) (lf 666609716570521612) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107144219) (lf 102265520750650) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 7600959373956556062766) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 122606687289382) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 7305712375291212873748) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 8264979093723850162192) (lf 2214830097) (lf 2214830097)) (node (lf 1035941177416278150) (lf 9298059838636526469184) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194343) (lf 1062972121699680338) (lf 16175194343) (lf 16175194343)) (node (lf 3162419) (lf 909828284765110308) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205138888510980100) (lf 3342691) (lf 891810588660383794) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 119859653066816) (lf 16040452263) (lf 16040452263)) (node (lf 1810581) (lf 1004384089891045384) (lf 1810581) (lf 1810581)) (node (lf 16577880247) (lf 7748434226463977652232) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715081) (lf 11677491246) (lf 129749620686908) (lf 10805715081)) (node (lf 134152768102548) (lf 9297996768450533867548) (lf 134152768102548) (lf 134152768102548)) (node (lf 15101304989) (lf 81370236518420) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527069) (lf 747674510937079820) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537050976269) (lf 123156241842252) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311925) (lf 8264979113515059462196) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642313) (lf 1062972119552196658) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457287) (lf 945837291111677972) (lf 3457287) (lf 3457287))) (node (node (lf 352291) (lf 8855401004873196158992) (lf 352291) (lf 352291)) (node (lf 58829979623499) (lf 9298167925027583557696) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200706664) (lf 134148204068959) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522875) (lf 108858631045156) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 1099008059235991588) (lf 1138821)) (node (lf 1035927981061849222) (lf 138548935098396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468941) (lf 9150593976835685220424) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880243) (lf 6567707497755597504520) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 3178869) (lf 1098976173398753330) (lf 13624500363)) (node (lf 102816619602099) (lf 117661569302606) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882121) (lf 1062924286098661384) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775554745) (lf 74773770502152) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1243008891726479364) (lf 819744752848519196) (lf 1062964968028962898) (lf 1243008891726479364)) (node (lf 35737953558581) (lf 981870486714155036) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821469) (lf 111057050353700) (lf 17248821469) (lf 17248821469)) (node (lf 2105567) (lf 891789699013197836) (lf 2105567) (lf 2105567))) (node (node (lf 990878240020267148) (lf 105562780467216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526433) (lf 8855364995867386429492) (lf 12953526433) (lf 12953526433)) (node (lf 9224444023324234301610) (lf 1004413780866187334) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326229) (lf 765703198936973348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 945847188192903206) (lf 2483200005)) (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (node (lf 15101190289) (lf 1117015860944044108) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028083) (lf 891787497707962376) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 3416479) (lf 945857082723811384) (lf 1171471)) (node (lf 64325255864371) (lf 136354475212896) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 8707809033486695284744) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659591) (lf 1135006070465912884) (lf 5838659591) (lf 5838659591)) (node (lf 136351858475188) (lf 9298239962830412316700) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892515) (lf 1004396186532397094) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 81367887282196) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 9297861653864642740240) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 9298059835337991585850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980517101) (lf 990902975072010314) (lf 16980517101) (lf 16980517101)) (node (lf 3424553) (lf 828760191729549348) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 828760191998033970) (lf 11208351879)) (node (lf 1941645) (lf 136351656640566) (lf 1941645) (lf 1941645)) (node (lf 14698602707) (lf 9298239994716249522262) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 8707610875103090622472) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 810737552788455440) (lf 111056580591676) (lf 1187857)) (node (lf 64324987297813) (lf 8855247889082935050268) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057693) (lf 1004396185324437524) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 801717702841630732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 1135009371618508858) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 8265069182209072152622) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449944167) (lf 1062972118746890278) (lf 7449944167) (lf 7449944167)) (node (lf 9482761497348356702400) (lf 8117369114535909539860) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6509830161) (lf 8265006115321614434320) (lf 6509830161) (lf 6509830161)) (node (lf 57730333745223) (lf 1116998268757835840) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 6980100184) (lf 16040911055) (lf 16040911055)) (node (lf 3326259) (lf 101162049536036) (lf 3326259) (lf 3326259)))) (node (node (node (lf 109960357789828) (lf 3309929) (lf 7748542335944778924082) (lf 109960357789828)) (node (lf 1581231) (lf 138551351017536) (lf 1581231) (lf 1581231)) (node (lf 1761367) (lf 1004396184519131144) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 8707664918298619166728) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 12885426211) (lf 945864779305205830) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 7896071240443822080028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 105013293416468) (lf 794719) (lf 794719)) (node (lf 1153060609606910172) (lf 801717705391882252) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127537679366701088780) (lf 1135020366734786638) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11658900736126696767540) (lf 864790089602433076) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 108807751488355205487820872) (lf 1004411580903374904) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326217) (lf 1062930883168141332) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 9150593946049359642640) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 927851479636213832) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17248952557) (lf 630578717038575624) (lf 17248952557) (lf 17248952557)) (node (lf 3350935) (lf 990902974870536228) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 801731997163995174) (lf 1204359)) (node (lf 7046750245) (lf 105564793733166) (lf 7046750245) (lf 7046750245)) (node (lf 12322920488879339945998) (lf 981897974504865868) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 7453151213295266594824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143932939) (lf 3342709) (lf 990893079265771576) (lf 42333143932939)) (node (lf 133603213615283) (lf 136353267253326) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549304248956297302) (lf 666609717040283660) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315284664) (lf 8117459179931387346952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1243022086335799300) (lf 927831143905607708) (lf 1098999263142838360) (lf 1243022086335799300)) (node (lf 66524816023607) (lf 9298086840443081441308) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 6376063012) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 945832894541742092) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 117657408552976) (lf 270351) (lf 270351)) (node (lf 614467) (lf 8855446060660679245876) (lf 614467) (lf 614467)) (node (lf 68726792478797) (lf 122608834773062) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490077) (lf 909818389160312868) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 1098969576328986662) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 117659824472116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131956429406408) (lf 8043744299713359953998) (lf 131956429406408) (lf 131956429406408)) (node (lf 16443662517) (lf 990866690986508296) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 3539325) (lf 990893079266000952) (lf 5301739535)) (node (lf 29140480991253) (lf 138555109113976) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 990868890211549196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1062924286098604040) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 100066497495094) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 7379508373079091216430) (lf 33539064487979) (lf 33539064487979)) (node (lf 1089999768121016482) (lf 860288695038050342) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 8657969249) (lf 81370840072212) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 810727102864588816) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211051) (lf 1099000918181838922) (lf 7584211051) (lf 7584211051)) (node (lf 3260715) (lf 945853783786012708) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 8707691962986127622194) (lf 13356032135)) (node (lf 61026049810471) (lf 117660227125306) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698569875) (lf 9150666047623862812768) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7305676339897124077576) (lf 7986798679) (lf 7986798679))) (node (node (lf 1224996691971784712) (lf 89619861962768) (lf 990907372917112892) (lf 1224996691971784712)) (node (lf 101716973740181) (lf 9150404801462079504412) (lf 101716973740181) (lf 101716973740181)) (node (lf 12839492374438441861148) (lf 828743701672427540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792889672658288700) (lf 909804095509135372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9298276001523035996206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118569510) (lf 860288695306485802) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3219847) (lf 828743699323617300) (lf 3219847) (lf 3219847))) (node (node (lf 15100813469) (lf 927820693310636048) (lf 15100813469) (lf 15100813469)) (node (lf 1477237857281687560) (lf 8855365002464456196160) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1974385) (lf 134155384815704) (lf 1974385) (lf 1974385)) (node (lf 3408183) (lf 111055640952868) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2885787659) (lf 3260781) (lf 9002920932959310135346) (lf 2885787659)) (node (lf 1974465) (lf 119860189937736) (lf 1974465) (lf 1974465)) (node (lf 65426915254343) (lf 891787499385962504) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926621122649) (lf 7453313342881852227592) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5570453523) (lf 622627) (lf 1062958370959065158) (lf 5570453523)) (node (lf 101717107957911) (lf 9150449837458353291292) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 1099000914557960212) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 7748461250260765179916) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 1080983768276009050) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 8855301945472603127860) (lf 516151) (lf 516151)) (node (lf 7449960523) (lf 990893079467360312) (lf 7449960523) (lf 7449960523)) (node (lf 3326221) (lf 909808495569223700) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 95667980976156) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1080973869248512072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986913395) (lf 630578718649188360) (lf 7986913395) (lf 7986913395)) (node (lf 3473729) (lf 115454627168292) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 129749620555812) (lf 286725)) (node (lf 100617059360903) (lf 10469605404) (lf 100617059360903) (lf 100617059360903)) (node (lf 119860593516682) (lf 8855401035659521736776) (lf 119860593516682) (lf 119860593516682)) (node (lf 7986896947) (lf 8117197971152999383048) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403029131) (lf 3408241) (lf 990889780731117618) (lf 10403029131)) (node (lf 30240126951443) (lf 13825065036) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553951430) (lf 1004418174752014344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66527500640313) (lf 8707691939896383438856) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 15033720928) (lf 111057654448202) (lf 12013723795)) (node (lf 135801968418983) (lf 8043681221830785957916) (lf 135801968418983) (lf 135801968418983)) (node (lf 70925010313305) (lf 122607492284452) (lf 70925010313305) (lf 70925010313305)) (node (lf 974959) (lf 9002839847275296391180) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 1117024659922944112) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 8855337974269622157364) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 111057050353724) (lf 15906726091) (lf 15906726091)) (node (lf 3490065) (lf 81370840498196) (lf 3490065) (lf 3490065)))) (node (node (node (lf 729663413244969092) (lf 3539279) (lf 828753597881057318) (lf 729663413244969092)) (node (lf 7046897701) (lf 119858445107246) (lf 7046897701) (lf 7046897701)) (node (lf 16040714439) (lf 1080981565829988428) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867061) (lf 8707529810309797806088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797112474035109892) (lf 3449251) (lf 8117459206319666413624) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 136353804124246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033349713947) (lf 765688908842614796) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 909801897425715208) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 1098999263142936668) (lf 10537312389)) (node (lf 8120705081) (lf 8265123215508996046876) (lf 8120705081) (lf 8120705081)) (node (lf 106994141370981130044981282) (lf 6980100132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 990868890815528972) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 138548129792016) (lf 778267) (lf 778267)) (node (lf 15302459524) (lf 7379562422871689527354) (lf 15302459524) (lf 15302459524)) (node (lf 13429734148749317144652) (lf 1062958370959122502) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178789) (lf 1098969576328445988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 891806191687614506) (lf 4764803079)) (node (lf 12550758539) (lf 138550545711156) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 8855446074954330406990) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 6789149491433807593480) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892722831) (lf 3506559) (lf 8707854095871248138296) (lf 13892722831)) (node (lf 64325524332597) (lf 6862999529118679597084) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057755) (lf 1062972117002059788) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 1098953083654569992) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378259) (lf 1135007172595253302) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 9150404811357684154414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 945860936248999974) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 9002758786880050085908) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564815) (lf 9297969740255699828752) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 900825483691229248) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 115461539561554) (lf 7449927727) (lf 7449927727)) (node (lf 3457327) (lf 1098976173398310948) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4899020807) (lf 3228003) (lf 97863514685490) (lf 4899020807)) (node (lf 11745452199) (lf 12885524544) (lf 11745452199) (lf 11745452199)) (node (lf 1728661) (lf 1004379691844468744) (lf 1728661) (lf 1728661)) (node (lf 16712130775) (lf 801715504489578504) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 10940022812) (lf 120953259130940) (lf 9731940489)) (node (lf 134152768102578) (lf 8264979100320919928860) (lf 134152768102578) (lf 134152768102578)) (node (lf 14832853149) (lf 1004413777510744084) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180253) (lf 1062926485121433612) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 1135012670153392192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503777959) (lf 860288695843356722) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 8707691946493453205524) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 1134986279256686608) (lf 1335331) (lf 1335331)) (node (lf 1646729) (lf 9298140903429819285568) (lf 1646729) (lf 1646729)) (node (lf 1657386792662171752) (lf 129749620686943) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359035) (lf 129749620326436) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3424585) (lf 1098999263142838308) (lf 286739)) (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625469003) (lf 8855419050058031251528) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577896691) (lf 666607514057605128) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 3506545) (lf 8707854092572713254962) (lf 13624270987)) (node (lf 63225878470707) (lf 16107044940) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 1004423672310235144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 945830694041911304) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1220629) (lf 16644333688) (lf 1098989367538286666) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9298059818845317169180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 14965768228) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 1062926485121630220) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 98965710602256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 1008905279020564532) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 14966128700) (lf 16846250187) (lf 16846250187)) (node (lf 3227925) (lf 1062930883168501780) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 1098969576328626214) (lf 2483101701)) (node (lf 1333122668064718884) (lf 138550143057966) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 16174932169) (lf 1080983764853276748) (lf 16174932169) (lf 16174932169)) (node (lf 13724918087124272316468) (lf 801715503818375176) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537279629) (lf 3219847) (lf 8117477220718175928376) (lf 10537279629)) (node (lf 33538930286643) (lf 136354072559706) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139083) (lf 1004411577950584844) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 9002920909869565952008) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 981883685752750132) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 9150593952646429409308) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876131) (lf 134148203995172) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 747678904554389524) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 702640711807500304) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 8855301948771138011194) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 1004418179181199434) (lf 16980484331) (lf 16980484331)) (node (lf 3309861) (lf 909820588183601188) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3293533) (lf 93465468403754) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 113261912113206) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470404365078690807826) (lf 8855446079352376918102) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443547829) (lf 747672310840082440) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892706439) (lf 123156241842243) (lf 9003074058645175894072) (lf 13892706439)) (node (lf 33538661720085) (lf 7600869292068403839004) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 860278798225293332) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889361469) (lf 666609717644263436) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 8855337970971087274030) (lf 138001260109995) (lf 138001260109995)) (node (lf 1941733) (lf 1004423674323501094) (lf 1941733) (lf 1941733)) (node (lf 17249018049) (lf 7453286327881157722132) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 9297996761853464100880) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575462789254) (lf 981890277923455040) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175194319) (lf 1099000918718709842) (lf 16175194319) (lf 16175194319)) (node (lf 3227955) (lf 945857082320945188) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79174032212100) (lf 3539303) (lf 8117459203021131530290) (lf 79174032212100)) (node (lf 96218744414351) (lf 123158187999296) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482261) (lf 122604673597448) (lf 16443482261) (lf 16443482261)) (node (lf 16577781975) (lf 801715506368626696) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 12080930868) (lf 134148204068924) (lf 1187977)) (node (lf 1499191) (lf 7379562406379015110684) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 122605479329812) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 765688906493804556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 131952334995532) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 8855274923874838855732) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121098345) (lf 105015708975160) (lf 8121098345) (lf 8121098345)) (node (lf 3178761) (lf 81369766526996) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 9298122862643030704144) (lf 417827) (lf 417827)) (node (lf 50032947060747) (lf 9150666030031676768320) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194349) (lf 134155384815720) (lf 16175194349) (lf 16175194349)) (node (lf 3178813) (lf 1062958370958917668) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 6567806593440074252326) (lf 1204357)) (node (lf 8486322024707295297670) (lf 98967723868206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254456089550860) (lf 9298167929425630068808) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 16846315731) (lf 6789068426640514777096) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 3228021) (lf 9003074055346641010738) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 119860592590926) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769417) (lf 1062972116733624328) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283577) (lf 1062924286098374664) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1243022086335799314) (lf 837759151358033948) (lf 1098993765584797778) (lf 1243022086335799314)) (node (lf 3825655861) (lf 1116978477548535836) (lf 3825655861) (lf 3825655861)) (node (lf 15101304993) (lf 122609103093796) (lf 15101304993) (lf 15101304993)) (node (lf 2105535) (lf 909804096448970764) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489035404) (lf 109960827043856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17248559289) (lf 9298086853637220974644) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 945864779774967878) (lf 1941613) (lf 1941613)) (node (lf 3375389) (lf 801731996492808228) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 91266445148198) (lf 9463472261)) (node (lf 32438747488267) (lf 109963242962996) (lf 32438747488267) (lf 32438747488267)) (node (lf 16175079625) (lf 1117024657037197388) (lf 16175079625) (lf 16175079625)) (node (lf 16712114419) (lf 909801896485879816) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973579) (lf 3441021) (lf 8117513249515194957880) (lf 1140973579)) (node (lf 33538661834789) (lf 138553498501216) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003407790235) (lf 1004418175020449804) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 9002956938666584981512) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 9298275991627431346204) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990891) (lf 860285396503117862) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 891794094777729044) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 6641611572038928285712) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 1135009369000869946) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484325) (lf 1004423676739420234) (lf 16980484325) (lf 16980484325)) (node (lf 3457321) (lf 97860561813540) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 7453313365971596410930) (lf 13355835527)) (node (lf 15839084684) (lf 138550679928886) (lf 15839084684) (lf 15839084684)) (node (lf 16309215443) (lf 8855446081551400173658) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 9002758780282980319240) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 819744752043212816) (lf 111057654333500) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 9297969746852769595420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718491165) (lf 801722103908155412) (lf 68725718491165) (lf 68725718491165)) (node (lf 68726792364093) (lf 828739301008506892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 900825483422752832) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078634) (lf 9150512897748741242926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 1098983323579875366) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 801722104512135188) (lf 3162371) (lf 3162371))) (node (node (lf 6510092321) (lf 8855301925681393827856) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964745) (lf 1135012667535753280) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 129749620555839) (lf 16040911023) (lf 16040911023)) (node (lf 3375413) (lf 1062950674377408548) (lf 3375413) (lf 3375413)))) (node (node (node (lf 109960827576454) (lf 3342697) (lf 909824987169898546) (lf 109960827576454)) (node (lf 1433745) (lf 13422395464) (lf 1433745) (lf 1433745)) (node (lf 48934106587207) (lf 860288693024784392) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 9002812823478508863496) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 12886237248) (lf 8707809067571555745862) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 8043645193033766928412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 81370840555540) (lf 778331) (lf 778331)) (node (lf 1139548161054703836) (lf 828739301277106188) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663781805736280084) (lf 981902377450422358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11658900736126696718364) (lf 7600923348458071916596) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925227) (lf 945860937456959544) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 1098959680723976212) (lf 3178765) (lf 3178765))) (node (node (lf 3557072901) (lf 9298167898639304491024) (lf 3557072901) (lf 3557072901)) (node (lf 99739700883462732043010058) (lf 963880277192048712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974509) (lf 6124949611188743929864) (lf 1974509) (lf 1974509)) (node (lf 3375425) (lf 111057654333476) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 7453286337776762372134) (lf 1335431)) (node (lf 3825524745) (lf 109962840309806) (lf 3825524745) (lf 3825524745)) (node (lf 12322920488879339913230) (lf 1008919572671742028) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 7748299118475156291592) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559941) (lf 3252619) (lf 101162049568824) (lf 15944059559941)) (node (lf 102816619585683) (lf 138552290541646) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248486510664) (lf 1004384090159480844) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905708437688) (lf 891787499989942280) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 99516339626131) (lf 1008895937198424092) (lf 129749620686936) (lf 99516339626131)) (node (lf 8120639543) (lf 8043744272225569259548) (lf 8120639543) (lf 8120639543)) (node (lf 942181) (lf 14965997604) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 990868890010189836) (lf 2056383) (lf 2056383))) (node (node (lf 516129) (lf 119856431841296) (lf 516129) (lf 516129)) (node (lf 680003) (lf 9298167918430513791028) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 990900776048754758) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522845) (lf 91265370996772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155205) (lf 3293529) (lf 828755793951522858) (lf 1155205)) (node (lf 10994736881380117200906) (lf 119858847760436) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159128375440) (lf 8855401038958056620110) (lf 123159128375440) (lf 123159128375440)) (node (lf 139104933028069) (lf 74773770305544) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239495) (lf 3359103) (lf 101162049798200) (lf 3154239495)) (node (lf 64324987412517) (lf 6641611578635998052380) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 1004423672578670604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 1098953083654438920) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 981884785264377910) (lf 14429642887) (lf 14429642887)) (node (lf 33539064422427) (lf 810743595539005486) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876069) (lf 1004403883113906214) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 1062930883167944724) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 7600869285471334072336) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 8855446063959214129210) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211047) (lf 115455096979538) (lf 7584211047) (lf 7584211047)) (node (lf 3309867) (lf 97862440861732) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 9002839868166017318962) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 123157785346106) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113170) (lf 9298240000213807661152) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986798647) (lf 7453250292487068925960) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971768328) (lf 927831143100301328) (lf 115455700910140) (lf 1224996691971768328)) (node (lf 134702591025331) (lf 7084387479601361141788) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101305051) (lf 122605479100436) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 945832893064970252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 1008911880586788928) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 6863008549512073887796) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911047) (lf 828755796300333098) (lf 16040911047) (lf 16040911047)) (node (lf 3227907) (lf 7453313349478921994260) (lf 3227907) (lf 3227907))) (node (node (lf 12953329809) (lf 963849490866470928) (lf 12953329809) (lf 12953329809)) (node (lf 1477237858288345096) (lf 9150512907644345892928) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 62129856946281) (lf 120953259155548) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424567) (lf 115454224334884) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033271307) (lf 3309933) (lf 945853784188928050) (lf 5033271307)) (node (lf 1974417) (lf 123158724870216) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151174) (lf 1004411577682149384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926621122617) (lf 7748461248061741924360) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10134659219) (lf 1335372) (lf 1098987168514900038) (lf 10134659219)) (node (lf 135802102669491) (lf 9298023790048298139676) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 105014500835364) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 828739303156154380) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 1135026963804553306) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 9298023803242437673012) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 105015709335608) (lf 8255266891) (lf 8255266891)) (node (lf 3375377) (lf 9002920916466635718676) (lf 3375377) (lf 3375377))) (node (node (lf 3691372583) (lf 98966515908636) (lf 3691372583) (lf 3691372583)) (node (lf 129207314800843) (lf 1117002666804346952) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255348851) (lf 7305541231908302716936) (lf 8255348851) (lf 8255348851)) (node (lf 3506497) (lf 115455700910116) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p33882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485e27a87410a1e46ac1c852158b2614f21acc38306b11f063fa87c0a427295418d8a72a4230074037520f82c20d6a906c0510429482e2b285610e5548261208356852307bc14852078d6e0d628c5c74523150e663a483988ee7214c3b9516381760df42e1873d236617ac3e1d1630f85481605d826486b70e0c1ad520387061adc1ad520182b2064a8ffc72f0c4e1b728fed1f723f147ee2eb85d30a79127e23b849ea3f307b403e823ea3ef457c3bb513fa27e2914518831d146947d638c870f0d4130be6178c39098e30ca8f9c7310db947c60f68083047d47be07b803505aa460c8bcd17902311e4e42987928f2b1fd43ca51ed8a6214cc36151438ace450a8f5c3810ea6078c1cc51e98e921bd28f3c5c306fe02ec13151e5916622d444351e38e6a0e3a8f0c4f50e7a144237cc0af01561be402a8026a3bf151c01791a08eb3151c3ac51dd8a9215ec0f6807d234e08f48edd15f0f4d4766281850107a1475e041823c8f9b22b43e651d58216117a17bc37d05ed468e1bc91a2a3a7015c06883d0a3a30bec8a151cf8116101a8e6c15b02ae101a8d4c3790e7a46a48d991cb8fee472646087c282eb13d42888175238f215c8e2c8b50f31466e32c919aa387458c40f51c18d661ac429e421383e2084a8dfc08b0811450e0f89142a37b0e041cc51bb834a036a8dcc6b509d21bd28dbc14d095546d62e185eaa367170c0ff8264a363022c20551af8d72116c25e51ad89ea075c8d1851123571ffc42ec85f10b946a61be831b2347075c1c9519b86fa07fc2e1826503520be28ccc6af02a60d228cbc3830d7e462e2e5872aa18313f4276851aa16b13fc1c186c10e55429602083a6a0b3190437941978c36042c1534195832a06bc0cb47638a4e1d8c2d450438ab601241dc47718f5222bc3b840eda17e03b474082291fa11a8e35b872a8d3f1a8c388869ea04710842044f6190f61eaa417c16902591d8636884150b5103b68cb80ed1fa11d6636985a881db03b43ac83e70ec11ee6293876390f222b443147598aa203b486190ad01163bfc019821d20461d8c3dc87590f4e462a3b1c0ed215a0254821857b03d201ec00d852f0a5208f412c821281db46642a890c3233614bc7e891a30076009c82c80ed1ec200d42a790c103d214fc2958529214a084c82182590af607ec3d387ad0eb21d8c3dc823d010620bc85650598c02180c85a810b20b135ee3688630905f20bc20540ed9fa2466c29785291af235ec10e9023042609ac07651a783d200cc0fd51a58af2169a8d1c52f05aa0afc7b090590072040c01351a183d2467e16881faa33b15ec2d3519b80a246668cc902290f7227c43d5199843a3f428cbc54f2181465616891938da618c2076c52f0072009c8b480ed00dd42962978529043a42928bfc8790b4d20be417889922fe18c436890bca31f1d8c44c8630a31707a429f81fb05a2426a8a9c67302820c32852d02304ce084a408c42107991d862a790c11fa201ec3b08f6110223bfc209854f218215e41ce8551218614fc2368467217a42d436884a522de454c1fd48119fa242fc8c5879184523a023b0c54f21821544861853f00f607a401a82d5214a3bfc8c187a70f561eb43ac87610ec6204443d8791231e103c85e8461216a464607b8118a31f15e41ce83f90b4e10642ee80eb088142962a790c10af201ec852518d902222b43d3518b803600548c4c0e700e1461e30c86c10551461607b811aa307152c16a81faa30319cc0a0848aa2ff128c25690b522fb0e7c30080f708a545ee08d91798f5a45de4418790a14b152401981e9073a104c8bb90c305aa07ec3d387ab0eb21d8440888630ef221ec1fc83fb014e02942d485a70832133c06a85dd217a118422083e1216a42fc85286010aae149a8bbc39d08ca11ac85a90bd094a05bc20883fb014e45d640888ad0eed45ce01f83a680f31ad425e407780f2004c03b5171a2d204b28b7c579081e16a28b6c593012a10228b5c6bf06ad45a608080ff0391459e1f08421074e14ac204512f8a06176421546f982fe061405581c901fe44ba37bc6f70e1e1be2897c1f10166009c0bf8185225d44f60fa82e12279202e429880aa2cb1c342f588bf22c723044425161915a2042402c7591009457e45687b8a2b315ec8ac4007800e000c2bd823ca2bb1d8c417400980120004439c557076d1d763ae88728fa31d8c3e848078eba201a8adc813113e20b28acc8790b51455e017802b1dc945562d49153902222b443c51518e6217aa3e7c7cf0f77227c3dd514f81be453642d8785911a1e128a5c13b027e009a8a4c13d0272009a8a3c6b502b612f28a2c0bb01b9450e02e82148ed71f9c46088b087230de41c847698b861cf427b80bb03aa144442a885b0ed61da44218785111612ac06d84130bd1450616e8103054d44fe89f9141063229228a0ca73227f0c8c18a8a54a27b040c30982a6a27706c40dc8192a273055c0ad840aa26706cc0dd8192a26343241688fd2a0bf417c89991309e233bcc76c82bf1e2144ce8998fe9056241a289bc7170e1e091c1ad505fa0be0b1c15782c31f8d44d638b870f02b20d62899c2b505963eda898d13120bf417c15d82d11f69417e7ec82b720bd44c67e49055057e428a897c059039144b6896912f005600bc764512fa25a383c0198df2a25b00b401880351be9) (ReplayFast.packedGroup 6 0x69495152bba29a144a95cd1c90efd4ade35783eb09554ad61228594a567452418752b18182107a94bc1cf252d4abe36084c0a55b051c0bb45b38b6614f2955c455098149c62e09270a55302f420f83d90bd54a9e05d92a2a54b00f405952a3872249d406d52a18b864a7e93d929da4d217a294dc5a30e62135c0a686ab07d61b7c94084aa8f3f1e7c45e529982a61abc1a5524f82f2493c06d529789aa481294ac15309554a4e0288212a52348d428851bba37605e2947c73507214a360ad84bea517170420e528980d60372943c567079d4a160a684cf25071aac25552818fea22ea93fc54924923d842d4527d82ca1b0425f45ed8e4212322f3c5ed0dfe179a93dc1cf24f31cfc1c852778dbe1c142f452758f0e1ffa939c7410721471e8e38178a40b1d049025271817a1072937c88b0bd549b60bc91c70a2149ae35a84bea4d32004448526783c2146a932c1e1117d498e92c8512a4c3077428d525f8ae249762e085eaa4b7144492cc85d111d495e13d8076a4ab03bc03b52538b92099240fc81f083d494606e91a10bd5493e3c2879aa49b1aac25452418236003405352358dbe484e4418856a413492c8a680dca3df47bc1c75205872247be3ff885d0a21478e3e087a2a3af013402781c8a36f1d943d0514fa29e492a8d6c0db0bd246863c48890a337006c03751958d56224a8c5c0bd01b9460e44585e8a28b042c30d82a8a0b31b742a386de8df300f437c4769898a1da20bac1d102e935ee18f919a919300b408c48c78a8e35ea462c54b23291d862a3876091870de48d648c18706490245fc4fd246922d6359918a91670dfc90248af870e4822456d2292425229e1bc91e2913f07a48f748998b02475a449c4f7236d21ce1cd8872911b00d48c1485f8a964682429c6650d31211e3a1905887270de41c9426386fe098a11dc1ed047508fe0f6823e847b07b411e43fd873a0ff2401c1d32289144627a851087670e6c1d943b987360ee217cc37d05f109961bf826484bf0dfc12f43f9873a0fe217ac37d05e90bce1be82f2868f0dec1a3426186fe09820fdc1e903f50a4e0f78292871f0de41c7438d86f20e321c5c379071511461cf8450876b0e6c1da43b787360eda1ddc39b077511361cf844c889f0e7c22744ab89ee12aa20ec4fb08391d9e40187669003200c40047ed90061fb23f2c8030fc91f2e40187ca8f13200c3c441ad90be06b23cec85f0f39206e42f881a904b217c41247f590be211a3c3c85f0f0d00463fa80108f631fd43d8477d8fea1df23bac7f50ee91f563fa87d48ecb214c3b2484f90a6213a41fc853107d1dee429877a9063214c418404b911a012a445c88d1115208e44688228f8f22343e347b7911a1eda3ecc8a70fb120d64538834901f229c4074883916a22ca422c8b51089206645a88188fd322d43f448679182219a421c8c11085207e460881e8fcf23043f347db91821f6a437c88311312136441884c907b220c41e47f191061fc2425c89f1095204e44f88128ef3227c3bc4839915e20e23d2c8ad0f491d5e4568756905322b4414470d918a1c32436c8c90e1921ae461870c90d3231c3864867917e1c32306c8930c191576437855c8a4f21a4293486590ce149a431c8650a4d1e9643185268f4721b429347a190d6149a0d6c7a303591db63d081ac8ecf1e940d6404b8eda012a008c76700211d963b280108ebf1d7c008475b8eb600423abc75700211e660e884f50a22215c45a8799029605dc45986ad0dba215446087e705820d228cfc1e90a8e467a1a4c37b06910d2e1bd834a895313dc254447f89f211fa240c4f90901120e27c8482883f13ec20f43f7873a0fda1fdc39d07f50fd61ce83f488a70e7c229450f89ea143a285c4f50a15143627a850ca47b13fc91e523783ae48da917c383245d01e627f807887330e041cc520d83e2483290ac1f32429481e1c19206a3a3159c8e8524b83aa47828d1c741234547c62c091f0a3ab186c8ea52498a92469a860c1dd2181461e0fa9186a3330dec8cc50438736410a8d7c4ff235d45ae1c1916aa28f13a48a34273870e09ca215c503085512e627f84b8a28307d48a0430b870a0c2a187c385061d0c461c2831086bb0e0c1ae435787060d5a1aac38306a908560f88214842307c4108421783e2085a151c1f505450a9e0fa82a6841f07c4107448f8a02123a246c5010919122e280848a86130e14184430d870a0c32155c1f505550a960fa82a4855307d4154424f83e6093a243c501090d122628084888a3713f428d44c189fe130225ec4ff097912ee27f84ba897f13fc25f51818a0246020cbc1f5032d454e1c29152a48f00e4908812ca48b015410952438a6619423dac8a70f691f7e45387dea48309041aa523f82b206323d9d1c90f6516c63c9889a8b5716ac2d8853ca47b058c03c523b80ba159c1e8523983ea1adc35882aa819303340648026a46f13d43a0850ea46b13ac28d513782c244da919c1cf06c248c60a581768f3f200c3cf521783ae485a917c6b706ad144e27a8512a45b17342e5853ca4572164452c8a7114948a618f83271491489e0578194a44b3a54704816d1c49488e911922502e205cc6f952259c4605b470352239c3237f40b78e92a443014401c806ea43f1c4438c86eea43b055c055818ca4371d142da86f0a433140433783c10919)) (q (ReplayFast.packedGroup 6 0x21ca38fc593012a093a0dac1b50e3e0e1c1c285290421351e66d8a8899ff16041fc4cdb9522124c5464c778a62102238fc1b519fe070c1c18717070a1c941c383811a8e0e9c1e993ad091a083c1088d4b0086006c00e85310a66154c350824f055622b46ae8d671ae635fc63b8d7919b635dc6ab860b0e3d336e233846519b6360c69bc0f5058234dc9edc5b111911c7e1cd83b9101a20248ae93db19b6119c38f8d76a7b707b41c18387005a03d40088a5d046e289269bc543058234da9ecc3b90a4211429ebc4512797457440453bf955e131455a4d579ae611dc6bb4d538e8213144614d4b8e2e0e1439283811a951d6e403875a9aa3264418e89949a970cdc19886470d31351e1c283870026083a69bc603278d33fe1c28387199f159c02e82169947161c8d84c718a9207ec7b0916e836b354467f854518e21eb44378d47199e06d415684711aae352c69b93c698e333fc6388ca31a8e333c0da82ad2492354c2a790a51aa20f9c9df4c7181d6351c66784711aae34dc67f8d510a8a352c0da82ad0d0218bc44e87b100824f2c0178c7107ce04a49eac07127a7006c05953cb99fe15149e553d18f5e1dec05353cf8aae0eca9e6c0830b020fea6a3ccff006a351c0da82ad22f233fc01a81b5055a07ec2a28d50a79706d415681faa79300ec1f383a6a78f1a0431753bf845231c269bc603277e34da6a3c0f701ea351c69b8383070a4f16085861b05554f0e2c385b8a78300ec1d353bf87060e142fd86010556042c6a353bd90f616929ddcd3301494ee60018005047e1f3c149533f8f9621b25b8c36116e1350603e80a69a7b15ec8fc4d338ef21eaa563cac9158e0d8c56b4b658d0229125b0c3d90aae2d7e02383b8958b182c38fc0fd08a106d61c1838519fe06d469b82a5032e4cfc3098d47199e227c6ab42b190de1eb20daccff070a0e041588d3d1a820e141c08b6107062d7c38f8717036a06f419e836306c234cc5b28ac504a6094437a846d03194ec69d883329a7b0e141c083311a7945de08c91770f5a07ea9dbc6030c5d4ed62a58603276718bc44e93af8f6207ea69ed3af070234f418d8a34a7631c5c3928698a75f33fc9d78d37070a0e04158c2b1066234f29d7c383070a0a9499f8613199e355c16a8cfea75b0e141c38051041d4eae2e185e8a7531cfc951c1d325454b9e30c92e6a74f1ab436f53a58aa245ca9d1c6390c9247ea9d0c51b0e2212329cfc657092a1a229cec56d0bcd4bae06092eaa737457429352d190ba1fd428881990955484e26386ab0e660744968837124254e660b286c109794cee399933aa72f1d3434e539581860314013539389da4e463a69260a71f49d41c9538d82964e2e3568348a71319c418853878e66131c288538583aa4c529c1c1d50a254e06330813705f14dfe26a8178a6fb1f7c3f5537b8f621e8a9bcc85910b6229444586910e0e178a9bbc5c10bd1471e0e8814d0992471c28753758cb20be29b9d37321961a1489553738d021a1c8674aa7956a29fc24a8aa294f72a9c53d5371892e284a766c17102e63b3292ec56f24b94dbe2638a1494f729ec9b6c49315052a9e24b8491154d4dae32b868ca6d305540c653678926282a9b2c455090d4d8e9b184d109aa281a9b1ca9309a628529b0c12903194d7e39a86ab09964b0a9aec38302b207229adc15906b54cd609b9334a6b30ab499f905ea4e7075c93953038d5e4a52966c1cd0e620284988479b90ce4c0a3cbc5c301761e5c3cd91c90f0a222c96651bb839a1e1c3ce91baa6af02840e692d126ab453406d535382b24c32989c73d03aa4c4a9a8c1370cc206b43f182f68edb1db406d534f88aa122a9a2d34502be0a8a9a6c54d0ca14d160cb934505494d2e0e892d0a6931aac36f5347a68e2cbc26b8c34a68f13542688b16a68b186425e51878e32461c1865343807201c29a0c28523314cfe08182a2a67b0504246533b8a1e484e90986dca6731f9443652918e664a4299bc15903214cd633082f6a667007409647678ece209a8c1c85b0e0a460a3ccc4d50f314cc622a9180a55b1d943df411182224ab2997c71f0de94cb635f824906b54ba61c192e8a65700e4994d1d700dd4c9e2b183ce88f71fd40a686ab035a11ec2545325a3920982991c15b09c6064a990c74724c94c7e114888b0bcd4c76288914d25a54c6e4228856a6330e440bc93178f3a1ffa98ac0bd01b54c4e2e080bd23594c462d192d4a61f081c14f8026a61b090490152c782964b1a985c5c323661f0c2f4530982aa055c01352c786d24b1a983c5f921814c160ad81928edb1e143b64821908a2082981c8850bd14c063a9851aa5ff15c40359250a5fb056490152fb82aa04840c8476982a61abc3b452f98e221c6437a52f78efa220297ac24f04ad4bce3a386b70de94bc639a836325454bbe335872aa5db0fac975c5c908394ba635d835925cf185439552e58b92098a971c1db24014b863ff885d0a254b7e0298070a5bb164412752db8d7e0d6a96cc4eb0de94b5e0f188bf8e8e22fa96ac0bb0b8646b2947c36f251d4b4e05d80daa5a313543998510a59f216c445878510aa472405d85c3259b46d4965c8b30446037294bc36f252d4b2611a91e6a58f1ab41a552c58e6a4b0e1c886df2583220c3fc52bf83ae4812931d2630bd148d639e923524954a7e39f929ea57b) (ReplayFast.packedGroup 6 0x513625293f6a897184c08182e10551512627f8503239d511e402882908a2113c29083eb0765511601b944381ce01ba2d8c6010b624612a20c0eb087d50d69158690a78f1c543918699152137be02991d89bd315e420784a507e9372e28085031b9537865c78acd09922e326e5c05307c60f2a6c7c50109fe140c2038405004214dc22f440d89fe140c04a8593081934a630982a899f3363c236846b08c233e46f78dcb113e34a26c7d4351b1e13f455b8de109fe4f1c5584d8f9bc213f427f943507f606dc0df8d8f03261b5c12a8de8a87f140427f91d4a87b1324545543b8c820ce2a1ad4350e3a1c5423886f2a86b363c6f084fd036e06fc27f8cf9032205c49e8ca0f27a22832a14c64d0de54c6608c85b18b6218c2557c1b7037e13fc55784c92632284a9e8c4c5140d4f1e2628a9287f70fec9b7d36f15561354558536f8992133c55b531982520642961c1d1257b3984288528781ee18048db526f8e7e17040e98ea19c420e4a732c73d2496398692c85ea8ef302943afc7790ebd397639f838c9c4349bc3fe4e1ba5821b72709c0130a520e9a69ec051007203bc0374105820a117a634c2fb066121a613d8338906332bc91d8ca48fd313fc28187d58b0e1012370c7330dc11b363a384ef24c11a8e26b80a1039a1cc41b792bd26311956360816506b515fe1b7836914b115f639a86ab2585129e02e928687f728349b78a0e87db1d2c35041358e8a1a8a07dc0fb007601047079435026a0b4c7194135826a226c01d86011c7638fc102c543278d04d601d80411c1e00a43c983fa81f750d444f94350a96180401d8041005203eca1c865481f750d42a586010076010401480fb1c2e0b2c0fd87ad10de20c431740fb802a010401d80fb0faa50d40148017002604d4a098204826b31a4635854b03d218041cf85530fd2102c70e807f1a7a0ab40fd8e190f4e1ebc3d688290eae1e943bd886f08a611442be857f0c6218bc1f684a7026a1b3432b93d1014a21a40b580b9035934f629982a705f608161028e108fd3152c30084a308a620cc3d887e88fab010401d80f7286a1f54020803b01ee152c30080290cab07ec2a587ad10de195431748318d0a388232ac8311c4103eea1a86010076010401480fb01ee383c2a586550f5a21bc71087d50c5e20c63408e248cab152c3f44205843a389207dd43501f618041d1803b008200a400982051c1e38740f4854b00fe19543d387e983f61f561688e188cab14c42bb839f10521e943ab845108ea0ec470d4205a86a227c01d85310c0200a410288330f2a0feea148e32842f01fc20883fa840b0e8c01d801308a250ec71d40fb80760104014858701f6383c7208547282a38ca07dc2170506004c00b8029008200ec1d18d3d0b26161c2bb8601073e07a42a5820503f603dc07d87a70f5a31ac6348e271c26457c3d2886f118a47748fc86310c5e171c356872f0caa21ac32ec7e90691085e01d8041042e081407e80f71c2908162a58013002e00a4020803b074634f430085870b2607ec3d6886f0c5e18c439781e90aee0e7c3d387a5105214c4229845109ee11d435583cf0faa081472e84771cc1081632e81e900fa47743ab837f0b8e04d405f82050762012c38647d59cca3a8403e83b10ead085e00980170052010401d83a31a7a164c2c385310aee18041cf8e0f1c8238b471780f70a8e07b403e8831047a096471d943b08a220cc8ae87d50022149c148820505de085c715543b88ea11dca1d48318a6215dc1cf87bf0f7620c43b2886508a211d41d8943a9a7b34f4a1cd439057e0b0470754399c2a0b547174d3d855a164c2c385370a6218041cf82a9054e0ceca1c8e0f1c8238b407b82cd03da01f469e8e310f7e0bec41887651c561144024847528770f3c71a54398b26161c2bb81e905aa152c1658e271c26385c69e82fb0f76384443285591c4950d601d80411c52390c01494351d8d50de2918452a86b03dc2a294231d3150ce8bd9248a8634614229942f90521e2a70dc3cf1c3550b641887d2a8574f2c22653d18a960b449e881faa8530b4c0b69184a84f1ad425c54258a660852a11c2cf02da50868bd81faa83f161c204541d8c56506e2d18574a833164c205541780fe104c05243f980fe15e41fc541585a6464c0b6889b0f26461287ec3d921f9504e17d8214a8231adc378540f886a0f32a05d40b07655036439940ba796113a1fcc41307f1502617d82a6a80f20cc3ca8118a2f345e492454058e321c44325c64b0de1500e295852908420f3400d8408a2ab01fc2bc841322aa0fe2a00c24702c20d529ffc0fd056e0a4c9fdd3fb03f51f4601a833d01ea08fc3de915f0fa21e9c149851f03f54ff63a08510a7f71f343d353f9839e4c629fbc0fd0c16114a9fac00d052522ae40088aaa7e721bc43e53f190020e4a9f7c73b07254bc605d81d325e14fb63ab878aa7ab00dc9ea53eb802e008405953e989f211428c9c601232546b62d191aca7cf005c01093e581d602ca8c4c03723111d862bd876087f712941fd4f619ec2169a9dcc33d277146a606091a8a7c70e141c08336a7c314dc12753df90161e8204ec09d0ead4f7629885b8a75b040c1554d83a7561f0c4594d798c8e1a6a6bbc5370ca135ce3bb80a28b3b16743d24d6787060e141c3820f003a0aac29982109abb01f40524d578832))) (q (q (ReplayFast.packedGroup 6 0x13f427f93d099b7119468981c508d634d469d84fd09fe34fc5458cdb151a19046a1c4c7152534fe0e2846508d6344c69f8d35289236bc2078c9f1b9934fe232846b1a6a11dc69dc4fd0a0213fc5448aa1098a2a8a69ad4490a0213fc2818dc51b6e11dc5448aa107d62a52689c4651b8211ac6e98d13193e376a689d4491b66129427f840f1515338e16f82a69847134c2648c22994b184c3284c7f8e72471a317c62f1a99085e2529437042d310623286988c5f32946a281c50e2a1c8c3178c411a9d18be6528d45038a140427f862f08ca352423b84a5154118be38a84fd0e4613fc34c862f277e2a42620c46b0d3218bc2308c7f188132960e2839b0a3a103469a81ed2892329443f8ce30fd235542a0857b08d611846ad8d4901ee11dc3008d01a7361142671d449194a21fc0878d4f09fa06dc0df84ff289232940c7816f27a131fe23b8d48906307a444691db113118be6ad86811a9907160e2862e905f0d8408d462f8a02140c68041c599c6372c6c28dcb1a26071469d8830838b07142998545105e18bc557c035284518be28084ff01e603dc22f8c7e838b37bc68981c5155e37c41138d3e8ab31e4c8c841c59bde350c02881c50e460a0c2ac830d042915666f78d43241a4a4c6898559006a0af42a282591a8634ec41882671ac201f40fd87a722be1f3411e85230c5d34ee6a18d0580a251122accd051a8514762a985590aae34ec6398def1a861474682c87f18523364418451d8ab2155c69d8c730a3a154c6a18d05057a0b245578ddd1a7d34ee1148d0496cb0bec153801d28252abe28085031a7514762ab85590a3a36723e9c01d042918be17782fb1ad203d4148451d8aae15643e994570d022d9439187150d321474614846d0c5d14762ab85590fa6515c3408b650e461c5434c851d08c218be27e8ab5155e514228ec5570ab21f4ca2b86810a3a1484317889b0f2631fc68280f71b3137c66e58d431bbb0144a0947d38aae15643e9846518fd35d69fd82908fa71f4c68285590aae338e1148c728fa735d42ab85590a42154c6e58d43241a0144a0982ef1ad2341407e82910fa61e4c6718d99806a04626bac5590aae34fc1138d049a7735a491d8d3a98ff14042818d4924763662639c5010a0631fc91d8c7296cb187c2ab85590e2a1c8c34c8b651b3934fe28085031aea48ec69f48318a02140c4184d6d843a08a46394d058a02140c6ee4cef8eea2032673ca41147b124c51e4ce388e230a266cc0e52441335617d82a4993f13f428185f719d531362a79172985321fc64f8c2904aa33ea614c87f193e35b467c8c29199a07a466a8ce319fa336467c8c4d0a8a0e74431875d10fe327c0758cf9199a151462684fd0a0633bc22186810bba15d2671c55119c533562bc857b19ce103466a4c29985233ba671cd0510fe327c01f846b19e65124673840f094a140427f83a7184633bc23b83e119c535b6a248ce699d703ac2214cd98a0213fc300860319d6475466c4c5b83aa453a604c4c518b521fe60487e9105e21fc6664d0588ca33aa43fc87f105e30242068cf91a0a11b469184671a36347c6b684711a6135b62a086810c021d849f98c3498eb16642ba4c358da218aa43fcd2d105f302467c93c718ea20bc67d8c3510fe363c6e64c358a02140c2ac8557186921fe6b6854503d213fc281887f0aee10126b6c07d006613fc28187770f4e469c114821d055a325c6aa8039244203540518169080e34f6010812c90ff0e7c8af87a523f2182c300833b1ada512c6f8482f981233e4417887e99a70bec107487f89fe140c2038405003614c443f827904260874669487f89fa140c22180ef04ee084c636821b19a520be63a8c09006633e42a284ff0a06101c2028015004214ac43f8d3d249208a4156882f08e211b49e48c8f0ec2326a69ec57b09fa140c3d787ab0ef621ec6ae94530b4d21fe20a846d279208a4647482f90fe1dec4178d4098eb30242068cd5081a33e4114821d18ea34f469a53c78fd230229b6c103025930d66d4923b1aa93026604846d186948de077843e9bbb15642ab8d019a0248ec6894da183ae1d041c98d95a35648da61acc0919ce30d467c87150e4611ac67e8cef0d321a042308c4108ee33aa61accf919c6140c280923b19a6372c1118c6c981302640db81bf289e30246798ce7031e30d2626c5010a0615642ab8cd32476338a61ac41119fa33e438a84fd0e4633bc34c8681189a2c5e58b84c9186930a61ed83d518da372c6714c09a89e36846048c2908224f1a626c4ff186130a66d0944f181210442338cf918521a046e084a509fe2a2a614c4fd09fe37746e784a5185a140427f84931845302667c8dbd185230243408db298531c543918698981333e46d984671b5e30a460483db07aa320c6e58d94981313f42808c1526da3022614c4fd0a0213fc1f08d9508ee313462884c518511d9e3b3841ca8b7112c1d78756a8b34aec06e4d9d8a02140c6a6923b1b39515e28085031ab648ec6d5545582060aa26d0d44f1b4236daa29c0d50bba110a6d0ccf91bca1c5439184671b8a1a646e986810a02140c62084771b4248ec6e58d4f0446323a620c50109fe140c6268c4107d630a2a28c5010a0615642ab8d4f24763682a27c47119ce11946798099036e06fc0c7841109fe33ac2528cdf02e62c528d3c545234d) (ReplayFast.packedGroup 6 0x542605e80bb16a9541e3e387e0aa0b00dc059550386e22f02a57d4af17ad26ae1b1836f1355540638d871309d650a2a7fc5830b7141567ae9055057a3f22a7ec58329f716dc29e54bd91061b628f7c74123dd192e38d94bd0b6a192c91653fb8e72195c24993faa9f3138437754f7931e265419189a493670dbc4d94071806e01c26a8cd51134953d60ea93fe938f271c1b6836f1351271e4da836b138d53ce1e3805e8ec715e43b154f18032008c05953d380264f4a789cf1307b23c82a77c11f031953b61b28ba6a9d70a54a0053ed82b24fb41ac54e98c760a6417354e79f16402c15e908ca9cb091c04b54e189ca29b2a63c091298d302660494e0a9c72be45d6836917d92ee61b08bb8a9c34d1c6304c09a68e30ec9a38c08a9bf1c6c38984e5285153761b18ae094bb2ae4a6e8ab28f33124c51e8aa914ba1e6450554dd89262a92a6dc45d098153662d192909f8b3cfc1608fc4a9af184c15354d58e721cec5f454d3943a29ac5348a5914da0dfc42254d1857e3d62a67c0c500bd533622c848a9653134c2628b2897ab168c5ea54cb83ae074450154c986e22fcaa63c58d049d53168a78a7aa987157c1e454c1818a04f402f45db8a52176aa5fcbf115f60da45d74aa7a1463d74160905494f729ec55350f9a1f244641ec8eb8a97b18ec90d48458cae2112576c35f06d60db457645db8a56176aa5dc73518c152e61b5836d166d2afe55f836f168952de0438085039146661419198a40f0a5490381b9061952d60a09495062152ce341911ca96304bc1884b8d89a2131c5c654af899e2f3a849c2bd212552b6189830a88b7139c22d54ab8c9a1bc2a54c1f50621529e0ff9380a94b14cc29b85da908b13ec95b86af108951c63269470a9470c34185813d0425115e22b848aa94306e403c549f88ca121aa4ec3bd090d526e01e812ca8cf0a541ac521983e207d4185486b82824864a334845908a21aa69dc5d51a75526614e835888b7116c6ee549787d6441aa4ac1f50c3614f2a49c2990619524616990088dfb1abc0a984a88d27452c246468f8d261bf4347548f88ae121aa45c7332915523606981c8a3df075c1b591eea91713442855489a56e4b4e41092d28f3f1aac0a686dd0f3e05daa43c6ad068d5216274928c8ebf1d7c05354838e72144aa40c29522a551fe0a08310a8fb36146cc83d902f9511638987210d313cde196869a9b0b361479b947b202505f60be9444a8f70b0416a8fc2a6730df43309339270151e671f82bf1ce551de14a82eaa8eb06bc25e547383b23582a38c4f10de547be26991eea8df1d048f748a39106228aa36c73d0a253cde6c28f3c9b33366479b546b8fbe0be2a34d1690285519e8a79465877a176aa31c1090391518636b86d321911b1e3638866a8bf3b1475584131c1151760a0830ea77b4ef43d5545b839e0dbc4535439908a1fe20bed4391c520af473b417b82f606640be464b8e361c4c32554538e661e627f8c05904293cde7f88f3705823ee2a28d14506214ffe39c93fea89f05941ae544980ba084aa19c05928655116a1c8e428d1b1cbc313868ca86f005400d8074a86b3cbc1608f96a8670c0410a542388261072a0ac103054d448e3419122a7ff125c9fdd4350a254fb616e818ca7a3229444453c790b6222c2f1427184e2176a9cdd3ed02354e3608382a6a6ff07640c646f983e21be29a8c60b27fd4cf60199432a2f300cc8bc47d185721f42991c4f926a14c3e0fa930e986b151c61a519385a6464a980c5472829360e2e18d82a5db07449bf52a18e7e4a82953c1d3254d1e661b387989a6b075469a4135870604d2969c0c125d94ade0a992b6a553074c969520583aa48128d9c37f23654a4e1b4938ca51f073c947520d83ba4c8a44cc1ed113122360f4888ca28f13fc8a351dba3b648344aa8361124d48361b1836f122d476e4a4896706d224628e3c07d234f15ec11e44ad895a102a8a7c673267937be2738dee9ef3196417b4df1848219526f7c4551bbb056c25e4dcb85920b347214dc180b60f2a6dbc1b90362063a6d9c057039136be6d78f53056e3cea6d7c2cf05723efa6cec32b042136666cc82bf057a3de26cccf4d05aa41ca6c2cd85212a0b547ab4d85857e0af47c84d7f85ba06426b4c1b5043a08646bf4d63a5ce0aa26b0c503018e07226adc9030a7935560e781d31315353633b8d468a3b124c28e4d4983ae2ad26a2c35f06c22b4a16cc28505b134fe2e080bd0ffe1ff43c3882511164aa406e4d3b8ba214f269ac0bb26aa492a461c7411185344e05e85c1083d33be0f1930099b71d0c34c4c2983b646f2611c6470d3d2c562e08e648b6307440bb451d8e724daa206c03505aa16c2148c603052107160e2839b036e06fc27f850308ca336c28e8cbb1b8221fc018810f08d6063c6e9816f1626308c6d9840d080e1fa46b1807b1bb607b420a80a7162a2c44a2d8776984712942088b148a3b1194611851d08d6371228ec1c508ee14740e28cdb07aa308c2a88501036e06fc23584711852063c6898cef1415344e2808a8899df32fc01880a119de4f246474cef808e0ee4677806c9847071466d84fd0a0206dc0df84ff0986344c23b8471031e2c4c58f8c25099a312a58fc50109fe308a589c4fd0a0213fc5898b1f098a2c82689c4c319b611940db81bf196e21fc087818f02de)) (q (ReplayFast.packedGroup 6 0x20f440443f589f613dc2bc83f4a79f13ec27c93ceab4720f424d55a180fe0fdaacfc16f09b5567627b84f901ee113aacdc3f7109345844245599900a2d82acbc1b10911565602383b4ab271b4c2a385a4a53b030494e4bdb83da2f6aa37c1d728dd56461c286690e5516ce2d685b2a8330254a0c558f80ba159c1e6558d80d6263aac5c66f0919562697382a4a767152c9d9461789ae132c568448f8cd61cac30b848ea85b153c1d348a3839a2662308c8a323fd183e308860f0e550a4630180fd052250b4228528983a64a22092c11f024a0322929c0c124a5561e2e481ff116554de3a081d72a6d561633286630a7953ee2d794faab071d3c1978c28a71f074c9c755818cce1a629c7d38f01b90a1e14382f6a7071cf49c1557f880210aa377c7430ddd1f0e2b78737017646d43e191b2a5bf0f9496f557d8e6e4e0c42c885b114a222c344957b8e0e17aaabcc023081555de31a8cdaaaeb0e1419b88ad1ad23422ab9c667091955c62e180bb25fd55be2b1872aaadb17042e18b4caad71d3428d556983e209caab3c1d324f155960e98390aac7170c2f487c304c9550639b9540a53b1724975929d04c94cfe27d837f0b924cfc1325561a71e036aaafc5c124f155762e0811caab715bc937468f864e1a3a9cac1b3037602bc9bf94ef024a4e52aacc58f080919760cd81990cb9546e3fd87f70fbe1f9ca8d82f6aa9713c437b55438e6e550aa28c141229e4604a249450aa8f193437b552b8c861bdaa7ec64119b54b8639d81d72346125c970529d904a1f220e2c1c519f1047639f929d0719045e08e8005022d4b0e39e92c2a9d30fac2e087310b46132c35585e3111e1fd441284ab083b069420e50ffa2420f6487f54e38372070404b4be18a9e16e25d5caf317560da45f054df86c62cd2a6ad52b29c5534e39e873317e152d62b885e6881b152c20651938a8e464a980c0312601483e123920e84e3163413844578cd6115aa55c73729a9523e335948ea5631724958445b8d72116aa42c6b529095176339945ca893159ca24447b89ee11ea3b3c4fb0ecd4c2e1bf930aa92f19341765493aa9651b2618ca91064e299a287c7390a1d2c5e58b8c30a04b4094862821d1fa5356e48789070926356aa38c2310f6a1fea9e3d4b52301496e1de914e908b03bc42251e3837212f2422c27f10893e861938ab4908b54044224e51839e507a623d223188e05cc1148ed2988f40ac9128eed02da3cf410d8f44986739445f4cfa10452086c81c48458e361c4ca55884517d210f42db8e2b0bb21c840f8954f0ac234ec02c949297d309ec39088451f660cdc2db864d087a42941d382eb0032551a422c8450e361c4ca5545618ac20842422c8450e423eca5edc58123c62262422c277108a38ac0f8856129fa53a410848458b2e09ec19b884507c20c4c38d8713229e29749e385bb28e254b4a0f8a6f10d71cf492d85e8908b160c2db827704f60cdc12990410626165c38d87130b761934a6f886b0de6130c23682eb03ea0a6469d840529a621145e88be317d62f6c5f483eb177f15bc883484586f22114a0f8d490ade2a6454694971555211662e8bbf188e315c6278c3329aa2112a69cda114e21cf4a698a72a83f507ca9d53c7898650a2820c295245d40ee39e93c70a2109c62b082709f4b15e42bd90409c9f3aec727821d1c75395672a903b2022086c7624e559f4a390410e8e549f4b08a47d25021a042088c84f5279a83e49e2aabc5730ae22ae2a0fd2692a7133fe0418cfea47b48f4a0f4e519ca238f410e8ec09ddb3b9410d8eec83bf077c1cc4df79bee08747044ed39dca088c7694fa1a016088c7d05555840e0cdaaa8d551066d3e767fb82231f393e967d282232021554e176955185f60baa3b8c02f00da1dc40fd512b8a8a44aa715cf991c8e38fc71582211c61391e72382270432394a723ce471d093e667cc822b043e08947d14f99a04e3e641118fd4a04f08a410d9026aa9f15841094e47843a391aaa6c6030c615526731821d1c8955163008630a05740ac74a8e33043a3922815d02b1fca088c7cd502b843608a4815468f8ade1a3a95ec3612a91406e39e92bc9f67190c66d4c378ae615c461b4f959f66088c1148f949f673ecc10d901aaa5b54b4aa2554b8e7a3982710c73f1c4249eaaa4c14b27f1551e14c8d3aaa8b532c537468f8e761a3c1c95543a8da15b473055418ada17aaa9fc1d714fd54f60eb8906aa771cfc1c955398e7e17a2a38c71b0e2651c292cd2590bcd54de97091a2aa6b04a417655338e7a498a8d5c1d70e82144c8d592728d3b190c34e55318e7e1794a97d26924f111fe32b847eaa5b532c0e78a0eaa5754ac1b1836f15cd54ae5e08361166154a6120935aa56f132c95b552785560baaa92d34f09e5536e0af94daaa47548c1b1836f15d5548e59b8361178932962a68ca4a8cb157ca32552189a21442a8fc9ab13b5531e2c584230809197632e8f788e531ca4393858d049e531c04681c88fdb0dec32c8319050a21b43f287ed2a3b3de4a8dc1a30691546627286eea4db075493652b78e6a0d8c95b9281274d2ea61b38ba8a4db0284269926c8d1f22ac347551793b60dc44dd5515825206524d5c9ab135a0da44e5465d8cba1f72a89c4df19dd54462d193a6aa1f13ac379550d8c760baaa85c36506ce2bfaa69d4d314cd) (q (ReplayFast.packedGroup 6 0xe7c01883d307c23964023852588ee355c2928521077220343ca87750022045404d806c9cb341bc235907290e712b407b81a70062104c30091791a0221ca6abc0f70062011c23b84512bde20ca439cfbb1f72164c7d481ed00fa21ca680c52b0a620f841d38fbb1023004c4084873873e011c23b801110661142256c415034e14ac1d9846108d615dc20993c91cda39ac73b8e6f073e03dc07d85930a8e18048b38e591cd207b473984770aae34021d9d3c91ce1069e20a81a707664f242568e7108c239b2256c3b3095a118483f841320ea1024210906b07ae57c484144ad882a104c1d990792102102423284ad0842151c843906f07ae011c7e082d5111a1dc43d780a109471e4c08b43b3834e104c20a80f7076641e420584092792128c20c84211ce241bc8438349808e0f5c23b8348876703dc0d3841308d6408c1e9887327920f8473b8e6f1cd639cc73486010812155c23b841907661142439c46b267a104c4398d56a67b11ac114889f2129408e23581a7074e03ec43984131aae227c83e902320e5355e7dd90231f7121ce07b8413008e355c04e8fbb10e63efa6abc04720fa422c439c40b081211dc1eb84a308320d26ae1844e834f104c20a852f0aa20e941d081a7004e010c1a4907d212a12b4205840928064214251841920e6422c07b83d508ee50321a4c3a50a5e069c01380430742104c20a8349267a22343d3880510e6118483c908d210e502c20483d51aad21ce1d0907521061024a01841920d641fc1ea8872a81741e4a01906ea67b57d47de4349874a14bc0d3802700860e842a8810f0826111c04e8fbb08161024a0184a308320d2204ec0f7073e00c40f482d5111a4cf404e87a6834f0e842a8853f0a5200c420984152bee069c83b90751f7641ec1a3d07d0c021a0416a93b2834f0074079810f0816102425181a7083204ec1e78349068e4214845909520e60f542ab847728150d267e18fbf1f723ef41a483d50aae11dc1d9c3b310550d1e16a888d0f4e1eb43d4882910de1d741a3908320fe41ac34083d50aae506aafbc46108ba102c83c517985aa45e2256d07d095a4242afacfc1095a3eeaaf9d5f104523efaaf8c03104523ee47de804708ee2d8407b880d2bdf1e543ba8115014201b2af6c3e120dd0ece40383b2a837506c31955eb857e0b4416a8f4aabd357a415e82cf20d157a67bb82b71eb549d693a80d8abcf073405092d4a4f70d8493d55e582960da40bc531b83a213248f0931b09512b7e2358190958f2b1c576950b15bd578e03f81730822029aaf0c46b08da0baaaefc0d50501577604593e4a5df140497755cfa5ce0aaa8d6c731235950c629685b881bf03dc55782cf0a3e50c206cc0d9033a037aabdc7370ff61ff4452888b2af61a42ab4c6250b3e1b62a8ec735029a133c9fc551b817a4ea2255c511263612aaa4cc6bb2931544635b91e8a8d31cc4a885259a4b2492a025c3670095518e3a795cea573056c27491b91ef309540c94e61864e468a6f2c1ff0176170c45992b901b9374e194945c9b8b0cb46b5c6690d41353e39e8e61270534ce29885370552528a691c8ff004d33ce54883231471176e2ed94fe99b3161c2054cbfa8d20722647c1f304ad259601981fb1a66028a4b0c32714e1255e29c852f0b71248629483ce914f07ccab448a1a29e5124a2e47ed870a04e4a3187eb8cd20c323f2c29706111f5e018816d014d1e3e1c1838505ba0a8a3c6c1d3134116a62bd85a88cbb07b403e87568aab348c67c85550452087401a8c8f0cba353a346ccf90c5f11dc5b0455599f208a410e8c8f038a18bc6f285550cba0b549d986811ba51976679887f19b232fa2aac6030c0235aca1f8dc486933cc47e3917d1f790d1e300845285b3153c9e142d7807e02ca0d3c15f0219012e18c82850cb21ab439786272a36547432e87d7114222c445382d905ae1a3434586dd0db6043c01a81e90a82130caee87eb25260d241a381a50346069c0a2814f02a215ec7bc87ed0fc21f942ef85550ae608a410e81150f161e3c3c6887b1072169c268849b12421e943ab860d08ee012a490c957124225840ed819092af33bc4ab843712c9577631386ad0e5e0a1418c951d0cb2228434587d705ae1f7c10e82f48cbb0c64142865caa3b1f6c3f3951ca67713540e8933aabb7056c0ee84e3032157663338486abaf191431b853cabab07640578192a62f138403c416382c64c5aad7c0372b5d574e35c95bb097d57462a685b8ab9f0cb461455cd8d7214f41ff84beab970ca48f555c982ca1b041ac48bd917a20041c848ab91561a2aaddc54d2b754c5e0af802696ab09dc5aa440388aa523c9b284890e3219bc0dc914b0a7a100c260438fa62e0e3aabcd5790a79571e0dd84c0a55f059495746b98d721af429e4c2d88aa30b2ae2c54b0daa0b44aa249eb989e09fc4f555c3a7960ed2ae0c2772891136ead0816f102a213426d55bf8b0a161c25c55bdab5256d2addc5870a7956e612a8ca0ab6f00cc42f43fd89f613dc041858107f921261fa884909b10f8e3a5958080eb1d34ac0405380a60f8c03a52df80764b7aad0c4fb09ee56828bfc57922fd56d630084f709f2113226cc4f709ea1362ad9d59d2b6320cc3d8888cab5f022c01344d98da21362ad6d15d2b3956ae27c84f509365674ad4c829106d569e9e5959cab4b) (ReplayFast.packedGroup 6 0x74c2e0941f06260c9c18d89250616245248ec0a111c6236c46c85c106c24a7a46fc8df01422472769d32b03e237de7698df71be94cae00f801900dd323e13b8c8f29e21b34a78932b09da07740c881bb2c6d4cae0ee84fd070e062c0bf932b122207c4a085639a7260ce2aafc1d32abd55961b19564914f03442ec88a6ac6f229c389926080e710dc03956358b6a095c13f94f0ac6743ac7f182bf20c958c635a86f2abd3043c16095e8ac5f134c95f562d80de40aab15c753218158a638881b12379589e731833d1ce557a60fa95e91fd140be8178fe904363a62b12c1f503e648bab11c5d304e5588639d938eac3715bcb0d561f865230a2b0ec6410e32336ab0dc1d70b823a827cfc22304523e7ab0cc08b2549386e39a8e1b0719585e01d8072ac2b0db458c561389aa230a4a5c8d900d6252a4b4c8e500d625a2b08c36916fd583e0e881cf039a2752b06c1f32c1717dc12b560989aa1b7a06fc16d01bd3a8639f8ea09a7f34fca9d560783aa4b52b01c7852c0558163a58698ac071ff41c552658e864992b00c71b0de557fe3a78c28abfb168cab155fb8d6e486aafcc25126b557de38c86f2abeb170c8b2431d863a468a6bfc1db02b235fa1d6c3ad089646daa7ac573063e53d2af9c1c108554a0e14a82e4883b20943fa83eb083a4a0a918c369246157c60d7835aa97b52f442b54a7862e529aa8ec36f2a390a4e3058292ab530dbc95f449f893e11dc07e860b2b521142af7c43d088a57b6063842aabcb15bc8b255c38e6a4e3aaa1c73f0bd511ee1bc847b2a85568e0508d34aa871ffc947519587d646520bbc1cf029a05daa72c6ab0e6a1b72a6fc669272d1f3e0df872a861719a4185429381fa0cf414987cf23e153360ac8354a6f707a42a4857926f607ea7c4c5f70b712dc616882cf1f112bb65b88aec8d3b1d0c34e54bf8e321bc2a46c4c52911520e05d947f83aa036aa37c0bb26ab07549aa8510a86f57acaf452518e6e02f42e0856f24a150ae18182149ddb07544354ed39da608a4776541da29a492aa0dc5970bd1504672a940d98661b5c815528b83b60e62449c32f23d5208694588211125502e3a89260a8070284af253f5852a0b9a9e3c4972a85316e0508c5aa6fb06e40d88190a25f03448974d7f86b60d543878d7f18514cf61688fbea637168c4354b7186de2b1a576cac715da2dc28f2c32714e945e68bc82d12bd145e68bc8f4105763cc28bcc2b905a63f1a5b7cb6f16fa2e841b1946ea2cf1bac373872aa24728dc24b8a40a10b0584a72507f86c64e9a83ed2ab09e541e62c185850e5541dea5b948ca0eb0f0433993c6a0e70b2c16190e4a0df0b8c19c506b8e861a825e1d4bf20d62ba41b78bc2a0d70d84a6f4d778a5635da811c10b23013ef633394cc9f771c8438986a08c6b18d431f853c9f73401434190089f53448c88f4dc58e9e37127adca7506ce29625d9c37117653d5609d848a9ea7199c33983349ea31d24a0843d18ac6199c1e84f4fa9b613ca052c07f01493d3679e82b91f8539c67ea86811fb139b612c94489cb30cf49fa823e9b331bb4ae84d578cce122a680c14d263531de0e884c90a2131d6269886a90e7575cac0487183aa520a2f2c6d923ca1792408c67328fd0d7635f835c8f530d9c142934126fa4cd23bad42b16c11d7621f827f087912be2c784af0815149ead188088767023c2128406868f12bcaac409d882a02741a38f5708da42321a3c347013a105429383b308da0f5484345278a823d5423584611eb63d4c7a883d5001d0ece2a0847108da119c84890872102003e23b855707361a0430083b3001e002c1dc8809100a201c437887110c631d43154347813a104c20a834707c2149a1a3c347034e149e7a6846d20dd0d1e83c846d1e9d069ea018421074e004c00a8c770799027620981a7002a02741a38527074e41c4a01907a8a4f0f848384347882a104c0d38015013a149c223834707a60f9c1f08e692be241b21a3c4150826069c00a809d0a4e00c408783a70aa20d1ca018e5920da3ee46cc875c868f00c483b83471f751d76340859d8c024eca293c527074e502c230906b280641d2293c52708c257b2293c3e120d5027604e8526876718042ab854708ee1a04228882b10521d7444a941c813b1dd41d9846103d20b54446809d0f4e1eb4437859d113e420a2cec39b0aae0f542ce907e8a4f1dd42a383b308c20e6c0d384131f7a3efc7dd80f70c0211dc04a84511f5245740f6857b0a4e155c7e1409d8eea0ecc230839b03d20b5444687a70f5a1ea4414886f0eba204484180f70c0202742ce83b108a120462a3839b0aae1674408907e8b3b151c300859d2a891dd61d9846108d6069c84590850a4a39dc256c3e7286d0ece0d38015082a12b4848855108ca0e9c1d990870eea4202408c681283512b630f8415021e165c04c84ac834f043c20a85970132069c2308465212212b637b9065032a05b43698a14834f069c298841310e641d4256906b07c220448b344ad90e641fc25683d7075257cc8414873895a21cc6808047082a421c7df846b013a422a680c87320da069c20a841310e6355c44f8d009aaf14ac2988e5907c20e9c00983cd084241da439c4ad034e14ac2988413082a21cc3ba83a70026149472c83cd084241e4235907c8a4b03dc1cf8031008e0f5c292477581ee))))) (q (q (q (ReplayFast.packedGroup 6 0x75ca0f92630636356c48a46e183e63eb40f89019043a411236fc2bf27691aa60f9963500491a9e2e18c74887707d40f98025245e253c0fa81f3004a48bc48b843b114e096414081f3004a17262da96508b6307d40f891a31cc20c4c1858952887707d40f98025245e2524453827f12a225342e181d109a6478496188c310aa088499242db8c9a0b9a131c7ff071505263fe888b0ffe1e1c45381f32a725964954414789f213dc4bb411381de40aa039d53d11ed00967c48073004a4cac453825902260a04131814712ce257446d84cb07d6256c0a491db123253c441384f301423c2a0a4c8a704b20a040f9843312be1ccc0a441479f12044c453825926560a041318073004a0b6c21d897f07d625d4219814688770d8c47942db8226229c12c932b050207c49fc814684c74cac4538973129a256437088dd0e6a55943ff87872c9a0184401411384fe044a0a4c2db0292095a039c11300e614bc00c8147086e0e9a0a3cf890bee07cc13f8257013253c421d8985028e1d9c131443b8132229c39a85c904c61d9c26892a711b9098e36f92be80e74cac01181f30032259c08985f700e6095c9f2895f0e6616c40a44113a656229c12c852f0a7207cc14085b901d6095a039c02303e207cc00c843b00e617dc12b87b327c900967c4932b114e09640f88113004a098c4b3891912921a9c14080732c1a095435487b389c65042354c959114e257426584332912256a131c2632656476c35388a704b2008c29c82810d5210cc20446a980e610dc354894b06c625a2354c1f11c6e392c10e8eaa8d4f14bc29c81f3015e09fc3d9426384c614bc29c81f304fe1a9c13f965284c74cac4538259104e0a02012cf89004a098c354898506c6253a354c2630d521d9e37084d112211b864b9836312991aa613181f30d5209fcb0586df8e82075c45380990dbe0d8c98e88d88dbf229c98e88e48d534cac453825905024cac8ed852f0a7207cc353c0af0f65098e99591db0a5e14e40f9896712be1ccc2d8814904ae098c16dc8a704b217dc140402582263e24995802512ce24644a4895f05b616c6268895885b74cac4b387330d5a07c40f9814904ae165c9d388bb0fea4a544ae84e720523f8c10e90e68293229c04c80af28de236a012c1131f1200944aa8927130a4afc93987fd11161fdc3a088a703e6130c0a4809904ae58b42cb827f275626220a4c74109ea229c1bf81f503e207cc0a3913b1dd63bbc77981ff04ba0d144a3964310cd051e3a088a7015e4a9c472402582263e240a487f91106051c16d80990b6202bc01285c9914e4bc44a74025804a007c011801909a2348a2d8c91f09a2246a16dc1f304ae14bc29c962d04c709fc2dc420182520ce20bdc31b11e105269398906828f1cd40898f89114e07cc0a386df0b2e095c04c92bf129e247c05792f0828f1ab495f894e82273e2499588a703ce05a48ed85c911d616c40d2814b0292051c4a488cb129e4a3c26a92170ff61ffc3fb87f90fb21e748e4888302f61c1435486a704ca098c0ff8203040208fc49b87bf0f76592c6ad876510ca0c4c49581f70c52044c16d417b8e6a07d40f996550dba165c30f8257013205ec08795e88b634cac7c4816923b6172447585b10ffe22ec947895f0dc2471442b934a8dc307cc4a4895f0d5a1ccc97696592c1116c642e932b1f1205a48ed85c911d616c49a5895e8b631e740fa81f3251e1fe44418767129e135497685b10132043c12b85970dc2187caf4c2eb125657acaf48fb68ecf1d9c26a84d712d94bc697888e091d74cac7c4816923b623acb29c1f103e6594c4ab965f84ae039481548eba65605a48ed88eaa7f301cc81548eb8876209e039964c8ecf4a3c3fc88830e6a052c0f9907f2cb24fe22e4d32b1f1205a48ed80230a72259c4aa85c9257e26143b38433086e10ec039840912d23a323b3c14b2656259c297853903e6262439f93f901321eca2e4c14b2cbe251c2e4898509a625ca2e4d32b12ce05a42e48975086610d4b2945c9839e229c06085c906fe07d40f892eb0ece209c097880111d60c22b2fd32b12ce073c45381ff06360e2c3fb91c924a625d4453825912e6134c4c28433086a0a027c4c1f31f12095c0fa81f306aa0564b2bc02300324f927c4c52f0a723e229dcc60b27724d42b2ac1cf25894cae13d932aa81b07d40f89656a657244413e890b2caa241c99588d1114e1ccc0f881d5259e492c9a593870986597404c940d25a9597648288e72cb7076c98256598b2e026412b5657865a0c2a039c01f003201cab2ac27d0ea64304b2947b38b72095a118c1ff23661ecc11856538a5e14e40f985b92ca353c412b562783ea07ccb1348eb86260e2a453c8eb04ee229ab27c56f0bd559360f8902aac8307d419796409ab714ec0fa852f0a7207c429a88112c960cac6ad564b83ea07c4408853b0a5e14e429a830b1ab55926185890eac8f09e42215645862607d41738643115958b600f81f1003258b246fc6410d3d229e46f88eb114e110c13c88eaac87194c18856418c8e0b9ab1fc0bd271d58f648f8361129d58ee46d88d906c2234ab1bc1d710d534fe0e9873f1a7d3b4e0e9953a991f0c9c2b78ea091bf23ac47f827911bd2476035962091bf09d413b88a703ea14bc29c81f103e6323c2cb82550b7248bc3668ed311be247446989231232) (ReplayFast.packedGroup 6 0x2414481856f0d5e195c8b241ad921e007c012874903b64ae409988a728c6066e49f893d0ed21b344a04133914e02ec29d85350a5e14e4abc8025003e4a2c189828503360a14453837f03ea079c0f881f303fe46cc69c90171f2e407c3e287c9047208dc19f81f903ee0e743ef81ad05ea04cc098865f0cb646da0cdc8a70176009400f928b0626066c0ff91b32a0e0bca12ec7c3114d02fe39e9606803f229c12c801f0d5202fc140401f804a4c8400f4149914e096414040bf804a4b5c00fc907003e1aa4485401f817e1b8400f40bf8e7a229c2e1855d003e0e2405f859710d605243bc891b02e64b520a4c55d003e229c2e1859710d6130c12a84d3098a597200fc01f12be1aa44b181f30aba0a3445385c30b2e209c435401f8d5202fc0fa81f3004a48bcb1e855d003e095c2cb88e7114e0d844a886a71299007e0fa81f3004a48bc05f963d003e05241b081f503e60094917894d09a6096e18d88c2829303ac05f81f503e60094917891706be244c45386a91246170cb1e8099003e58ec12a81491a6a0c74261952b1249052e3ff87872551007e0a5825b0f96007a12dc14b017e07d40f98025245e253c48f894112be0d9412d8930803f052c05f81f503e6009491788e7003e25444a1896306ca24cc12dc32905b5007e0a580bf03ea07cc012922f0046006400f825b2c761eec3d9425b914e0964aef401f91ce157405f81f503e60094917827b11e207d400f81f100322044a06806f04b623641b28e2b0652235212dc73d114e4b3c925938309a6351a0a5c0bf087607d40f98025245e229c1bf81f12c7a13d42ae87410296096c48b891512460d041af85c31226356ca36885510c2219c4008653295a468a12dc1f503e6009491780bf2c7a052c3a0855d114e0d841b5893712a224ac2e18d5b04b6165c931425b83ea07cc012922f017e0d841b5892b1ab658f412b825b0986551a12dc099114e25441c481f11a6a3684b1d831301ca38aa0a5c1f3004a16d41c480bf03ea48bc0f8814b122e24541af89111226356c6d08313064e0c2c492414b83e600942da80bf03ea48bc1c4836106d624dc49589110b62356c6ca40bf84b6097405f8915029624e4b17893c829707d40f98025245e24dc48a814b04f609f446b89430e7a49b449e40bf84ba15740fa81f3004a48bc45381f1017e245c147894904f609f446c89511bca07fc8b182291f350a3e0fa81f3004a48bc49340bf804a229c0f980bf0b8658d448540bf83ea07c42e4901d050a10ec1a28343114e09742ae84f506fe02fc3b3826505e20a3c3e5c27d11ed0bc63e487c7035a0bc4386476784ba157401288a701761d9c2cb85b50ef21ecc4698c7511c51ece13d88648ef3256413d88dc8ecf07cc146d65704ad02fe0fa81f10b924074146843b114e08dc12e802303e600643b380bb017e1ecc0f88f9b004a079c2cb85b504aa23ac77580332c5e23343bc4767a4e6472c13245c983fe229a2aec1d703aa074448c827b11a50a3e3a087390e7a258c4c396411265097612d89410876229c0fa81f3004a48bc4a78237123e09742e48239119e1b1400f81f1003209540ff901d1f3640b4147828d050a1574a218e488abb152445381ff03ce08a401781fb0f4e1eac3ab87a510f602fc02385c70cbe16948d987cb0ab9172645381f103fe3baa12ec025114e07cc04c82570b2e16d44b689810142170c470827b253e257a12dc43b03ea07cc012922f114e1d9c2e4895f129e247c0e7825d11c209fc4c085c30e7e49ec3ff880104b6026412b85972a6215bc4c187d98cd253f212dc96d03ea07c4408897909f2073c0f98025245e253c0a588a706fe4af426184cd12f61ad442389830cae21b41a2901d1de6096c12a87d884bb17243b3895f123e25b40fa81f3004a48bc4a7843b114e07c406a80a129e23bac12b825d0b6a26040a4927a8fb30094453837f03ea07c43ce81ad02f204bc3ec45c98ece17240fa81f3004a48bc46d894d0296246a46dc1f503e6009491789470e82069446d80d529e24a8c95f8257014210542da88ea928f25240a5891891b7066421d88a703ea07c446d814b068624644698fb7203a09fc12e89230432087475048db83ea07cc012922f122e58bc4a445c98ece229c01181f30032172405d894711b609fc3dd8864928f229c2e480bb004607cc00c894711a609fc3dd88ea928f58bc47f4927ac5e2532475c1d711d6229a413c91909a625622e4c767004a229c12c81f3104e17241404911804a229c12c81f50a6a130c97c86f72946232e326943a904f13d43b381f503e2204401288a706fe09fc413859710ca075c93987fb0ffe22940d6812f06120c4418987110e3219a495f84c30de6187c46584d311d7248c472c5c324f1232e4b5851d12e12196453891912c625640e886a6904f07c40f9965e8fb30c4426192f88ecf007c00c827b00de593216dc02503ea0b6a21dc43b04fa241c21d81f503e6009491788a704f61f644a888d90b861cf48f391c9110a506c3b347d9803e006403781f103e61f647228e2d1cb60874b1347d983e207cc7ca476788761b8613d81f32ca110ee453802303e6006421d891912be0744354896312b2170c26987bb10d510ee0f980252c6a10ec370836106be244c01181f30032248c3b387bb8b2e1ece9f282568ecf229c2e1891f0e82)) (q (ReplayFast.packedGroup 6 0x14060db855508d6326a102c205036e1554280846108d6373c69884770436515a280c715124a06dc2aa84fd0a0213fc2818aa1152a11b4230846b1b9e351c6988cfd01ee0fac01781191b7a1e2c0d388050d1a36aa102c715124a13f4280820509dd1c7613a8210840b2474102446384ce095a102c71d08c624a44928ccd005a246c3c9889b040a33e2148c4770521118e30f81b70aaa118ca1f82ea8e3b24a438e47158e2a1c8c4938698925308a467c4763873a1d8a492c925124f06dc2358554924b24946988d91059e247467e4925924a343c16a891d19bd249616882d3123a333248cc3d51231248e4d0899d0926269248fc013266524760db846d0aa9085e8b08829042d246e68d91911999246623b891127962b1248bc32114c9245619e93b8922709cc140491188ee410a485c033276524162a582bf2a991c7630086030e3a346a477d3af110121fe31885230eb11c76a1f8d06838b23bc58741bf83fa35b41118c6e836f13fc0e2890510fe242c38e871509861bd40db81bf1ef1242e48281c509fe14e2482c1c509fa2a32481c6570e6e579243fd43d140d1fa66798a668e4f279c26389e08b672f3c2638bd68a73350c545443f91b22e4a0e2c5b30e4e14e4208843f09fa140c0e2843d07ce327c63341c599f21fa411181c48fd316cc3938539082210fc3f48c9f19751fa667c871509fa140439184ff0d3229742b793be8b6716cc393c4ff0a061fa443f84048a7310fc27e85030a7210f22d9c43f09fa140c67589028a731c9c67c443f89fa13fc2818539080a16cc67c85f7120603ac21f872787ce320c1148d168b6716cc28184ff0a72101427e85f72882240a2d9c5f719f2103c1f38c97045234b229cc7270a6214dc29c85b291bb011c46e47278e4e1c7443f859504a2240e4818cc7082236ea481c415081e32ca43fc52b0a6213fc2818d8f239e101c00a801b074e47641e9890310fe10546578cc9196e151c67c800f197521fe2618cc710fe043c2394903898606dc0df8471031e240c6ed8cfb1b9a331c6d4847702de2c4a481c4c3037e06dc0c784fd0a0210546578cbb196e11dc5518b1f162523de26888c291e702f497248f1844e0894a2f43439ad20d0a477d4dd15dd15fe2bf8a0106c6280a475cfc505aa5342473c0152335238e01b932891c351248a748dd88ee03dc24d8837100a20a49ec47cd8c06151c369857b0c6222548af87cd1cb1236e32a82aa8cbf197c09d848891b32e345c784cb17311f3e3fe888b0e62170c3e785ea91af1cd495348d58b861572469c4d1257d234639885a32755233e35584cf1c352336ac0870f1bdd21b639e85ea8d53133c3544865839a135ca01484789a6568a413c45509111f969e6916122b11f3e2e181d501761ffc3fb878723924b2a179d2d305e51f2e02d8db28f7702848dd47b38e62189c19186db258239723cfc1650d82519a3ccc4d123c11e3e86b840f21cd1e363a494288ef3328c205858f0de91db6181867485833fa41608fb68ed3033c0134767a9f60924a02853c8dc302c4055914a8d5f11549a784e529411aa60a6924d2872516a353c14d03a212aa335c1d52411197e243914f0cd60a9a32dc001001604622e4d3df076d107626585c1083916c639885a32691157e26f851b03624d3a2aec4d1263514ee2af956e8a6b15b49cf452f899617042d187310d56107445d86d889df339c52244e9806a45da21dc76127e630d21a2cf952a9238b21a1c1b51a4a08846844341837a1f3a19fc73126210c760e9839286171cd4ab242f5864e586a179c4cb23290bc639a907e85b7170caa1428f8cb253d2146c38915d90a1e35a9518826304c41434285817a4a22039c0731c8d09760eb878c8473022c16b423782721f920fcc6632aed079e3a094d2834f0f840d3419b82061e3a064c259114e03220bdc7390f310526267879e826713e499c411386fa4c8a039c225204d00961af950a80470554a77401f803e008c0f88112804758b400fc023003e07d40f98025245e09ec13f80af04ae01cc0a4948502f6066c4a8896312fa0d7c499813303ce354c4c041e7804a007c05784ef2a29066e00f80af03e6095c13d88f7114e170c2cb941f064204cc477417b80e6007c01180af004a07cc12b859704fe09ec06a81f5245e229c4a6877912de0d7c2e1941f026624b20a4c025003e14ec29785390a6a44e4abc814789d25752039c01f0046009413d86cd00e504ce00f802503ea07c418982e70dda591489d83088047008c0cd88f6804707d40f8802306260c9cb24817a80472344453813303e6008c8d187ff0f0e4aa404c960a804705241af88d1114e009409981f30046051c0ff85b504ae02640d6d2a902a7074c3bf878523921ff445986ff0725051e45380bb003e00944a089290b6a13bc21b952b127624744a24023826605241af88d1003e00940118539035a07742778433081252140a3814502a60644094892e835b00943a2801f0b6a46e40a3815312f5051e0fa81f11022051c0e9802503e616d412b8099120e229c05d801f004a0dfc0fa81f109de4be4a58876c833709f4099c133029307d40f98025245e23ca099c025003e05243a481332c3e590448588f111a20974487413392162344453801f004a05240ed8749257223bc09981ad033607d40f88811028e1cdc45385c306fe) (q (ReplayFast.packedGroup 6 0x3a84564832515f949061938a9ca46f2dec1b88af8a4672cc45f6836b173d48be39c8bf2a4330c2418781f519f12de690c92b296cf13042308966921f29b452c8a6f143a5234534490796762d9c5bc8b7b291a2dda47dc90f120e125c47d42a1803e0a841ad4fd39fa6072290bc1090391482e14e8356a413505c97b91a4a3fb299c18d8a4ca3b705744c351d9882642ba6a2d1d91a8a2dec1b28bac9a8b35141b58b6ca3b32be46a28ae6a3af36bc7b78fe1057a418a8e9d0e31fc208a474851cb9dc2104c7f951b98e5e189c34542a184920a841ac4bb3ac222d9a012c025176546de8a5848a9d73446480182291d712ed61b08bb49b9f48b46e741bf882606fa723ce4714c9466e048824ea32f2b2c5b9836f1711465639994bd0a21464653b84911511348e6918500a30b5614a7e517f8e8a1bd28b8d5851b561b8c28051698126101a056c94f042502a605480ad004d459e0e78392a2c70bec8444ea186420c9c52245ab83f21904a7e87190cca16ac75051598c9a0ce281bc6b50a013e7e38d86f49c9f393c7cf90370436401285fd0bf2273436c7f282251d29436e113822b1c6542fe84f8fc9045239e21c6c73b071941fe74a83d51d151e467e88791217d41e69de81faa0ef07f41088715836a1c5282ecdc120b9407e6db8127203d4176a2493890791410e1ce937a91c3238440845cb8b9a172a816ca65064e2a0a813c1630975408e7f18e930452439a10bcf6f21c2418c86d8f0921aa3f8415e8216a03f06e404b9148a03b0d4408482aaa0330d6c0ae896d06ad405e1c29149004e07240848310997f32fc0e44fd382c6256a060c0c1267d3f16175923f05553ea67418fa1a18a08a47e94f9d8a722a32247c48f2b1614f27c4cf8906420c945394f899f122912029c03b00a53e56337856888b304ec22c4d1b8cde346a7c4c32714693de61c181c89e6f0a5c35e4635803e18d437846ef8c821bba792d149066d3c4e7ce8e369e170e1429e8cf9123a528a782cfa114dd3bfe2a883a69df740141158e3a9c270844709820e9de72fec6008b0109aa2fec95f8bc69ddf15fc50a4eeb80be4c22750c7450de13986307891d05d5396633381429c972a145328a052a3a29f2724cbc72a6e2fea723c49714e5391667c830c9c5b007421480d29bb733e41884dcf8b2a14f222cc45909111a4639b869098bf1ce43978c5e9b9b022c2154dbda046454a6ddc123004d36a638c8da89b67122433a4dabab0a1a626d4c59519f13656083896c9b231b04a274cf38c1e4d322e5c5cb19e532fe00d8cbe9b1f3c843418f2492871d3c4a14cbb877a32ea6b6c94f041d35a60ec818e9ac733e42804ccd9fae33347b34d5b8cd20cac34e4d538e8624926a1c715042934e618185009a6b079419b83010391197e0cb865e9a6304340134d2d8b0a1aec29e4d23a5de19bc29e4d1f89aa2b3268dc3c10ad1345e7898e049a1f0e1c29d91d29a133c7c3438f269a0f4dcc7d44cfd9e0a3bec2078f0099f73bfc3408f0299f319c4336853c897f058c25f45d384b2229c2eb85d319e7575ca224ceb8b1e140266fc46b0d3d333615e905c99931a5434b8500998f0f6c1ea8dfe997f00840a14cbb99de110a65bc91d2281121602d8484995f32bc65b90ef0d0a438a65bc6830d0e4392659d5850d3532be851909f0d02426a651c6f30e32327e2b491c099371594a154c9783fa06d448e8307191724c429e4c878c86320e3a186f098eb06ec0d9819098e71c64387869a98df06240c181c898db554419c4c678536009a5e7d0a305aa3d725c6c54f27810a86150853c963f10ac2214b13a2b65132576c2fb199d2a861668fe893130fb434f854d2b09261e07480e1039126168fe8d5c930707640ac818e930306ec0e0810c92f325e43d7497fa24629124bec2490b2925ee35c84b892f300c43c9877b248125de9cc871e92eb452c24440a5806602924b9d5a5093125c66ae865d0eed25be16a90e492db2474153496b84fa0cca4b4d4710725259e35c84be86a70d4c12742058af20e742a386010409258e35a8166842f03dc0b78031042e1e2c08d41bf80fe06fa4afc16112bb05740134485890a4c9a4adc09308151af609c810c858350dc1608f3487ff0ffc35e95c7085525662498aa092ab4d24940924c92a747ec4a8c0c904e5253e02c80550391253613d83369297042c30d940892931adc3794947a296049c6db4945812207224a1c6691e6d25063568369267524fe0ed923e927b1024203858f097924ee0e493090aa91f2e33386a0836f06dc3e54939836e4ca2471c1b711c514ee0db853a926f06dcac44933836e41da498c1b720f124be0db9166925b06dc65f492b836e573a3f6c1b70fd9123e0db848e925306dc6b14927836e52da307c1b70c1d24960db9590826b06dc09a491d836e4b9a48dc1b726b922d60db92e88e5706dc8eb4723836e22d238ac1b724151be60db86f88d1b06dc8cb4555836e45c2281c1b722d114060db872a839306dc0e4438f839e0d841c7923289ff06dc0bf917089fb06dc3e583cc836f06dc27e850307ce48da102c7a522fd06fe9248033277506de0db8c8b1252347a0dbc2050a0231bc2a581b70aaa11b42308c6d190e00d430080f709fe114423b8c73037e33e227fc925036e155427e84ff106620a43ca8895230a55140b486c509e5) (ReplayFast.packedGroup 6 0x130635c84c0a0d31394a0c4f4b8d0a1a1c79642b5a0d20b3415a8f4aa0d33ddc1599068916b22d4abc9456aa17470437844fd836e072427e80cb004d25160468944a8af22d4a2b40d3803a034c90b54618cca542a863d461219e1b5486354f3869e55baa33c6652ad1033e09f80ce9b9b02146e649cd939a2752067c0cf29e5271e4e395171359465ea339196ac3713448ca55a58c9a486cb0895a4811f023c0e45615948229bc1918ab4ac231c642b4560d824205fc0db8026ac1311746ee5607839a26826ccc1d503a2262a4c4cd99275516b62d68988abd72994537849114d54ac65548ab709262af26b7ca872562288249bd0551ade24da633d20f18ce0d5aaf4d20f06ae0a6c1ad8027037206ec02f55e584f25122aefd3eb2935573e31c86490a793d5615593c51ea90c7627595468297052c18e55c7924e02caad2c01f2382486a7b0c5491ec207eaad1ce8905aa385aac8c995064e2692920d24114d111ee5498a89140e11ec5455589849602caabcc2490a794eb617393ad05d9047e08f86f88497022c1258594aa4704a418382e49ddf0bb4523457f8afe3bbc53a836114c52ec6a918bb082cf00740b35577a1621a04859557588d633baab7c5910d853706ac78dc0a13713ac37b5073a0e6426a242c485085555a638c86631b9d55961e1805eaa9b3a845e5832516e548ee6fd8f0304523b5a687d23b1a1e588a67cccf9061d3706a2e83c91b82158c18755498bb25522a85c667079d1e463c88efb9df6089ca8550fda23e43f475e4feb9c760f647f5554981a209caa2bd2db0a7909361269456aa87121cb1484888f1b48e43c64a4b94960c7c54141678036059c4a7553d82da045aa9cca812a6715bc5415531a29e3fc234ecc870e321a72a8cc1bb04e5543690b82aa869b0d340b34f0788da0bb2319d0cb1d0e08a47eb462da78a11ca28fc6330a3e18b26ddc12b1b7533ee67d8f06aa17089475d419d833a15729eed3dd146a0c6c5184ff1a2863fc4ab9550780c61d5aa7aca83064a28da2b2d1812286121c24485651fe153c633483eca9df1d2c49254dd9142083ca248211027e562aa69c5c32a65430e74186d11d0d41ce8398fe1058e40225e7cbcf1f91426e7e8909b05a2430aa68d217055153269cc81972b91391e7238a6e9b330c946cc54bd92da065c0818472978b0d941b88bc4a96f24ac155852d29fd517e5e1945f0ade2ec25d4cba917ad52c65b68363173d51061af836d176d2ec6a208bb106d22fcaa56d4eb12ba0d52a33d467179a0dc457754a187a64ca298ec5f725d24c74140548d81de0f9c03b54858c864c94643547198022f1c1b78b00a8df2f2c2b78bc8a8cf0db41b58b0e975b2eb41b38beca8bf2f0c2b79522939b27dc1b189cca8b749bc54354578192588a49cc039030e060449c545182e625925dcc36f1771513e2088d469583170c2e08ac0a89b51345ba8acd06de2e4a99fc5af267d0b068bc82c0a89b51345eb837115e151361b59614a8873d5c7f24ac59f862b147ff5441aa462bf2a1fc2992a19358e37486e31ac550f6ae8943b8eaa24c2a1bca6b092629ca92fc1b924bd36a63908da8a48714a492153aba7562912a18c2a9294a24a290bc107242d346e68d91c0a85717342b454298e9a35aaa0dc33906621d34a0bc6690d3150160ad9404a81b1634aeb540589ce35a2a01cf651faa0af482d53cda79a28e29dec93127794fe62c58404a7c32e14a9b8b7297f72fec7244f798212041c7bc82a4a62329142b9856f170d30de61b9310a7bf1cc42e081329b330c5c52a4d779b321bb46bb53dd86420c5c52453d98e861a6a9e6c32114cd40de3a49036a77b1904ae84ceba94a183a2c5c58b19d54eee6bb95d0a773076491f4917922e28da6a9cd5306614ed64928d42a75f07e48fd917097f746445fd458d8b22163466453ab863e28c29d3c3850cd224c2974c52927b917b634b92e8891f17b4247539f89da5452659c5b719654dee2698b0ea6f315cc2b88beea58b1c14962535d8e9a1a629a4c7430de50f961f28b1e9ac70e146b1533f8b6e45c27c2cf1f02da3e12422c84529fd4cee2d78cf92673211449753338e6e579a995c34d27c20aaa4b0c96115714ca68c88a8ca64f05648cd53258e321c3c34c5323a832572438f461d8e421c6c30e8d3a974f0dbc5d3531d803e56ec8978442a2e31d0c8b8531b8ae215cc599531197fe15bc5fe52f1a3da1c52908c5372861419e00b9210947b28f45224f57a0ce0b3c15b8f56a0cf419c15e8f72a5df1cd4b1f52eda88e1e2a974c6951262575a973c29506ad497e0d8818c8d4f132435347cd85761f326cac1292c71003e1ea800e8387070c6ca45a98a9216a22d8c4cb0b6114d639b8534a4171cfc92f46bb8d76482a62fc73718bd0ffe2e883fe99c7184c67149498e92252280ec61920393ef61f38b8c827704ec7de52e5803e14f238ac1fd0e294b562b2850088f7133c23d45e58e621792969c36f2ca94b2e39b9378a58303bc727400f8a86003a95ec5c12c6d497639b925ca5731cccb045075a0ea453a959c7372ad1037e01a80de97b70e745ed529f870255d294ac67328a14a2610494949ed30b3c1688f68854305741504dcf803e373a919d233246f48dc1b6836f15a53f0616882bb1f814a0653783211481391672281f1061149eea648afca4c7)))) (q (q (ReplayFast.packedGroup 6 0x2bfa500d4b909ae280231dcdbb0afe3a4411490e2812f0ccc3a385af04a6095400f950f09d622fc38c86b507c210b40d781b3193e1f5404b863b05010cce1998444acfb153c852966086670ccc16c83e115b3110c89782808d972bfc3658ad8aabb0a0419b829712a136ce5cb82a4838f0b64129858507c22c7c0dd81c1038e0d6c49893c51b654f7e2c2838322d62e5c80c53af8082048c7e24b97870a0bfc498433386660a025bfc92f1bc125be7b7896f1fc12a8e104895086670e1c2d7825304aa007c2a7844307c258dc2ec93af06662a8a497c4c509a62b42199c54f08da24bc181967d06652bd65d08b7f2aba2e5a56ccafb15e62bd49ef8ad8ad0b31d4059565dacba2812b0bc0512c2d2c7e58f8444acaf450c8979656ad0726645478a672abe2a1ab40c4cd09ae2f9a86acf0921aa1044870567f89962bdaa1dd43b0b7159f60fe81b50dce1bac49787151cc2348c33a567b8e8e4704a8750ff87c2453a7e2c01f07c23f14221416392f612ec106816284df09bc1074ebfa1fe3afa58fc3e1163d59e69ad9454a763264c4ca8361131528361c293b094131ca42154a019412280450192b7141959de1c182a2aceb058c260560d951a125c54855af81765882a81c01f27d656ba872c6e921c9476e1c191da82030404012505d902241727e1c1852c1928965148a25145905ee2778aeb02f62b9a5e2d1332276017a092c1252c792ede382886a935327146b389a9176e270a575cbc5166e0d9c5754ae795ce0d94a814bb783a2144a571cbb715c50aee7e18fe50576404ab39c7370bd128962498a24a66728a45468a0f26662acab38ca4516862b4c5ce8b8f2666270a4decb8b172226f4aaf8b74acdf1d346d55663832648048cd4fb18a2a24c42dc4dbb9f623f8231dc5b7230a598c19b863b05f636ea99cd3390dd6545ab36c475077136ee17595551b7559aea698b7cacd34844974854d2b7653fc21556678156526e05880268c771b8c374863b2c81047e0fe81b5023d040601e949b26da04041aa4bb5a4224ba45da5665a936577c07f8101130d241e4838b7496d32da45b983611595598e0fe81b5275e0ce2b30c4f1032958f60dd81b3031952e654f89a714ea557c55d4b518b822d429e8c56d0bce4f44348533d8142264c1b489a6a09b13b46ca81949eb712545054bc9892a26721a8c2fd05fe0d441a081c8976b17b49a64ba79eb641320e2c1c5176a2e9c19d836903892eae5e48c1906de2c2a560c5c10b862eac560836f16b149eea5c927aa09b0b447cbcec7043640f27adc2d11caf08a410e8e569c2358f482682bb267a3e5c1118fc296332b1c7f2476d8aca1db2563cfe10d023fa2531cf5b06be0db4531428d843a3842012cb19158e0a34012565f9f5a41141148e5aacbb283c2488a0aacaf5124107856100aa10aa5d9d3a706612c661468bb3158d2b8e58c836715c5595609480229f8b1da42154bb786e20d945db490f9186243a011c0231f89422e5cf89c3173a422c5a14c5f98be1ccc39e8c628ed3032c3b44aa38886007c1408339066e58dc1c3912f2a2a554c0958301040e07945515653865e0a02570c35f15c1424600f83830d764244af4565199de0ce2b00c7132c0159366a38e4eac97485c495493b803e065489d9133024e4e24106893aac9313145365645aa6e2e74b168b42ac871c4c2b455f78e2257da91ed23d0fa93e561e28f94ac831c54a7d563da05641347d3563b8b860472717d5170915061e7e18f97044638ba0c0c1870302072299dc3850b6e4cea8a5c097229540c6752821b206158de1409549088558d65398abd06de284aab7c01f0b6e470437953b38c324d6a64fc01f0b6e327a1a8c1c906a25342978d1490621327e379871b193d44762e18b3aa10f05b47934d1b8e36346a840d2f10425413615b82d11cee08a484a4e2d86ae0d5438781af0a35311e6238c3299ab0e0400f85b712921bcc38c871b0d6247044948cd529a215a40108e2c9fa710d46d0d54905012f369d986df0c0242025dacbb517992f067e98280977b0d7c5de4bad9b422eb41b6835f17813fce7f9953aa0071c44ab74a339466291c1b18a349b4352c45bd433d9e3e4134801911d1b42421cadb833d0f5a1fc41ba563383fa450c0da848d0e22123ab16c5c3283d58a62b785e6ac4f15bc8da561f91b22e7a80ec15b0975359e2b792ca92a7359c80e429b8536254aabcc2811fa6110aab7c7190e42348aab4c195240251527e0cfc12c6540761088d6d203a1c527d3ce432026088c7d3533d9c860aec7175269814203628d6d2cd16792d8e4de8b9317222cfc5b1873101764c2a7fec5c123592b365c98acd06d22daa7f9d2690bcd3efe79e82d320253ec67fe8fb11fe60a4c7df50e58c721b8c848c53b29f52cc63f8837695cf2cc41b38ae6a1174b3456950638d2a4ef27e0cfc1201e0adc8485009a0c6402415d933ca013422c15b9008a0c7439483182bf1fc1545e38c87210e4a348a4adc58712b53de67bc82a69fa755248a1912e9547161c2128fd294a33f8c79a816f1db11ea65288aa3156e297c3d48aaa9de751c4779434f812a0d3c12752e79bea08ac77249f593ea028459751bf864e284a499c6bf25cd163e2c791be830706240c1893292c7084438a86b703fa06d4108820f1ada1c5400d801d12c5515e112822b2015) (ReplayFast.packedGroup 6 0x344221415d91862b22064c0390666007c173810302ba0a642a78041050247ec06489b525d21d542dc8253192e588a4dac5b729f647ec104825312a1057614088ad00720ccc1738103003e0e1c2a7846d0082119c4da92e9242216e4a1d82530b0a05724dac04105ce040cb00825304aa254491091430aca1e444b7cd4714ba248c91d80a112de26a62b78a1292df42e4854847714152526898909c916b41cc3428687195e0b0c80947d5a4221d54a7f88b528a9178e26984c516550ad6696835a82c30b2416182cb1eed05761558675241e319c1e189748257289452e8d83124500e6095803907021d4c8f580ff04a609542a785b929fe24c40ae833527be2e5c18182c11f7a37dc8158a39267a27fa0aec753070247ac2a785b912621614129827501fe4844974801f06520bac33a82111f7a0f8422c83a32bd252da01cc5e3025600e404b8253056a04ac01c85e305020964129815d1f12025c2a782d90b7253fc3ea802525b606ec0b0827307464c3a3eacfc91eba40fc8518831213105762f1812b0072025c129815d056b0ad45f0415d84a605722f1c039012e0bb215ad16b004a32bc52282b5154d057690882a7054a057496d8be085430a9c15082a4807304ac23680390bc601049b645e3812e417c1298a451c5a178a01cc0970256094c14082e702061f5414a892d11ce00e49108b790e422542496c57f217d1f5604b82e702060a04129846d025648449d687d5007248844a887130e3657c428d47d584a604ac9088097275a195423682550faa336485f9635115a33ec3c88fa92aee05cc2088a068fab44dc32a851b036610b43ea9084903b3c9c77182291c0d206eabb90ac8f13432485e868121891db66848cfa8bc70094657412ba5ae04aa2ebc7370bc504ae2eb80970b6e1d1c00f825305da0b9c08182812cf65404a87812b154648e22ebc0970b6e1d1c00f825304aa3e2414083870eda417c45f967b09d606cc2eb8273041252f23b6c747148a543c21686b7195e33ec9d8876d014228e23b6cac915aa556c567448f891e346ca328d228c5b207440d8789111e036cb3989f482f7025c316817b0b5e03fc2a78597062624b44a48255072a258c160893b05f6297451285c31a8e248c3a485971f7a3354261876c92c7291427796710e7226a44388d671485252683a914f15da238249dc96f16e2524479d492d84ea025a316c33502f7025c96b817a8a0f00ec07d8eb31c720874726417b81fe05ec04b8949065218b4175417b88c2025c3a4827506520e544b1825304aa0e8c07f82eb098616bc00f854f0b2e24b40bd810720ce38bc7278a2514ba248c6a38df70b86141a496c6e71f7a42420bdc3290702165c495872102f63ef42dd8e4f14ba248c6a3876d9bee141e0508eed141d05eea32848681ff025c2a7846d008233bc07f81290242048c0ed83812c021d244a4956f04aa0cd4494893a82470b64a7f8fc481ff025c1cb825308da33bc233854f00820e0407f82d929fe16e4974921112621db4091812d066a4f7c833918102f50cf6708902a82f7393c0bd902a824733bc9d740ff812e09d41cb839504a609542368cef08ce01041c0859706261b142d795f72c0240dcab783c1024604b42aa833526da008407f80b52712102c0fe833d0a0e3f04804813b289e3c42283d67109de2dfc870433da6da0cf47e09009144a2974ab187370a0e2ad219ed67109de2dfc19e412388ce11b4afb8097072e55bc1e086f30702580481b85af072a33bc020832902463f1420595590036032c049892c87830f0424349aba14a26aa04bc333012e095482649ab89da0652148d51f1356273c1b089b4812f025c2a783a7214a0ccc12982910e9a26bca7f85b925d248449d3833100260bac12682812826546496d49af8a9e007c2d7918485230a4419c4617a4f62912148c54f0666025c8528253052111ee75880fb1c090a46aa88fd3088104ee83090d9057e3f7204bc0970a9e16e409d833305221d345d9438395ea185c4de429182760ce2126c0170082549a09dc09705b20ccc1298255003e153c2dc92e924220e8c148838305d611ec19586671fe204ec140824d1ea911ee00f825504a60ccc04b82d905220e0c17583a30a9e53fc23d4383874611b423383830e2246dca71848a8707146c1f095968523153c04b85b90aee48441e983330a0a094c2cb831305220cec32a893325b645ac8ea9141028a0a0c23983830cee5234216828104b226bcb2f823b0f7e20fc25091d2935f26bc0898d55039a280a089c9e9139229a45358113149127a65298a9b02262a924e4d53b283e1fec2e087df149e4cd454a4113817a044a4d9c9c9136627e24e4d53b283e1fec2e087df13924cd44f449af934e26541b7898a870716e4908893307064ba433a8fb08523153c04b85b90b0a4844a7f833305220bac4d7832b291a1d3414082ab070e00749da89e18afe40aa4d7c29105d60e8c04b854f29fe094c23dd5512ab90a462a780970b720b64156833304aa165c236846705ba56fc23d82ef07c210b42bf968321aa280483290dd21d60a44868463b9402408a23dc4670a9e025c2dc846d2b7e0b7416c82ad0666094c2cb8337291a1d34216851b039618ec2bf9023140226bc4f080bd08f6279ea578af093c3308458884cf183926be4f389af099e278264fd6812cfe)) (q (ReplayFast.packedGroup 6 0x7f485f8fa9053a1b2c6aa811313651f2e19980390076193431e8aa28667308c01d4309a8ae3b041138e3c85975614350412384e626044a8403b8076153412a82530b2e007c16587cb1aee4eec19985af0dd20e64945838104ea47ac0e581b108e2048c524863919f22624184896320aa500c6d78923144a29742b78f99204a379414e8adc8f9717d42da85ef07074a7c6794333859600ec129801f1aee4eec14086e90666146c0d98a49274609ca199c2cb00764eec129801f149258da165c03b0a9a007c2d682cb0e9e47ac8de81b3066616bcac2906a8667153419942cb8076190414083870076153412995d1242253fc9e1858507060b2c4a487cb274e4f7480c89371782009468793932639252601d874d154d0e0e01d854d29fe0a041c395d10b0a4844974825504a6165c00f82cb12920654553874d285210b428d93dd203206bc012896f07064272553d21115470f8498e494988d600ea165c471007717dc01d42c792920b2c16382c3201d00ee34f803a85273bd47788f1b05263c5a550c7e909112a6e5948b2c949f149485b4a498c721b8c374964089ff16bc3758cb2837b06f427f4a0ba6b218b2500d3d32a05049600f8124908b0244995466f84fe21120a3c15b028d09be02a826e878319bc1e045938baa3e521a7c593069d27e62828c5e93d3139cb0449cf815e4ee21d6c39f0759272639e92ce938f070480f490389f2240a4dec1cd249d17261cd85c8936b1ae45b341f583ea325a27fc1af09fd1de604587788f670db43d94767ac4a1d9a48ac2b7122925be2a695d28c6b1d0c31a45ab803e16aa4adc3131a0d22d62de85bf0f49206e316941520bd1fa60dc81c122950a761f2817302e23b2a14dc29d05351f5603e8d4123ee08f237cd3090325138600a8d3c891f049c090802687cb3d7484e816f1ded0c3e3a3950e86130a9c1528109240503fe3a384e12c61023e4ad808f19b103261de912e8073095406480ff007200ec04b81db0652008cb309210838f44cc89d8eeb03250326064803b025200e2064c2ed007700e406480972c5600e401d80c90a9e53fc16c80ff04aa58f458f417b83fa06d437c40c9891e00ec90892e90072094c12a80c9070247ac61481db04ea1c44387871326b65154a5182111c5605ec49c965a82f711b4899819312b60f92064c2550fd2032401c817b09da48340ee8a450326256c67d87891036104451c417b8076071c1c3825504a61fa4064848f242200e43ea945502f60b64abc417b948a454c51c8ce702f6139c89d830f061105ee45a913b061248847d490bf02f62eb245ac9390f211f5612992e9003e1f520e3c2550fd2032401d8039038e483452284ed147228fc3c484cb148d071e3f480c9091e00ec01c8597003e22d451c8a4112de230c5b78b3b038e26ea45ac25325d21f56a6681590a9e1f523f4c03900764844247905f28aa4ba400f825326b6153c696478d98ba54dc5f740c9891e00ec01c88b5019209d47c440c984aa094c90892e90b2e1fa406481dd09da44ecab4878c8fd330a4388870f275659e4a5140c98fd20324b0a896f89a2291a45ac03900764844247905f28aa094c9ad870f18523e22423c4c515610b2e7f182cb21d5123e01c8255032a13b424747d397262dd41b18b6a8f1b291489f94f714860c2439b81fd1b06285a3b6d645167659ac5bd462d8c5a05843b68aa11e691db616382c51e8118b65e785559ed23f641698f32891f153c01c82552c7a00ec199d3c329fe2c7a0e3c5c31dd90326522961529ee290c3f481d524b23bb434187050b86586c5a2403b807200ec07f8078807700e436680c9007200ec1298255038e010423684672c0257dc89d812109162544277830fa4421e420e3c03b019200e49458f8926a6417c9ac9145228e41cc8c08d4714ba13c44a48fbd217e4efc738856f05a243320bdd5372c9105763889516819300e403cc2552cc100ee01c928b050100e603c8253007600e42a780c9242216e4a7f815d01fe0e5c9ef8db3058209d42cb8313066a4a544b1415d8a9e0324a7f82d925d200ec13a803902570f9c58f92451c5503262a7807904aa094c01d8275070200e42cb87490b5e05ec1cc81cb035e06c4901801f02460324b3884ef0255032682f9073228a0f9c1f0896f1a8e289452e8923116a03244238a128193032455a412b9486534c50b4123a9ba123a03cc03900f205ec908803b06524ba41cb854f0b7253fc07f81c705d501e603c82e705da040c01c854f0082048a03cc03b073206c40d781cb0b6e16bc3a482e705da040c13a80390b2e007c23684671c5e1e34afb8079061e07f49108791144a351c52e8923025602ec2e187370e7a18b44fa8051082d032699989a080a32cbc2668c58807700e419980c900a2110c82f803b0eaa4ba4176801f04a60a04aa483870bb205743e9896c82bb417c3aa92e90a9e325a028c03b00720ccc06482ed148a0ccc657825304aa00944e39233289a1954279892f0eda0284931815c80770a0401c82530aaa110caa48051007601ba2aac5b704aa094c01c833301920bb47c485af0aaa417c83984432a9226d41f0896f2512065a4dad25b032e15922aac79105da29147c4801f19ce155485f8fa919f605cc4ff4555870e1bac3738d2304da38aa14cc4d318b50326140803901920e1c02081e50aaa) (q (ReplayFast.packedGroup 6 0xec2c4c5f7161e0e0404b858908892c3e7de837380760dcc580c5f708890dce1b985898a9a11ac232864d0bee16224f3cb0f18be2c022c4ccef007611042dc93c30b123f4c140894f8aca129c897437384aa0dca086c1bb021919d664f89e686e717dc01d894f055a007c04b854f088a0e2419481e3065e33bc3a9942d0a0a22fc2308013002e0bac12992e917c253fc7d88c9b296e19d42bb833b08ea393c81583451bee47e428387bf0f7a457c41f87f10f4e0dcc0b68cbf07b6126a65fcf3d2b6e3e42659c30304212dfe020942c929f17dc01d8097088a11b46774729929e326a2f1ccb307aa0f6c751443d95e2178c71f434d8da2147c9f9916e812302440ec827f015e09dc0ca89cf26fe497c13d833705d60bfc12b872906a614542788754812303ac1a683e101c603c44a682eb2aa6095c17e82ff039202441d18b7e869b09fc175827701d6095c07180f104f6485c19b955128ee0bf417f871f0e5207241a68353233614c429583a7002610f4594875509ca1bda21ec27f2bda10f484d89e09967440c1eb8ec6992f15c46314c8ba89241725f3c45507f51db613f876d17ce2902633c01f091d317e26b84cb160d31766d4831098b728141b78a6498b331647668f8498b33dbc784816f21c12fbe38393fe924324841d34bed97da3fec1698f3897db0b441678f7e97cf075c51a4bd185f63de20dfd11f037e3c82594c439281d2a8e7318e3f1d5638944188ec68bc70f5c7f640518bc6014254dca9b16522a8a5c4c27f14e12b8e48e94f30a012b365718acc970f37e404e8e7493831c6c4e04b6997122e1c2d18b808e371c4c38d86f08e071c0c3454aef8d6e1d1c37841bf837e40120bec17d1b0a08a411194351f4d158e3a392668a7714ec1e743c98792530c2b18352837f06fc8834ae187f630ca2c8cb6915de0dac57044b78a922d8a211d22b0d21024e2118092868310ac049c093096e0d0227fc6ed09fd0d4e04883410b220d4a5e7c6f50b221adc8cd4b0da6362c342b78b0a976b444c78e8415222923ae4759097202a0af47c94bb3a80e45f25d4c1f100ba009a5bfd4cf16fd2e6e71382291e7d0ad600f82b49733024c204430986123ea225bc4b708152e3e1368d3896ff52a480b4aefa9da2bba35dd16b0d752cde38b932e8d972dfc3658b3696ff2e4c68f8b8e96eb12e41fd4b719eae3d34a214aaf81ea2aba258c4b122d12dbeb0e8c82965b1a1ca5942bf965a0afa5b3c8c3120d18ae2a1862a96c72d8c808854720252d8e2a285430a82405259bcad709a62e7a596cb3716ce0f5c5b142bf9d7e0afc5969004857f2bc415f8e6f07b241b25b5cb7d11862e724b7cb7f12de37821a6c09106992cae5958f2696cf51e47634b639fda440c15f9070966f0f541ed8af11cd20afc7514b2d857e4222595d00b224a06fc885478d8f1a54dc5534b118ada55ea35dc6bb0a792a9e9bc946e8f1b2c44553878c962315cc2b78c1295eb007ca4c9203265a4ba429e4af19fd60f6c1ea8e348c571a043154aed9d8e389416a8e3e95bb0f541ed8e9b01f637fa564d07f07b60f5c8694ab1a8020092553c57118292a8e2668c56954340347c682bd211d25be4b784cd1731178e28285e3162d1b1e2ef86c6937f09744df410d838204343b449f785fe04d249cc939248d27cea208ba893c709744df8a6e926f24dc5f649dd986637dc20a8e5493831bc4b08950a91b304a4952465fa29e197a2d9c5b309a223624dfc1d5132926e692988b313b925b6b3b896c8ceb398433a8c8a936735545014989880a1fa221fc43f2c3d1f2e9a387cb187526063f4957292df2dfc56949638e22590a4aec72f0db125269848d30926f2f8c2658bd091b316cc2628be6887f10fc46c84c5173524be1aa940112b924b6507936714252466108856123da4b52149c2931e111c9e127919b011a32fa199c33313e224644f1433386661c9a48cc4cb13ed1f2e9a38b3709a63182365c4d109ae2b4a31dc5010ad21ae22f6d0e120ca437486890e7123240a21c3c12102f50cce26884c513e5048e70c8f7304523cd201dc03b04aa094c00f8123070209f41cb854f06660e1c1d184650bda0ca431e864d2ba24ba49e189310cea0f8455045ed824600ec13e833308d633bc1cb83870702007c5da8639003e2ed42d7854f088634ec6b18334870f0e0483143338076048c13e854f072e007c01c83330b5e36aa199c03b024609f401c832d065e153c1cb839504ea0954129921129fe16e499293df1b660e1c16083a325d208442a793c329fe165c7de8b63066633bc9c9842d0986137c6fb85ed014227fa2f6c9b7138226e4a4489be86673f149b48f4f29b60cca1c3d2e90a9e4f0c00f846708da33bc4bd846d07464ba4108854f278653fc2cb8fbd1f8a048419e833396c6422c4978c32824717dc199803b11960954199803b08e25234235819505020e1c23283a30a9a094c2cb801f2ba24ba4a7f8bb50b0a56fc2f682df115e0cdc0918303287a10b42bf863b2d050cce01d85f7012d0a6e35692d2828b139ca8a412b9e86086c70e41138e6e1cc459b403b866600ec089827504fa47ac01c854d0c9a4ba49e194ff0255044e2fb83330076095412980390502153432687cb273e0e8c238846b08ca0b9414185b92786165c00f8fbd07c210b4550892d052a4b6c14d88ad028a) (ReplayFast.packedGroup 6 0x1fbc1ba440d81ee0b4c9ed919280af08fc2098ee500ae38fc69282cd81ce0f9c026405788da08fc79e84131dca11ac206852d202634941668fed08c23ffc07b891128f623243c58057105211d4562491188d6404c2308fff0c0203dc692802d00ae11d48c0845110661e544648115055a05a415382a5271a476c9f5405787c200fc490805b00ae31bc251c0eb27a50b36235840d059a11847ff42cda00a0f5c80980f70c0204641568d85059a3f541d48061200a10f423b84511056201c4888b651f4510362098ee508d645cc23083d307c240147ff90131fda04641698fe4823303dc016847725da046211fc23f1e321054885846d1efa08fc78c841522163fdc65b846b113e443a158c5f1088908fe11f8f7d1fee119c882846d221611c488782b11d560e1607383e726864f540948384856300bc86b919f0562571211fcff7047e10348858169006a128c8878551274a119488393c907c244147558f0921e5128e16a888d09461eba206c16908d61184887910521ae1b4c2068ff6847f08fc7fb4f0981ee237423b8115098a50bc227423f847e3aac07388e791ce541211fc0350a9200fc075822527d64f4c05990b100f6022410d9049206615ec86b87d1059e41ec0fd941305f61e9c29982ab22be0cec11f4e59ab6245f265bc4612209257e3d7803505aa15620cdc19b196d1cae00f895e8e531bb472c4385870a1caa392c7250e5129260f88a48837b06ec0de48dd87ae2372738c7471ce1070639081c08197032cabf49bf8a0a26fa422c1d12c0d0ebe0848844875b0ebc1d64c47988e40aa77bc01f2bd127260ea89c89de3160c9ef416383e2058a776c03d1f853bae0f896329d9b255cb3446f9803e1be24d5d17313553b2e1c296649d6355bc37b4ea3a8ae3e8274dc43900751f4e4f987d28dc31b846db4e7783c239d626f956a9ce31ad4a7c4e6f834a49b2734c37d0e5e19643864e5f8e6e1cc460d43e5839a073c4ca429d853a0f94780816d1ec538467088a77007601e413d80ef0b6e16bc129801f230a0ce419b90411bf210e487f8d4723a538a66fc902a9c2329dc01d827701de237c21c8e2b0f2253746a34d5ba79a30c46ad91fc870309f413d884704f60e042a78445161e2e0467783a7002e429423584eb058253fc7088fb09abb37048a7486d81ba46844364c498c8a1a7a5ebc1d5257634f25e9cbd30e7e1cd461c4bd397a61cc45eb4c4599fe45d46ae4c0ba35e57323f2c4a5081e1f92603cc0717ee168c6054c4381ce4b7a60bcc171c520f9c0778c171c523d047c8821d2c2e3d1a610c4132411305e7c882291e8128ce1568338941b22fc0f180968eb7011c3ad8b60836b43d475883d9222101c603884d709a22c22038d37b182d01661e295d8809f298c519404d80e24f54026804f18dd01560fe81b527a6015402c8c6e921f454c0fa945c908f47ac222461d8c3a10aa29cc53909a2211a38bcd4712b2243a1c2c471070230841c28a0d06850e1638b87250d320e141c0833705cd30860cd834280df4f4c0374c1fa18e428c84e86d1214130760688280926f16cc49b48d383a60e2c3ff878701b602f461088d3183e132c62148d391a6131c60e4c21984231142628c489cb3007c37386eb1cb21c54a7d85b70b5e35cc13f843104ee1c5483b94a51e1539666b980ef1c5535ce2db85af04f6007c3758d2d1b564cec19b491d8cce3104aec4351923a0d426aec0331ab919767dd9170806301f401880f502da19746b947b98af61ee48ce4e4d8c5a2912717cd290c59257e4af920294b329841938a589c5b308c9ee4cb38e321c4438a8cb29c231c4417f896c87d70fac93891c324b937e65038a5b06c2299a6f0c277007536ce39c849700d651626d7c23504ad359e8fa8fbb2769358e74f82252151355680184869a833ebca468e5f04524122666d0951f8e52341148e7698cf19a49ec472b923e013400981bd030a1caa59bd2751da51fbe8af87ee8ef303dc8bd476d8916072e00f86e124bd01e600f86cd0396165c2db85af18ce00ec0ec80af04f6051c03c846d08e2119cafb913b240254548c2848b1f7a0ce413b8f89166e41cc3b6407980f2072eaa58d630aa245cc1f08d672a9615446b18465228e3554235937d25f2122c8b986410c9a1b341f381cb0ef21d2459b83390f212cde6a384ef067242fc184895914de0d7c52f4959898a25649df41cb9ac6552c2a8917307ce359c6aa846b18ea11949be92f9091619043268639166e339c0578099003e1b342158d41163e09f439195cf0ad23e2419c81fd199a53440e587911246289405d80db0efe054c8e4925314d1333619c8f890f22351c2778309199a103c7af9057057a3f326bbc2cf09dd359e6b1825125f9358eb308d5588e2552a6a0d12f2c8d34f64f180da84bb09741c9491384a2244a69cc711297d319e626967c8ed304843b441578326055c63341c7803e071a242ce751cce1b4c73b41c1838212125abc5c10b862d5a698ce710d0e1a148094d2d86722c5ea0b833080a3014458b435186a23de25b2c52d0a522d9268fc19727324d1268dc9251cb1343e3ae930708812c465888ed29a130fac9384d07a83e1ffc3c388252846036a67cc12906690b6ea9782da99e72a340eb8a6699cf1c4c7cf4cd5a29a036264fc4e324c1157e26f84550abe146c38c9474961f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x632785c03528413c260e99560879706dc1e54365935a0d944dd4d318a021ad469846f58e7622ac37a4eed8d664bd22b4d2f90ad202ca772cf5b14093b4679583db1e45368677083db1dc9211e2fb844104a636841a1c27d108d0b361a182cc8bfb0d0c2fe40b3868602ca767c3432a193b0e1a194728cbb0d0c32e4945868625126aac3431aa9359e1a18d6686e70d0c1b9453b868614ea1a8c34306a12b8e1a18ae29cc30d0ca064b8f86862e3a49cc343127102b61a180ac8c770d0c31d408f8686023a48cc34312311c9e1a187269cb30d0cae34e1986863bb26f5c34321c9373e1a18fb09b8f0d0c99c4181868606026d1c3432c9535ee1a1933e9adb0d0c83141838686060a637c34318dd13f61a184fc9ac30d0ca684d4b868652f20b3c34302cd350e1a192168b1b0d0c2c6458b8686162a69ac343277934c61a193f899d70d0c6754d2586864ed2691c3431a45341e1a18e6099eb0d0c69a4ce38686350a664c343199133061a18d6c930f0d0c4c341b7868606da471c34311c524c61a1893092570d0c4954929868624a2493c343124d183e1a1860e996f0d0c6b0472386861c8a281c3430a0514061a1850083930d0c0e44ca58076095a648d34f08aa478a5ffc2830c3e043c17540d3868650c401080d297ef0d0c4a2824e97df074c2e080bd1a0e3b4a5dac27f00752ece9e3856d17dd2ea60e78a66862b28e418a8a4c96cb0774276921d25f6526c0ca46e1891a121c23084670dc12d7eb068a76966715340f88613194a14f437186e90e292afe55f8b3a94131c7c5044adfa6122b7a562c04b1665048e7b9812315ca3dd41f393c90aa2305c5628f6b1ede0f543408b5f08c23db4007847717fe57645fb4b5f982e2b947ba8f71163b1bdc3688a84958b4b7c7b98f3501de2b12572cf731e6a3ef4562c2291c310b163239534855f0b0c15782c51e612a8e523836f13fd27e66988fb91fa1272e1a1803f2b8d26ce12b80eb050124866de8ba8922b076c19843439a960d0a488ca0526e2283a481c60101ee232623b88c887cb0f944d9436586ca272a464d3d716bd231e39f9166918b3b0c89283db22351e3e3c78f751da205cc7c6487f873e03dc9cd47ef94ee01ac4cc475988261d62287c4930a1d1f6e20991a481234f8c04847d7805a24423acc57900fe1d6497b87d68f1f1e3c0b8816d1e511e3e787816f21d11dce3b9817102de3c323b9d08721cd1dc63f4848d2b161c646e7476f81ee2eca381cb1d06c62b921a6c54706991bee4fc85108deb073c9f7467d8da6151c43f465b8daa3e322fec3011ad9106e3208b6e87df51ac3e243b189e65874320872919050e76442837ba3921f6c6bd43758e6e593a11fc6fb0e05046685282ec816714f48e089310de901be43788c480af0bec671404d9dca01140268ecf08e23cb402b82d11e19015e0d38f151e42015c2388f2d0a9211b42338f271e3a1b443009545112a227441487b108a200140fd405788ee119c78e404d806a01140d38f150a92165c0268f2d05aa22343d387ad0f562014437887b12be3c742308f271e421b44463851f0a4614842ff85fd0cfa16940d38f151982330c8b285c100ae52347044057808e0f5c1db404d88d615442328f27176a4f2479080f708ee382446e84c509a6113ca178114808b08fc209804d008a015c037846d1d9d01be037846b1e5901be446895f08c23c72036c0e700dd013602280570a9208fc2bc839d009a11ac2368461182e445c235806d1d8e089486680b322e60f4c1f0910302320b3c87740b381d614a4036846b1d8e086c128903d20a643bc02a9413122a3332036c46b1bd60b32026c04500ae0ec403683e708c2227c0738dc7009901b6075823f00ae01141ce83b107de1dbc44687ab10f61eb4437846d007e11ac2bc87710da62314ac985210bfe17f416a888d0f5a21bc28f867d0d0a1fc43d787730f261e9c40280350cb6045c0b480b301120dd40368c93192257d455143759b4a368c562904680db0f5c03683b9076e106c937890306f60dd23b8c46121bd1dbe44f805687df0ec402b804507c211841f784a7113e3acc10d903487df01141f0846122e614b41d8803f00ae08fc8c0889f1d6603ac16a888d0f4e1ebc8af87931192045c07980f502d2420c05982ab01120cec8f8904a8763015c022846d19ea11847c082cd1c4a0ec48ef8f72876318043d6886f118a3dca1cec045073a11b47c3439d808a11ac890839d08c244421cec057047e39641f7860101ee0b5401a81e9073a223482187a70aa620a43ab8451008611d41d890fb07c20f3a022c23f081e446411f840f00ae104c7938549008a11c489383851d821e3c8ef82d10da61eb4437954508ce444a022c057047e103c7c5803508263c9c02291270aa24e9423293c907a60f848898ec1220203dc23b8119008e511c15694e705921dbc3c58613218a01b408a8c3301aa05a49f59408808b187c239823f081e3e2c2098f27008a0f9c0738076808b08fc2078057006a24842a482d5122242347608771008a011c81c910123a23a8a3b8c23f081e015c2a484131e4e0b54760803512422444846810b0c363a8ca2b8c3304360bec8e882ab220209443c7833b07ae41443f78771035a20c2562d5f51061248611f840f0da6439a02bc057047e103c805491181ea180c98c47efa3e2) (ReplayFast.packedGroup 6 0x2946888d9305aa280428f8169109e226a1fcc1ab01fe326427b84f51bce33dc6ea8ddf0da202946dc81a71b4a0ed464980e71402349c1c2c169164e2232166c1ab01fe326416683851bce33dc6e4840d1b190e164af8c99074a20dc41495b507f90b360d58473070a0b346424385993256d44148895059a32640d580ff192a31ac8c98c7a83570e1407f8c9903560fe424d8de71a4e56d441987b123be363224dc38503560fe464c860109ee13e424d84d90eea366a26cc44707b61c2224dc0ff1932069c23695b5105620e41d28db11ba202946ec43a589f213d41d243f99932180407f8c931912325434095b5105222542368c3519190fd627d84f92b2906ae1c28467190a0ff46e441a1881e0fd2052c40f1091014e0d080531932118423380a5199633c44bc88510f6256dc09140a59932014c05281a108c2119c24d83f91ba2069c0d58d9e87f3014c07f8c9909f21b4420a897910a221343d8887d111a1d841fc8d02893734546da8ce512f22c6c44643a58d020f6c24c41a1814a014c64c81a11b5a56d4419882d0f62212c4bc8db508da33944468d148343014c24d8c9909f213d40d3854703421d7420083a5184a105426c8d9f193206ac6e844d989f213d427384e509b10e963ae83ff2bb21c0424484870b0606e438c84bd08da33b447d8d55074a25d2380cd971b92149c6df41a1834e06842d3d3650e22157a0d0c0ff1ce2126c02984fb09f2068454a41ab8a4e377a0d0c4f9086610d460385a70342277c4f785a313d9068638581a103561c0427c875925fe309a3acc0a1164a168c59145a789c607746ee870f0a35151e27d84f7152e151c21984350e1613dc0d081ab0e022ab44cf92ff14f9160eada88330f62223468e8d110a4e349a2a3c4f709ea2aaa26ccc531642168c05089ea87f30fe4a0c8e7108aa30aa052cc99014a014a1fcc4f709f213d46168c24814b13ec1fc881522ba56d48b08879107a205c3d8877d082615e42a3870b034206ac38084f909ea1364236876f111a029492491550b4e33b431392ff0931136620984fb07f2205442684d922ba56d46e1846719e21d646c5453d80fe13ec27b853c80a703fc0298dd88a7b1044acd853c80a703fc64c80531b4e379c293c4f909ea0f542c143b589f613e427a83d7008e149c1da405381fe20ec0298c94907703fc41d8de68937126c07f83e71bce325441dc2291a55126e1e98c9909f213d41f083e712e61c2424d8681093220dc41d880510964f3c4bc885e893713ec27c8da51926011c1da8809107a126a4bcc41509b11c2627d84f912f2202457287091b492b9627c84f50d024f3c24c95bd1b2d25e627c84f522ba20f4ada84990d0237224b9cdd51912257e1148d1c90bf11846cf449b9baa13e427a849a8edf118468c4709876a011c64945838d0225cc9e7453d89ee13d4208959e89b713dc27a8c81191a104426d43fd845234620aec15d26c903fe29e803b04aa326407f84f70a9e0e9c852846100520ff42c18d0d19963464169876e8b07160c572889f1b11160e16895b70f4e1ebc41487932b6a54f467443fdab7232ac64e8cb512be217a07fc2530076095464c80ff0a9e0e9c852802907fa329cadc8cab0b0632c21fec7091a0634346908d1507fa45d4af1470999321c2464c84f709ea25e42088d8710be1b540b98b278f5e213e42784dc92f332645938d8719ca217c5f6817312f12c9e27d84f700fe0fdc40b877d0f62578c4468ae481ff00ec07f4b1b8f62214207fc54f074e005466c85f7088a03fc16c47099b6a35946c585839a5e217a29ecd591a1609ec129827f0a9e0e9c85280f101c6004c29e84610b0635cc5f092e9242253fc2c987090662506c8c0875d079e57b2384c4fb09ee13e4752932d139e19540dc84f31aae10d461e459384fe0ce419b82eb05fe2e5c6e787548b0709fc176862d0d3e4c447c48d808a7b326412a80f10a9e4294685827704f6094c06a84f5244e14f41768ca9250255ac7c4453d84fe165c38584fb09f20c4c29e84350b062c6c61f8e5117b1160e2a783a7002609fc990807525d20cdc1e6914e8a7b0c4c2a783a70026429400f827f0b2e1d7429e85310b0657b41e7859308aa25ea2c9c70b09ee13d462b8b271ca22f8a29ec54f04fe165c27b84f909ea2f84b0095ed289214f43a193492b021ad4625453d8626007c13f870909f213d419c8337287e14f42c98c4f180a314453d93d09a17326412a801f04f6094c13f80d509ea161c2a782d91ab2069c1d390a5002a336407f86b509ca4d243798f0519520ce4636833712c650fc29e4ca99abe342c6548d711afa01f42a582d128a1356627d84f5087210c454c4d2fa31a0ff264ccd2f193208a46f64c99993203bc64c8ded07ce585c10e8d589d4b0bac176832b1d9d2fde218803a87df0fbc45947eba7ba1fac7c447ed862630c4a7891fc858b0f9c03b80ad81de02b413d93dd115a0c4c16240ad84f63adc7c4866904ee01e475280af03b20c4c07187ed1e1e076413f80ad294606e40ac8d3317ee358490882569e1f02bc03c827703b209fc29892e904ae598c2368f0e9d6f02bc1898ea51d6e3c8ca918f1c9e47076405793609e3b06e40ac830d28963c6623581949d6f04a4aa94d4180fa01fc6a04ea5862638aa70fcea51d6e3ad470f8e030eb23a3a787c251264e)) (q (ReplayFast.packedGroup 6 0x3a542fd8313205a3e2419391e5115a38aca5a826b04da082444488a50a6a3b1c17682e727ea1b54182857f03023b0229ac6770bba187c2a6853514d6243ca408755273e15fa2fdc0d5007601dc74285a7961e0ce22c1c3430cee035401d859700d640b453281d30a0754ec3fe888b2c510d0e14f85dd0cee035401d856f068601ac22292110ea6078c8de854f17c22c3c8528931066a194451b82ff1b090d0e14f80d5007601dc33b856f01aa177412a8e0904a6398c03e8e951c7e00ec1a18b0f0a9e0e5c5f08335214a15dc5cb8e250fa239ca14fc0d5007601dc2ee85970ade1cdc36280790b6e140c14f828104aa0e2471f8e091d2a00cc85292251c4a0b3c1bb87f30fe21e4c3d6811b111a03dc76384651d65140e03c867701aa00ec2cb856f0a0601ac50285e71122200413a902d118e2992281c07901aa00ec03b85dd0cee15bc12a82751c12140c74283271ab602845014503a2b2025a14fc0d500d61fbc50295e7143d060e0ea81cd141d041e29c87a881e73354438405b8e96041c13e8183162e060c13e82510be2041c02d874b04fe19043078cc9274a10bc21b858f0a060c4c04c846508e211ac1f3901d053e03cc811429f866231d49be801f053e007402f9409299a013a2a3c7d30a8e2eb214fc0b12cce4c2435e82fb053e2eb43e98c330a8f10fc2d984c509a22ef2281c01f27a64fac473803f08ca11ac81383fb204600946199409125d092e21b93a48307060c217869f07da19948fa85f104aa09fc00f803f08ca11ac1d095d70a0656241258527a39a24f20c1d3a50d3d041e323869f0a8e149c3a5864704aa09e4197948d06560c4c02d94850d324c941288cb305d6041c01f8ef6820f5114261874b2b0209e413f801f013224ac00e93eb020e2d946378183016a10bc727902b2bd6230c4e68f090abf1cd455b45478a4e191c195854705d64c94239825126b64f122a3c74b04fe4f4c9f586472b02007c34c932508e6198c01f8239097e117a293c25504f20cbca46832b04fe04a416e93d3254a083ca00948513c1140e1f6825128cd11be34d8c7307a319a483b412d8e763c2202dc27f0a4e00f402d842f08de4f4c9f583d12c0a0fb4171812c88df149c0dbc18502fe06dc00f80ab091d016e3a5827f0a4e016c00f869907da0b8c23795df030a05fc9c881b70eba10a4281966680b7007c332852100b64f4a293c74b04fe17c41f093a504a21a7c34c9325282e148400e93d304fa149c9ad892b05d514f69948e4e8a4f1d2c58b45218e32199c29d44fd998e3c541eb8e0889f709f419844f9a9ba38aa27bca91092a2a2227acec91e7e104c79c44dda396401a26dcbc9134913663d68523231d126e00a801b004225143958d2889331904434444d8e8e4b62206c411082a3ab21fed0bb21563a1c46e8f6687f31c54109414b9386052c5a143f584b2229c8fd43bb81ee3c2a1dad43714dd002e0058e68874b002c363438580161e6a1a4c00b22c90686005870c81ff002c43340f38666234c49b40a58452385a029c3510581002e029855101fe002c05280f31b3503fe0d0800b014a014c07f855122e60f4c23283a481ff029407f80528343002c05280530342338407fc55101e70f848b940e7803e386202dc05b003a00f40bf818509f9002e00580530aa245cc052400b87ce014c00584651b7e0ed4642400b814a014c223800b0aa211c48b98ced27920f4c1c28c888017002c4158807014a014c2a8917327920f4c07f400b89f613dc27c959d01ce113c226800b01e614842fd83bb101220f41a483d5034233da1a4c05309f213d424c81a119ae154467b93c90d0e31ac66e82df2812088c66842cd8bf214020d5c55f0e220b3206fc54d0dd217cc2dc40a580a615440d583d308e2029427b8465278211ac1a483f519ee349c6e480df1b190fd6029847107b60f546358c7d034e136a1a4c0530aa20f4c23593c108e233b46448dd11baa14f41ec8db1034e366a166c70f192106ae0d0805308d606540298551014a4f240d583e1059a11ac232834918d631f464295a701fd0d261a483851b360e96ad58d96870b0fd41da88092b5a36fa1a4c0530aa213dc27c84f519da338467b8cf119d20fd43ba8349101217ec66b883d109a08ac24c84dd19ba19dc36282df0ca10b36029846b014a014c23282cc8357014c2a8846b074e119400c81ab059b0b34678817302450d2627d84f701fa4fdc1a4882d19c2204c0d38ce508225682166c16f1ba256ac6e141ab80a611ac2a884fb09ee13e427a8b0316122c1458385a7078a069c4bd41a188e2014a07fd3cf07ea324a052c053014a11c464e40e78c1603f49f440a580a611942a88cb519724f2463295ab07b6330a029c05301ce03fc6628c99034232d42308cb9197a029465881a7195a149c66141a180a6039c0d08c9d193256cc65041a180a603fc0738cc51932119c65a860108da56d465c8cbd10521b4444a862b1985039e0d580ff193213dc27a82cd08c20fe40d08ced1bb2374405286d11b62257c64480e714020e1468e41a1859a11841fc83fd19320e9441b916101fe08a420681a71a2a34ac0d08d20881b326411485271a210ff664c82cd08c20fe42938681035610341fe8ce0881b0b3423080ff1932069c6218c8d1902029464a43fd81fe326427b84f518fa367c6d380e70da2) (q (ReplayFast.packedGroup 6 0x10640028da11dc20a7c76d842107c23b745bf846d1dce3b8c207800288a7119c3f54451a91a1fac20c83f71c12001470284671c06114c6ff8cc700124f2c2284453883210841f08e0116fe11b47058e07081e114a1fbc7eb08325234002802b0066390c71f83f707a60f8471d8e35001220248ae845108ce38e2228c60108ee11421fbd48d0fd6106401580331c8611b471e8b7f1c821b4420a8467264a38ec71c86ef07ee38dc0d3843d1801114e7068e011c0e380c1fbc6010007001400184a508a6456c1fb45d1a88a17442ea95d68fd7523489647d383a60e2c3ff87872316200c5a047a98b9653ba3cdc1d30e691df645683131c591dd6a2e89210d251dbe53d80ec8ec305cc50346b98d7237ba39ac735117a53923acc93117c11ca6a4585a325951c56a46902a8ddb105450346e785da32bc34f8e4c8567048c82a82c905663eda35dc335066e09ec58746a9832a488c50344ff84ea093c65244278bce468493443d983be00e400f86ed07b24cec01c81df003e13fc456403980721ca427580ed007201e40ef84271c22007c27f85b70b5e1bb47238a7b1222371c4bf836b195e47bc60a4039803e13fc35486e70dda00e2354c6e70dda486a2aad4cb2c1e2be2213c5b70b5e1aa41e9801f0dda03b421384611f7a11b408c8d5509d62b242aa84ee884f16dc2d7801f0dd61b9c275875d084e348c53d46a9803e13fa32ec9c92705176e38887190e424d6c49440ed8bb63a0407693c88bdb03d495645db80c21e422c9c5f7004506368e681dd2bb6473c0c6458394ce2a3c4cc951b150d15365338a93119e2a2a25fca6715261aa454541ab89be06aa259c743050d12465548491156d126639d873518c512367728a1281cb039447144698972377411c43d99f12319c9ee429b808a4492149c2a327660a9a070c0e1010a5a12029c2ad00a618b20afd0f7222a0f6475a413b8276279c26784cd180104ee5fc8c5f18210416a248c3281530b3c1688c1680a3354c19c40238152041461181050b0602a401d805125d2255c908825301de008c74d813b0d3e1534ae895bb06120fec36595bf0caa259c2348025228a06e43f59054827700ec91384710d3d04162c180a90076014490880ef00463a6c2cb8105277609546f080f102765754ab4815b20be10fc184413b9f1254b409d90731036228414d413b948a1b2c3c441058b0602a4028803b04a603bc0118e9b061242fc09d857f0caa0fea054c03b04f600ec028854f04ee4f0c5f092e912ae094c07780231d3602a43aa810508e24eec232922705be56fc35d83fb0afe408a082c9310b0a0f8401d825301de3a6c6968337196604ec4998b9729820bac1d18467097e0fec2bf85ec815300ec07780510a9e53fc5f08585199209dc9e192e912ae484412980231d3602a46ce832b020a2b8409dc0af2a290416adf896702be236c23382ea815300ec07780510a9e53fc5f08585199209dc1f093c306264ba44ab825317ee008c74d8597066202a417d821306ae041409d891f05821b2a09dc0af251a10fc2a38f11027610446798a67185e49e4b1d8b50820b408c7e08025175a4a345b340a9807603bc74d94c101520e8c25f8ae080a312cc01d80510c9a1262028c4b307460f84189803b1d3601e413d952d0b5e16dc1e98e1104a603bc5fb80230b2e095400f95f7091a461413b833905363ae402891d30526119c91e810485270ce42398c6d05d6258ca4a4105855a094c06a82dd08ce0a4c6dd84111a8205cc4b2854b2211014619c82ad066e5804afb801f1d621bcc6518d310a661ad417d8c6d020a0a4c54d805108222efa259c4b3003e16bc01d85b704a603bc5fb80231d360f841d1865d0b2657dc12a85db091b123420189888bb718b417684ef0f21164e5248e2a8967007c01d8e9b00f209eca9685af0b6e0f4c70880ef17ee008c2cb83e108e2119c34f8d55247a3784a138791144a0ed452e85c30612507c4ac8f04853728941da962d14b9008e235803b1d36008c0778431053609eca9682530986165c6f0859309e6195425990be8b271ca401d44b3a9aa2f0c560903b0d3e517a14dc023007603bc74d854f07c211b4394846b074611842798be112ae4ba49e19675255e13042598f4f018a06bc0dc805f04f654b406292110626130c2cb85931d4a0cc4154820705822dac2ed8b6d16f62b4c14d8b9e8bb7230c88e886a8047176c0118cde8bb711ac74d8023007601e413d843104ee02bc0ec84c308da273c0c6862d05da056c5228f89120e32bc46194b0804700ec218854f00f211b45f0802308d609ec2c9402380f22f842c2921104ee176c23681d9015e48fc18984c31d36165c664827b00460cacb1e818d1ac2056c160890716d6230ca58963b1685008e05781d900460cc232dc1230da6196a0b3c16704291c36660815b12311c2e52185a3148d1c260ea886c8e03091414046d59fae3f342098ed68d8f1af4a468e888d7b43341148fd8814b3ccc7b2948d01491a6e0ca8a068c1f076c99b460b9592474a2fdc1ff11661c1c17c41618bf60584ad145fb9c62372c707458384f600ea29ac27704710d0e00f863d0c9e48b20abc7410e6648ba054c1d925f6007c054815703290c166a6925b16bd00e6187803908890a7e2ab88c8830315bc33b85dd01aa165c01d8077053e0d0c2c1828104aa) (ReplayFast.packedGroup 6 0x351c51088a10f8629321c0d1eb03f2077c1c08a91063611121c0c1f903be26643a4928b140e2a340e88a8f0e7a06041438a8b18ee4b3c13a8a20819307e4547831b152226640c0856f0e9201e450388a30e6e0c4c14386f10dee2a2c35284c309d62a3473286a7162a4fec2e183e9150e2a240648a20863719041e98e1116dd07e613e87ed14ce0a1454681f92a6d081647f853908aa0f041d0838083f30a14546831b03f2351c53391a30fee47243ff88250f0e09fc4cc88ff176a10bc5439385013209e451082051ade4bac11a83a907d2523c1d183a10ee107e62d588ff06360a145468a6723461ffc42e81f90b962a243a588250ff61f7c1cf84c326c614e422d83c5264a505c42989e9251a29341d183a107d248549c0842f03fa2a1c4a892eb14410f1647f831b0b961d2c1428a8d14ce468c3fb91c90ffe209413f89990c8a00ec2178a8704f228841028d6f2b0e494c9758235075229340fe83e91b5218ea1cfc7ff10ba299c1428a8d0e8209fc4cc81d30a2107e618d8a67050a2a343a0827f1332074c47f83e303f20e7c28841f98cce0f8c3a5961d03f218fc9168500873f23fc29c864508aa0f041c0431b84fe1fbc13f8999050a2a3453b8a670e8223fc014831325c254dc461963f15224644543874b2b02199c322846529fa01641c0428584fe266453381d306362a4461893ef0ffe1e1c142431b84fe2664533843714ee10cc543839f0cce19a45448a4d07560c6a1cfc27f08662a1c21b839f14ce266405e87ef2b860f145498fb314710f1605e81d32316570c3c28a930ffa1b341c5836b140d0e7e1898391a85247f21c0c5390d724d8a142c43714ee0a142198a8686e701dc3f78e84840b266451088f3150d051e46e8ef880530dcc13f8029086e01da014c373086e10cc7158029074e14a429f852b0aa209f413c8213003610240a3827f0bba037c03387ef186239f47428e311d0e39ec74491a50aae07a410288811cfe1ec4233888d014900a61b984371c5610cc13f85dd01be019c00980150052010413e8279042614c420487ef186239f40528e311d0e15e47b082cf217d0dce13e80df186203b46a38b5f07ce09e427c414784fe579496f8e2a81bf051c1f380df0d3e119423591f501d611a446f8c2314722a4c18490bf0a720db45468cef14cd037e611837328521a7c238846b272233bc06f437386e609ec0a3869f08e20f9c611846b279a0294184923b02de1a6a1b9c14707ce47d400f83730e961ea413c90771c550dce221801f028e0f841f38c230d3e119423588df08e215448fa8373279a0294184923b02de281c6ee8f9c86e7237c3a781950596281c1ff936f06110c565e98cf3151e2a34549899914ce28841b687cf072109361fa954e82bb0ab44b6947c828f1a7c2a8847108ca191c9d283a708d6005400c814702ba1d3c3508667265206543f9415d8d3e190430f91f502ba1c449e680ed2652355c6488947140e51342a6415d9f7647d435089250cce0c5499480ec828f1a7c2358471274a191c9c994292aea037e0ae8a0680cf153c0338e9b22e6429406f9393140e051c34f9429184611acaba815d862a0a720a3c06701be1d342a78e9b074e004c8b98fbd028e09ec1c0957519de1fbc34c86ef08c211ec64d850709f9051e189806701be1d342a78e9b27260e9c00c80170026165c2fb82531ada505cac08dab0d32025c19885370b5e326c06a82771cee093422f833b028e2f1c5fe94712c762d2a0a3c54f00ce3a6c1d3801901be1d346d5857700261bbc9c98a0722e63ef4852912d0c16393c27e8add02da26147a440df80ce3a6c2a789ab02ba051c2fb8253074e004c7de80df06722f84974858904ee1aec10989331c5105760a385f704a6153c0338e9b074e004c7de827b072a0e5c6778373135622fc6e785b91de2326c566902a828f153c0338e9b0bee42948b98c37135647ac5038c31014a3c0c0b6909e81bf13ac2b18cef06e60ce2033c5930a9e45cc1d38013002a00640a3861f08d6119403387110e261ba42f980df25d20b6422295bf2bde0f3c13d848b0eaa251c3238a07289a4f342a64067828e11942a783a70052004c85291731f7a2c043ae827f04a6031c03386411a6a1484766406784fe03545af8c37209e3aec7c38f21222209ec1cf80f7186225c40338e48828f1d7420c854f22e617dc22280d504a6051c0d3815d078a56045af8c37209e40148838c451e410f162fb84450a9e051c38883c516be09dc7de90a528921d0c387815d034e45cc29e846109161db40dc907c8a7b065464886a907f62fa21e2c75d028e05741e2854f074e004c2fb84451f7a09dc1098e4e82bb051c7de84a70a79051e2fb84450a9e0e9c00c80150eba42948b986ff0e2657b42c3840b05b205740a386eb1c2252843f9cc59140d1bfe3ae85f7088a153c1d38019002a42947de827b0dfe1a7c5af87908dff153c696866f2bda161c20582d91b5613946368ca28ddf148434c4665804202244a845d58c9a04a4175431b817a01ac18d8285271e1dfc37f881e811f023c252d41904ad114e2d187311b0511462d18d8287ef12ec25c81b9230d0c5618a8a6686bb0d746c8840a86af30c4a6f91fc849309241ab40058cca50aa001c7eb08e252341fb80031dd200bc706400387ee1fac228802f08a63b7c3009157005e)))) (q (q (ReplayFast.packedGroup 6 0x299c5468a8f01922a4c39888fd06da49cc9d4956723561ffc3fc87fd01721c142df85bd0f0e220c44580d90db6179c1ed86290c4629dc2e4803b07c208a47f7401184f6002c54680c9152607e45478999002209d451089c90cba4d2c9258a072b062d7c1028d46802300440058a8d133207540fc80c915262a3c13a8a21139219749a593872496281c54584c329921b04a318def1a8d004652d80c91526002c5468a3903f2514c50381db06ce26640ea8a8f0e6209d451092cf270e492c54584c302b6596c0c888e3070e40aa005c00b062647ac0648a9301be281c533928f0ff2220c3fb91c906de00444cc811100160c4c0fc8a8f0e620d5c30f879b0dba2a2c356809b14b50046008843914ed04460088a77026210e408889988263130c6778c31001504460648a9301be281c0088a77098633bc533928f0ffe20942678a8b00160c4c0fc8a8f11fe1d34624842d2ad60b2c54381af0a6249c41f489668197187c39880ca813707e454786551be2077a005c00b002210b453b400b81922a4c06f8a070016299c94787f723920dbc0088a77087226640fc8a8f0e622a1c2c185c12c7e49bc04c822313721c5465282671441002e06f8a07002229dc0058439114626640fc8a8f01922a4c39888fd120210b46778a870986170405e889314720dc48f5832d04ea293451091b30f2e37943e287c92392044403487df104a46ec44294a71a26026c3ad915080172a4406f8a07002229dc0648a9303f22a3c47e8439085a26644518a870b8202f408b8a6719de130c26f8a8b0d56053441083f307e2494492e8069111e221c44587f5104a220c00584a9083e4acc52683a9229e2a2422483ac822f170464740df802229dc0fc8a8f2c56299c9c98439085a2a4461889992ab62a1a065c28f0749027e0648a9306c60dbc52d8a0702b20a5446040658afa06644aa4011860a0194618806500220c141c840658022037c08b4011860a299c17a899903f22a3c1898ed30ffa222c08b8065002252d2032c30514ce03245499393140e0dbc0fc8a8f0e0e15c47104011860a0c4c08b9393140e0bd40fc8a8f013e28e42b8830514ce0c4c17a899903f22a3c76987fb0f6a0f4c3f7823303ee0c1453382f5133207e45478d3f150e032454981172726281c1b781d305b628840688e210b7e16ec382859f0b321cc4032874d0cee3b4c3fb87e70ffe1e743fd87df101e200428288fd12024e3c59b80b7002221043d1862307be0f7470d854d093a0ea423b84c3019610ac306956b05060a2c0d78a5b04820d72008c0c9152623f448087c10022471c0988111258e29342678a5b0cd242d4545406580ca02e49c7409f94ce0324549836f0cee26640fc8a8f06263b4c3fd87df0f6a074c1e987310c8e0caca4687ef149a15c49c78969166e08cc0d481fd013e0bdc36f902e822f0bd44cc81f9151e0c145338ed30ffa222c3ff879d0ff622940648a930e6223f44808a910ada2c44aa085e709ee1c1c2df85bd0b2e167c0d5868b23722a2c31086d30da228e43d287a10f16045c25f951d02ee027c2ac4117940e045c27681290cb50c163a983052182281a182c2f51332228c0fc8a8f01922a4c39882752ae2288217ac2f504f6299a17ac1f9151e10d454385c1071208c417a8a0727262a44aa08891100230c41c642f584620de41c481f9151e10d454385c101922a4c3988ba9251e38843fb856d15221d3473b92671516130c355873501fe187c147c6530d3108c60648a9306da0d8c1b78a3914b6281c09489ce8193032453381f9151e08c45488c310ade0a3c30f864d06e601e45468cf3140e0bd434786f5150e19641828a4c851f0a3c06482311862299c37b84c30636230c546431b86360a3c37b84c3019208c461881f9151e299c39f86cd1ce22bbc5038a8b14b637e4463838f0fee043c3f3919905d50c6e0fc8a8f04622a440648a67063629dc1b98a8d05ea2a1c2188373151a0324118828f14ce07e45478c3100f2281c46387ff10ba28e41b5873f133254dc9028c771a8e130c545921f0d5d0dce18d8a77019208c461881f9151e2a442b78a6708722664216945a863703240fc8a8f046230c419c8079140e2ea4548856f07a62ecc546932106e50a3e0648a6703f22a3c1188c3100f2281c46387fd11162a442cb96288463019c32080c904624f3451c81f9151e0c6c53b85710e86299c39f8c830dee0a1c35b84c31516296c1af8e5d0ffe1fdc3fe87f50fce222c98192992416020c67f8581102e1f048da823c84630c6c53b87430192190c0338c872a560a1c35b84c31516296c118831306560a3c2788df8851f299c0fc8a8f1cba1ffc3fb87fd0fea1f9c44593032532482c1f48235150e095c0758bc08463019c34e41df846a479c51040c983f22a3c064856f0ae22a4418d8a768193077c18981f9151e0324548831b065a09ec3f78a4d133209d451080bb04610326147827b073e2a2432b80c8873f07e454782751442170c0ef8677066a26640c092d7151a39942618381aa224a52064c1f9151e09d4510827b0e6e0324454888b2c4d03260fc8a8f1332060439b867703be0c4c348868b0c3e032437b84eb16bd0a3e13d81f9151e26640c0828f063a2a32147c99903be0ca4526828f14ee193406441df83f22a3c1c08641152215bc30f91eb151a077c4cc957d04ea) (ReplayFast.packedGroup 6 0xc9c2b78c8f07261c1c455430ba3d606460ed815b2cb6041c0c843058252576a17bd28f28724a12100c7331cde4d5a0dbc7230d6e04d42e6863483174d043b585b0830b325c60d417f92ee5062083c0eb020e05fc13e820082ff062c0bf8cef1b2905fe0838cf902fe0614055803d0886007c8a483050391041e0c2817f01ca062c189939100b606dc22182f70e221c6439080790cc619a4392914106b20c14489958308ce11a4619891d020d0c1600f803d0ed10bde0c5939100b6110c23894450d321d3c60e83871225041e083843e85eb3fec1148eae8597124c9b5922b0a1d0a3e13a8b3e85174dcc4ad80ec851307546d942838d7e25f2124c27f004508ce39b9626827f04fcab24231837217f2116c0150cc9081635f824883f31cfc24c41f78c8212ca0dec03d037907ce282871683bf3f1422241d983da1ee20d5c01f1381068e01f8adc82ef0e6c3ad41519a3614020a7c1bb068104c61568ab0822317841d240f9852a52b206fc4fd1a2d024e2c5809281af178c75f40c9803e24ba062c1f31cc1030e76782ea809b013479540bf91a20cfc442809923924b2412b40ada58a49e2053c27b06263e244569207208219c43368766813f1344a6c409b8e665482008d5572a71002eac68a368013002c54680c900124d8c0088a67152656a4503400981922a4c0088a67013e026c1b18a5b04822884004800b19e62a340fc8a8f118647844e480ad1331027e004801114ce002c95f8a8c8013026c11a801114ce0de40058a8d03f22a3c0648a930e62130c29c8009083217048b6928d203a49f4352845514b62a241b1927323561ffc3fb88250fce03fc1a5847d034a107a004c0c91526002c54685390986026c11a8169002233cc53381f911fa240400486d70d9249cc3ff87f70f0e1f9c04f80992a2a28e405f8999062a37c452d834b034a05440a780dd0056029ca838776817f03240058a8d0a72056c26195d4813f032454980090d921b5c0058a8d0a72056c26195d50022299c0058a8d24e61fdc3f387ff0f0e026c11a80c9152607e454789991a7a1f3c0d280c314410026543809b0022299c0058a8d01922a4c0fc8a8f013e26640048363018a296c04c8241017e2882004c00b03f22a1c04f899901922a4c546853902b6130c0088a67151e1cc4939956723561fe43fe87cf0e0a220c4458a210db6179c30f868115224c9446684bd1512528422380d70132150c0088a6700162a3493987f70fce1fec41a81f9151e16f42df87050e0e032454985390986026c11a816911fa2404a8a8df11472296c311834b116a218c0d181510eee201c2418009014d035e0088a6700162a340648a9303f22a3c93987cf14421fdc3f395670e0a026c11a873125460694061c34b1be2296a04fc01114ce002c54680c9152608c493987fd11161fe4441853919e607e4547873124f246ac2f387050db6187c3408a91119a10c4994409b80162a34064809b013e076406184c3260a14e2061c0df013f030c005801119e6299c54680c9152607e4547899901ae481443588c306da170c51c8a21013e47f206bc00b03f22664061809b0022299c5468a8f01922a4c39884c30a72056c06292732ace46acaaf87f90ffa1f3c3828a871106222c51086db0bce552430f868115221a7c9928097097a54544a58a3908ce23aa062c0c91526130c0088a6706da545451c40c38022299c1bc800b19e62a340fc8a8f01922a4c39888ff01ae2a1c2e080c3133202f406285390dae1b2493991ab0ffe1fdc3c3882501fe462c689847d15121fbc68983a907460e8420140c5801600446798a67151a07e454788c3203608ac33540c380160324549809b0022299c54688ff01f206ec06180c5272a28e41b692bf0986123c6b440f983b207e400580d7150e0324547809b0022299c54688ff04ee28848d480ad149a468c46187ff098614e4412815b25d607241f489c681af0324549809b0022299c0058a8d11fe035c07c84c30a721b5c0ad91ab1d8635a409384312652251c20087e881f3035c06fc01114ce002c54680ad1185035e0648a930022299c0058a8d01ae0db41b186d71472296c461815906aa0a548fe40d7801607e44cc80c915262a3c2cc809b02d200446798a67151a1cc447e890124e648143fd87ff0fee1f3c26185390d921ed43c387e7144237c4aa48a5b03fa545451c93cd01be035c06e806900c61f54a43834b01f205443af40d7834a035c1a5822d00661f5206fd2a301b2069405c80b700d20d2c9c5823d05124ab204dc01114ce002c54681f9151e0324549873111fa240404c809b0b3202bc4cc80df022249cc953920525461ffc3fb8a210a721b240d280b9016e1e1c3f395491be203641c38a5b00d2048c1a5938b0bda08f2088c0990136032454981f9015e037c055801114ce0db41b18a3914b6056432a932d06aa102c14a8bc081bf2664008800b151a032454981f9151e2a1c2c193850dae507204dc099001600446798a67151a07e4547809b150e170498992790462266204dc09900162a340fc8a8f0136288405f80af1331026e0759549070e095404d8a3901be002c0088cf314ce2a340648a93151614e435588c3232a0c4c30f82ec81bf552468281f91332004453380c915262a3c6f88a5b06c60c2c74b8fe7263e1ff204dc00b03f2266420c80990022)) (q (ReplayFast.packedGroup 6 0x6fa0f0c94d02910616619815f84ee384a0a4c0ef027605240af8a7b02e709dc27c415f81de04ec3ae80c704fe1a7c7dd93a508d611943208e2b04ee570476695ed02fe095a0a4c0ef0f2104ee09d827b02e605248fe94291861052609d80ef0f2205cc0af813b04ee03ac0f0843904f610d4077827f029222b46e0914f12c20a7421e9241044e23c410c8225117e3b146b183e90b460eac94e8b5a82e705cc077813b02be10e421a82f307b60f5c0c290a885e73a141ea8e7b030b563c7154173827603b20afc00902be10e4a1680130276078413f88bf25d22ca414e415f829204ec0f0843904f609fc81688bf1502004454285a3219505263a6813b08021a7a09dc1e1027655ac0a4807588d601d20a4c1e1027655ac23081e1027655ac3a68677006209dc075843904f610d4077827f24ca4e4c73b815102e611aca0d8699055a32cc004815f029206142d18a84830b03bc72a415f81ae037c727843d121618040af804508260f54878417382761d34018827701d6078421c843507960f2412b4151868e12c420394c70766072400d802102a105266018b0b181e2d3c1798c18827709ec19c82ad066e00c413b80eb087210d4077840904ae107c8b6814920de0b7464588e12642119c23692670e1e12e409d84f7089104ee246813b087a037c56480d7006605cc14d8573179904ee246827f02760a6c8118aa706de2eac2b78184829310d4075827b04ee00c419c825722da107c20482ad066e0ffc16f88e126420522224c48d04fe2a3c5338c3728e255b471041498872123430f80eb04f603bc06a846b08ca1004911878f0e1e12e40a48045165613dc09d414984fe0f6c0a4441f881203bc13d843901d60ce4156827f006210d406a825722da06fc5538c37161a4c8420f846708da499c86a870f06de3ae425c81850ae604ea20fc0eb086a09ec21c80310672095c13f82ad01aa45b40df8409161a0ffc2358c58881309ec075939f0671100e578843d20091006235926687ff09ec077803101220ce21f9c5a301590fc61338a0887c750cc2338d5687bf11b437b43dd8a9207ea1ecc2fb072a0e5c4a943498cf619fc341834886470c8c54e43cf9fea40342098ee286af0d5c91d43cda76e121428f43c58e1600221ccc3990782305c1688e0e87830b3c1698e428733048c81782d51c650cee0ca8127038d0b6e2d184d124b105be1218950829328145408a7d14ca2a140e7816f1cbe316c0a4416f9c9629f45328a8502da05bc39a42638e3219cc22c8975241e0aaa102c205004907ce55d82db145d079639c868b245614420ecc7bb04c506ee2a49078836b007c01f8ade8347278c4918a25076a07cca84815301b503ee07d84611cfd057627780ec81870ca40614105883a223c9bb40a389a64d5204bd51100620e6203bc4d525721b7482c862303b100ee2488a84806300c405185f70076283401d85f701461d1c6b6957522b100ee05181050e9a19dc018803b00ee17dc2a78c4d17c21d64a7f90a5074e35b42c293a70cce1fac0098017012e14ec6718cef065e11844b6815d02fa28da0aec01700ee057406f81a3001603ec7594105820a11ac01880a319de169a082c031161e041405183390ea60cd42fb803b0062007c2a78c4d0eb250b416c921125d253fc22087191ea60bfc00980170a7610ac0dd89b508be0b0403b931100163acc07d8e08820b00ec5bf40a38bee00c42c98444808f0e540f2403b807600c6124854f01460e9c00c8031008e092413f875d0ba257b46bd82d8808f011c01882490a9e09fc1d38013214a028ca46946129fa4ba45f083cf0b0a324413b922707f60412023c0310492153c13f83a70032004c85280a304f6094c2358461288a35ec90892e92786011c19881b5079e0f342148d57037206c457a8ea4836b092413f95ee808f09242a7827f074e004c2358031288a00646bd92e9278611840519181008d00c6124854f04fe0e9c00c8013014609ec19c83370cde00c4230933b23024ba49e18047879e57ba018c24904f60ce462695150146153c13b90a5291a094c0189449188e2444960403184f60cdc13f948d01aa0c4ca62878d23a63c848278ebb21f63e1c023839b0062458c96040a38492153c13f83a700264294051827b291a313421a827703c255ac2b1833725d2065410983cd1c9e453c623848c814709fc2a784eb1b9e09fc124871109d62f842bb854f074e004c13d948d189a09dc9748213086a0f34235941b0cde0ab4276846d08c2078412980d501c60bac5cb8da30d760cec33b80a28347035c0d18af10b3a06d2051d12d20560d146fb8e4f00fa47e43df87bd22be1dec43787a7014605b460b8cbf0a3e068c62d43ad8b2652121d4c4f315c10b3622282b105990e968df8a02873f0e541a84391817a1704384438f83b6183c0839200871b073c26493fc86f3004c00d820716f10dce2a4912a853b153c124827f053a01e44d582d929fe57ba14ec54f01de09241d38013003e09dc14e824904fe38ac27c87910426553c2468d7b25d10a7613d82550a9e03bc12490a5074e004c13b827f053a4ba41aec2131c550a7600f83d90b5e525c8c28f8905390d5e9738227044a38221aac54509d10d2e5898de88683135c3dd40398de200e4379433f8cce5272100c37104010be6115822305f10c6e7cb8fa6862b) (q (ReplayFast.packedGroup 6 0x1462d18008807700c4176401997363e3a009c09100a2029c01d801900260f842188249027603bc13f80af229e351c52e92b11caa09ec07180f1076a0354189830111ee01c40e440d584f604ec145827716ae3524a0f855d1e0902be077827b066e22b431940918026092400c80a700a209ec21880ef1caa07f407880e30d3e0c4c13b82311966072434c872d01222e2405785e9110a47245349253143902be5c485c114d102460578091001102be09d80af01aa507c0eb8ab681ab17042e18b58815f09fc55d4091827609fc47b8ab300e304ec038941f023a54b41b1815914bd014600c801301221a7ca22932500a1024604880af014e00ec0098431027609fc6a38a5d00f209eca9683b501aa507c13b8b5681ab490478283a509a64af2057c0a70076006400983e1049204ec077827f0cee4dcc4ad894d229e297472a856f0e6e09ec17d85e7076a0ce42ea88912a5a4fc2053c01307c203bc00480a7015e576406a80eb1bee10542308c3281ab004c1f080a7015e55cc0d895d900321a7c21881f12a6208c429880eb04ce0e8c22a8405130102be04880a7801200ec0098431027609fc0578a5d0b464ac403c827b2a5a0ed449680a7156a045c54c40a784f658bc26983611186029c52c40af84f6004c00c869f288a4c940288313001204ec13f80af15762acc47b8b88815f004c00c869f288a4c940288313001204ec2d18a75156e230c26193630a7202bc6ee84672809014613d8050818f104c754409184f6004c07790ff066e05ca038c5c10b862d5201dc0ef0076393a028c3ad00a100ee038803b01c603c413b8013003203b411881c919661a6466d80eb04f610c4124813b01de095c8b6809106620bec80491d3018e44d40ad89072a6e2eb2063c0ef23a609ec09d86cb004a3ae4ae483b081234c941958d9d075e14c4175846d264e119c5ba8eb880e303c407180eb04f6004c00c8249086200ec076813b01de09fc19b833925820c041818091039209dc12b827106a60f7c3aa403b81de3bea00cc47100260f842188249027603bc13d80eb003209dc03c952d08d6106c32692f910d23e24a4f825700121e44052916d0daa35dc09d80ef04fe351c52e83b5144a0d5c184841511c900660388013086209ec124827f04ee00ec4d9916d0626007c00c80eb08e215441f0813b01de0e8c23584650c8e0cc40a083fb18660bec06a80c68283409c0b194c081ab408c40e8aa1289a027420982b91ef5031e13d813b2a5a03bc13f86cb148e2dac8119237289a235455f4071802610c413d824904fe09dc01d89b322da0c4c09d80192a5a11c430f846510d20cdc15682df230211ac0388d47144a29741da85c303f2507c18a85a30f96230c630407181d609ec09d80ef04fe035475c8217037e0fecae4945e807709dc13d813b003211c42a8801307c210c413f80710eaa11946758651074611ac13b843104fe04ec13d875519d6007c30f80ef05ca1e4401d8263293d01c60098431049204ec077827f23ea11ac23289b322da12e402cc3fb061100ee13d813b2a5a03bc13f8a5d076a1cfc18a87cb06110066238846b244d004e09d875d018e0524018827b03c200ec9d2869508d611942a884710c8e190434b83a70026005400b80190ba23324078835100b2063c4c18db7280a024c13b92dd0662420462e405982761d742e886971992190434a827b01de01c40dc815f0282576402c88732286108426086bf07f600948738e93044640a20afc27b062603bc0a183010326393a038c27b02761d7406380f106a2355c65b80930856129c1888330807706140a4827b03c24c94a2280ef02be01441988031062604ec3ae80c704fe03c40be807104324ca4af5803b11ee54fc5c28c1306da168c72a935f060230340ad8cb680e305f40c281e1029209ec077815f066219a4992944500a20c4c09d81931de6453c0a080712a4a08920bec18503c2052413d80ef02be0cc43349325288a0144189813b02fa064c8a78141230254945f38225ab8230ca0c9c13b2652064c01d417d81e203ac0c2814904f60784992944501de057c028833100620c4c09d875d018e09fc10c93292bd600ec47b822506020bf472a8df7082a168c6198b9d08da05f2112c13b0eba031c0a4827b01de057c19881e1264a511402880f10432061401d9329062657ac47b891b175a2b24253902a8433050448d8277252906160a4827b03c24c94a2280ef02be01441988031062604ec72782fb2b82061480493e0830b03bc13f82bf078a43f20afc14901de0784195818502be393a0c2c1e1029200c4a4280f101d607840a4832b264a09ec018831302760614994803b03264fb413f965504ee14dc39389b2832704ecaf588f704fe54b4b2e821909ae0dbc0568ab2830b07840a4832b01de04ec3338193030a55cc6ab952522862f9c6194185832607840a4832b264a03bc09d875d037208942308be703090896aec856508424aac1d4419381e203ac0c980f10292078499280eb27da0cac6ab8467278a0baa0c9c1b9032611b492f4219827609fc2d19613156507860a4827b00620c4c09d80ef03c2089419c82ad0122119c16e918114f603ac09d827f01aa095c13b878d043108960f0814904f600c409d827f01aa4e94235846508e2460453d8339055a0b7ca8a8c5904ee095c5868219a646) (ReplayFast.packedGroup 6 0x2bf457c89ad092e01ac0794179918605e456189b1165e01acad741799186583c1b5838b0ffe1e748dd8179029a27c20c6c14904fe4f4c8c48279021e016c107827d066e38aa0a4c4f1014f01e42fb8ce704fe06dc1f0805b031a052413e93eb22fe1adc97c86f70e8a11c4326949f014e24a40a041b78bee4e9437b418d8bee092c37b417780b60ce20a4c05b04fa05da08ace971d2606342078e8c821f043c13e8a64821f045453f83890026075c1f2810f062610cc0f981b703c205243c287fd07164fbc8cb832b150505260a48a04836f07cc21983890026075c1f2810f06260814334832b140a06dc1c587ff0f0e073c0a487ee839f49a40e741b78bee06dc2c842058bee043c1c4831d067107ce009899683af04540eb41e180261fbc5fa92ef1801043e08a810f03af4c1c53f410f822a043c53f41cfa3162fd20b9c045219505260b18a78821f10cc0a483890cee40b400983e527de1ffc3c380ed1aba09e4246899702e6043c05087ee82932a0c1f683890cd240b4339871100261dbc0a48a83150a03b486083e5091a4fbc1b787ff132e0d041424149871219a481686690ce61dbc38c85f70899045628281492a6e075ca788a7b0ce604540eb94f100f2073a0ebc1150fb2052446184c3022a0e240bb41cf83ae1d040a483930ffe2174a9b88c3022a141453d89110d5e0e342698bf882ef17dcaa3833882930e2418994f12059045654285050712045481688f716be54da08ac3890e9619a408a83131af2245a08aca85118623dc2638bf9150a23dc282838926622fea087c14901b5042e22386fc81fb004c222407f839e547417b836f082615f2015c0130881008e01880130b26211a007d48d1c663f840078fe70062153c2fb80130046038c8529173088a0f6c373846b13562944502400f9fc25234719807f005611ac007802b08e215448b981e11db100ae7f480fd1fc61b440158fe1001e11cc2cb86f71fbe1804a468e3301c62c643158c1b112a1a7c402862f04463f6c7cd856707c6129a07ec02b1fbe11b40718fe90c023f84a468e33024607cc07b829f1fb500ae0158467024500ae015810f08ca07ca03fc3db01c500ae2328fdb1fc2523471984611fc60f5c0078597163a3fa2007c597291a38cc071800f1db2042c1f08fdb0456004c7e4820b0f7e04542ee8219040a52347198ed90056038c7f084770e2a095c14083d91f6e4c8c0f780fd1fba01fc0bb421984b2471c1118fad04ce3e6a105c10b291a0f847ed80e31fc238cc405862f040b11847ef411581c60f847ed810b0aae15041e988750aea11ac563410b801e3b647f184150b2e3f841f08fdb03c211c42338fe916321bdc7ef86d108ee30ecaec8c2a801f0f4c1f08fdb040a3f8c07185971fc25234085847108ce3fa437b8fdf0da2003c23b902b0aca30aa085cfe301c63f84a468e33024600b40858fe908ca3f7c07b84770c5e237440688090f2a457408a84c9089d042e0718fe1291a38cc091822b1f923f8c30f86810da2088c69b84731f363edc085861b05f6252c12888db055a117c28f84752b322252102c0e30aae3f84a468e3308d63fa423684610246240c7ef41f39fd2038c7f0948d1c66048c37382231a6e3e6c8e88fb683c302647f1819514a21bb2071c1e1291a038c7f241e183c2048c105846b21dd078609181f30132078484f803121da439c3b981950dd907ce0f0909f00263c3410282170246086487781f30417118486f889f1fc907ce00981e1213e3c34102821721c60864877948d047201e40d38ac9007e00c487690e70da22a141d0847304162adc29c845503e5082e216818c83e7085c9be8c750116007c28285090a724ac425a845d0322016c0138a750886017c0f9820b1815086600981e1213e3c3410282170246438ca468e95047201e40d390d3001211ac873937d08ca122486f88dd08ee13445544217820e5862102c1e1213e00c487681f1808a00220f0d48d227106fe2c98b7e832711b4091418f806242fa071d0bf006243b42a48e95005e40ac238846708da438c87790df0aca408c37b86d1031e038c786841503260f842534193a1a611dc615418fa1de00c487686d121be18042a482ad0c6222743d883dc81c7041c020803121da007c12890450fca435c0458535047206f407141859c5e05020bec27d0be217e47c493dd23ea24920b9c73b2c4258fc05d8b4c82df074cb01406fa33e03a43d6852300dd00e63a3803882c7028498a415f84620d4c0e4415d8142498a0a4c0bb017a2d32078c15b0b2600c40a482e901e2153c5c688df148a27e42d7879111be29143629123117e06c40f18e45227e029436386810a963a143eb905a82b717dc018859302ba2f84009814905d2111428b851509da46f40ad415d8026164c626803102922f842228cef05d206540adc2050dcd05262c98149003e00c417285ef0bea16d42d683828293052431c86e308ca004c00f846b0a9e50b42228441002a22fc69d81af036612f466c8deb08550526009854f00620b641298be1088a110429b957505ca1944a148bc081e303c4018814081e311c40784141856604ee15780a5059e0ae47da40f18062417a077c54b06e503ae010801502dd03a636981ba81c703a44c39149198103565db9194815f0c4c34f8f88814f3e240ae409181262e62038cbd517e5))))) (q (q (q (ReplayFast.packedGroup 6 0xebe00984da875b007cb3343ab802623621d4c01319490e6e0098846871b007c2b4438b803e1b821c1c01f16c90dce00f8ade81a7004c069436580260f921a9c013139502ce00f80b286a3007c6ed4055802601521a7c01317ad0d1e00f861c8667004cb2943118026244a17bc01f25e10bce0098d0e84bb004c12e42ef802624e2174c01313c50b6600989be85ab004c422410d803e043215fc01306650ace00f90268563004c58f41df8026077a157c0131cb10a7e0098bc8853b004c4fa4291803e59ba143c0131b310a1600996188503004c3f7427f8026564213dc013052103e600f80f884ef007c4ba42718026419a137c01f1e49098e009892284a7004c67a424b802632ea124c013254908f600f94fa8473007caeb4227802608e2112c01f0c95087600994f68433004c6a84217803e34ea108c01f2291082e0098280840b004c4d141e98026263a013c01f004d0786009899283af004c4cd41cf802627420dec013134d06de00989d68357004c4f24193802626320c8c0131341063e009899c831b004c4c84179802626920bbc01313f505be00989ac82bf004c4c5414f802626520a6c01313b1052e00984428293004c4ed41358026267a099c01313a5046e2738190822b23bc2d440838002038c114800e800f33f420a91d8800300040c78e968003001c6fe80011d26105407185410d5211c47488e990d021b442338e8f0c0230d421d88971cb621ec8b7902b1d1a099c0bf400188d63a64000819280af099c65940019c660b54000400780ae38cc8158001055a010c09182d5000e3a62021c0130085015e89c8e788087041caef4007807e0ab4009846b08e2048c07082bd1cce184c02b82fb17a224549f5400181c6004c71990bf21b640ac2a2821d00623a5c0218083000209641338e5b1d22045401a800702461ef416e82e310de3a6434083cc822b00c474b91dd1bfa15ec071854503f61e9c3d7915f0f2608f444c800d00f63a3416b821702d2046c091400180623a5c0718e330a8a004c65980011bfa49243d5887b0fb63a3406085f90be2140401881118222095a060c03101e6095a000d449196600c400980010502594c1ca8397065208c4108820f0ac2330429485311dd6272c7488a5d151e01540a7810702290006a2480c11966094472d80e31d16155c0188e971c6617e42f8805b0a0204cc74881351d1a052444c87bf22be202c3d383dd000259b451241498132512465980130296006c669820f065223840a4414b807e0264009801f0d2609f40a4c923076a054c06c4135807e016c00f808b0b1e1a4c2178a7a826751240608437021e384a041c0430106290a060cac91d21020e8158e3301c6436c85f80310086020ca248cb3002609f40608b3b136e1f4c2178433167a2d0c5649536818338cc13e85f10bf21404018821d0a8a436c06081771d2e38cc6fe8257006630847468111869e4c8a060c0c1100628d2060c0bb0efe054c8e4825f24a608d45bb8257085e016c5b985731489020e74b825904ce396c8ee82790026271413a80d902de2df2021d0bf00623a5c0718e33043a151481590db002617742b885df0bc215ac2b781351cb65964021825904da020c5228149022203045ed81331d1a0e6c0d38e8a822300c474b85e10bbe151463c80ff0d4a332474c8c830bfe044449a81328293004c3bf87f701b2397413a89ba8183181c3028e6712963a3a041d0bf01c6436c8158e330a8a08742ee857100623a5c2ef85e10ad615bc0218259002604d4b2c8dfd1cb6020c19591431d160e6c06081338af607a43d287a30f4e1f0400383dc818304cc0608e6682670cac72d82dd05be048c74c88310c023a347478239278a4c949ad40c18c06191c74c408384b2004c0188e970bba04d4b2c8dfd1cb631e413a833705de0bec73380830182182430380fe81832f6c7468217024600d407a8d748107004c3bf87f701b239744ec4043802600c474b8e33026a59646fe8e5b0af607a4a2489b31d160e541ec83970462399c04196530652083c83b80430d4a03043d383dd006a048c08389ca81830e6c40287a507720edc303813301822d1a041c39b03d22914196820f198241dc02181bd0d4a048c01a80f503f61e9c402875707720edc0418133253a2ce209ac26701e632cc1408a45072a1d3c1968cc10ac20d4a079c26719660a041948395072e09bc2b0815e814f1d2c1f691f504f20f42023c7450bee011c21782790292029c261809904fe11ac9f593d32bf609f402d813508da0a1c38d83e1074206ac079892905822914483832711861cec6a289c3254e2d0a09ac437008f029c275804681e70fe410786e52aa5011e0a4827f27a6029c079864d1e0e029c0a4864d04fe09f402d8337008e11b417582fd139503ce8c480a709ca09fc13e805b031a052405384c3013203cc09a83210aaa0c945f581b713b104d65228327026903ce13f827d00b6063413c8149014e130c04c80f3148a04d4461873b029504d62aa8b7b036e26ea079c27f04fa016c158818d04f2052405384c3013205e42aa80f3029a274c4ea89d90ae6125c63f93ff06ca194c09a414d84fe02640a4818d00b609f405384c304f205e40798555056206dc5a48be317d602ec035814d0ae626f47428e3f1a8a25acaef89f71ead06de03580d90f0a216c723850c81e7) (ReplayFast.packedGroup 6 0x1e42001c09304f20134088842f24aa10840be864701ae0cac7098403008e037c00182ad0cee242c29185f70bba3954074808282230134217819704f249547278cb30221065e049817d065e01342198313085e17dca428a850222199caf58bfb11ee29fa088c09304f21d2c02685cf008e17dc088850082fb01342e780930e96011c2fb827909f60444492415d850a05748804093809a1094210827d086610bc92a8047066e0ce4a628e4f06060bec2fc809304a6055eaf0951482ab01ac0a7412d808e17dc4ee404d808e45b4b0540198bee013420a8019025a0554114909282ab3fbc2929000825b011c2fb83231c81013602385f7009a04b45c38df5057a37ca096c2291dbe3b5424f8eda81f30ab492140b981720372023d48d008d030e68380c281cf24ac194892880b70f8c1394059820e4db416540558e960cac83b404780b6016407380f9007e09f419b80ab00aa09bc1d68155260e0c4c1f090ff00be593405a8e4f008e0ed413192b111ee04b202ac0e700b203e41d680ab02aa10bc983827d020e0c4c04c85f703fa017402a805b066e0ce46368279041a453c23285510a4e40741a1863d25ca0a0c0d18eb9008e0afc1a6893682ab0554387827d00b2016c19b8339007e3bfc073810705d60bfc98382cc82ab00fc02c80e7260e1d7413e805b066e3bfc083833905d60a5417f85cf074e14b42958c6d008e1404361933114f6393a07cc27d00b60554083833706720a5c79b846505d5039e02c827d05ae011c02d8337067253ac2bf8082817b11ac763406f800208a4071405980b609f4073803f00de09e402c80ab02fa22b40cb80bd07560bb205ec8ad007e011c04c84711dfe4a0c21780bd08020ed4958836314b1016601480e7007e01bc13e827904a2011c11384a305ae021c07c846508d612ec02c40f98bee42fc7158791041e055c30b80f91761055e14586870089039e13c8433086e45cc29482f309460d7205ec27f1e0a055c05e820880df039c03785f70c65039e01f80470bee089c04580ed035a11b4233847101ce502c60f8277256106b6076808b044e00fc02385f7035a06ec77f8465085e149a0ddc62d183e3bba0d6c08b044e11ac27684e70c5a0bb4203842f12fd01be01982510bba3e940d68fcd213200bc20280a5059e06ec074806e880b42642fb85dd08da11c460f90b305a206ea0d6c27d008e06b40558029081e10142368308880b0c24235862d05da1b9c5518a34835b00fc9f2827d04f202642fc90c11c5603b40fe94dd04c628940d683b488030ed413192b111ae28921eec3db018d0f5e6fa84131c6d0f5603383db01d90d36a9b9509025b0264023805b025a52ec78440bd817a02ec5114323857a2e1a142c3db07aa3a720d3ca3b064629a20b0c46b274a0a6a0aecec107ae4462084c15d043903ee6f8820a80e70ab448f406f8dae42cc23590ae80cf5234019c0331d0e164ca16825500ce37ec011806f1cfa104407d8e8280df06fca4b8224806738c41ee8e851d120424052888d0f5a21bc0b080731bf600cc00086d300de15bc28f41099d1201cc6fd859708da3a0c8618415034e0422039c0ed1d0a01cc00083dd1d121a7c34082d1148a0bb408f82851cfa11b41a68e8287bb000423584711d0602942328171006a0b3c73f877907b903ee23580fa834f0b4400040078b2e10540038471034e11940528a4f214d0fe66e9832904ea537211fc72f0ade08fc38387050c221a2a11fc72f0bd6222444388a5110608fa1e5cea71c0a104c75e434b9da23c6c77a8f1706963c7a063c0c71c0e38042078e0a818f103406388c485370114026829b082244321cdc7830efe1f7c8e485fa869f4a1c240430f8ade353ca36870708450c2e05e8ffc8597138417b42b58c8226bc5b7418b86ce062a153c739059501fe266807e853f0a7c0f94163839a058a048c58b01210a962cb84b68463138c18541b1836208c2151c03923d108f61568022844b153c2fb93c2841314141a741f58dc63bb20dcc2252b49065e33983ca8213152492484d924fd03c62d18a70815f5524105402581920092011c59300462dfc078403983ea0fb2011c039004602bc08482a70372164c0cb41b98a661c720cbc0af0212535c018869f0412008c0578109054e185429685330546065c32f848b199e06e413382b4807302bc08482a729ae18640fa80310c2a4e5c89f85f7006200e49084209a27e1dba084c0230212007405785f7054a0854107930d25d107d60f183f8815f164c2fb83ed073602bc0f1823d0412153ca7f851903e908f61f6839b006250a4200823d0d620c3a11ec3ed073602bc0f185f7041208f2200c613269a2ccc298823c815f0fb4018942907f202bc30988bf26990fe60188753237902be5bf803107da4954a1485f7015e18b400593111d090e6e018839a8413082410542c7858e0fe452243ff99f63d2c6c743f98f122cb4893868522310fb62fb859301f905d60ba81a526a908fe11f91fe854b0a8c152801d28490dd6192856f06ea1c1c8dc43e5865209d4107438d99ce0e321f1cb8f19c50f461148e22879b2b6c59a8ad5158a2ba2060c045223d004e00980c081e7004c07941a38026068a00fc01f12910b5e00982d68017004c00542cd80260b321e5c01f0ee90f2600f87a88773004c56c43b7802613fa1d8c0130e01)) (q (ReplayFast.packedGroup 6 0x3e2205cc0630171028e05080a2818f1ad427282a2811f1d3c6b54075813202ec2e18ec504ae38fc11a924923ce1eb43e491c90fe21e1c44280dd22a205ac1bb4057806e001c01182590596082c92b800b04a63b1200bc01723d5006689e94450335005e0f18e752ad61d4c00b842d02a24e4c00c832d065e00c400383e708d60e84a22885305220a0c56681672055006600c8017065a078c3a983e1123a4e4c06f4019802e33bc216832d065e00c40f18753272639d4235846d08c20e840a8885326ba511499282910cc6165402b83e701060f9c003801900ea0a848bc407593fe05b46fb4019a25a13d460b80a901de27fc52383690da60a8400c401783c600ac73a956b2726031c235807526ba037c084808f03c6031cab5846b08da00ac004832f0062001cb2b8119002e0114005893b07b62a142d182cc8233495472a401783c600ac92a80092ad6000473a93930062031c236846b08c201d49ae80df0212023c0228e1f002e0f5c07b83c106a9042601884a50381037e25193e702860d4a063c32d285100660918f8326a23d6200bcdf31c3a104c71340078232193432092d71f12002408c864125ae193419c8119002e193401184eb0a0a0134076803308e20f8423280a507fa006400381471df90066026811908e222fc0d78465262e193401184eb0d9a4f9c9798185061227fc2668a3e802f0bfc8f581190c9218e4320864d09d61d1c36691731dfe11949e0851b0046005c0d792f305524c5c004836500321644aa68a65140a07cc53e84cd03b1006601184650056106400c842102c2031c1ea83db02120d2a00cc02301be0064084841507aa432a17fc4eb19de232c08cd09b0b6e164c018811900450bd618f8157031a4b3c50c428b8f960a2c1ff8caf082a1d82122c2452c4503ee12c820a8007000c07d42f380060f32009c003002503ce00180f2859b000c54042cb80060f1215fc003077107e600181f8857b000c5b442b180060ec214dc0030df50a16001833284fb000c188427980062a9a13bc00305610046001801084df000ca2f425380064c42127c00312c1092e001824a83cf000c0f3423980062a3a108c00314b9083e0018bc2841b000ca55420b8006082a102c003040908260018ad483bf000c51541bb80062e520dcc00317b906de0018ab8835b000c55941a380062eea0cbc0031749062600181b682fb000c57d41738006290a0b8c003175d05760018aa482af000c5294153800628420a5c003174504b60018ba08257000c556411180062422087c003121903f60018a708057000c01540f180062e42074c0031575038e0018bf081af000c62a40d3800630e2057c003015d02ce1ed8a04810f1b4c071406d80f20b5a010c03f004100de00180fc80430084235802109e24f9caee803707da1c6c02cc00303bd0086001806d006e0fb415a86f719ce4be4aa386490c72008419c833504ea1d24a8883950166035c1c68059010e039c6a1842901a5021e0018811010e0efc0a540d7866a0ce41ca827503620834493802725f64f92043c00314f6475c00593111d7500860368079006e0fb437b954704a2035c00d8021010e022c270872b24d634a40a0896f0611035e03c93e480db01e4036403784aa13ac15a909b063a4bcc0748017006e00f469480d681d3426c27592f3063a1b3415a93e727ca3b2c69484ad01af5944275831d0d9a0ad48f581411f1200cc05289ff1d4605c485f40c5800603c453a40938006052a02ac08b095e57749ad84e703120ecc8d88d4318de14dc10882aa808f0adc6664029a98a3bea00ac0151ca900660ae90f8802b1b4c002cfa71cae0c6a001c005002a191c00a800504f200a4a468009264a01540014015800a00a402385f704fa09e419b80150ea2006433988e12662095c18e85f115c5006604980150ea24304014827d066e523413c8009008e0064a248437091a043c1d780a109f90066a4680090007000c02385f7025a39546fb846108da11ac022841305ea3c4c818889f02550056014827d066e09e4004800501260c4c0238015076a098c512801903fa0bec0a992a90142055c49640c1aa2a11ac1754019808e002400185f7005209f4a4680050126005453d83e104c609e451280bb07420ed418981b91caa37dc95880450826570c1148f12802b00a413e8337291a00248a791812bca1184096400584fa09e40148331067219a43a580150d1a505c33b948d0006011c2fb847108ca4abc06283d3086e11ac11c855307c2001417d8009003203041e740c580520cc419c874b282e5234087800908d6024c00180470bee0f740b0401980520ce43a580930662505c320846508e219dca468019087d03062fb8003008e0a6c89680930bba15141148575170e21dc3d881fb00320af41e8401580520cc419c874b282e190400180470bee095c2c6824f002a006c232846b018a0f2415991ec812700242fb80030182035c0749255012503a600485f70006030406b83e7012708a404940d7808e17dc26e40a780d63aea014c029291a000c02385f7014e00cc36a822902e5029e053822b0bee000c0228047291a23c480840a7800617dca46804711e2011c2fb83d71c81024e02385f70795013603080668007000c026842f24aa38ac13c804d085e000c04995e5014e10cca628e128127000c026842f24aa) (q (ReplayFast.packedGroup 6 0x6f405a819300ca057c078819100ae002c08b814f06de042208bc205002e05e4ae58233073a063202bc06502be037c0de837101e2064410280b50326015c0a7810980a24a8202bc06502be0dc4102801702f20c9408c805681e3081406f81bd0e6202d40c985c300ca057c143934b10b2215442d88a52392222c078811703c20594360835b046a04b4005811d06ea46d4130818d044605e41108108825b02d406f81bd040a01940af8287022e0784360816506b608d49a5885523921e7c0c6811d840a064c2e181ff04c1045e9a588571106471442a87e709aa1ab41b49453252648c48f98bff001503c6032815f252e053a06fc0df001102d600480b5037a037e003819107da01940af81f7018e13940a79547001608748f740b5816a37c40f040b5816a07cc032815f0012135c10285a306d251a445c888b296a081205ac0b50322137c10280b5032200242d1806502be10b40eb85c119de053c1b2836f24f102d6032815f252e09d40a74065840a02d408b80f101be0ba403c81bd00ca002c0a7836d032237c40f086ad013e002208bc079037a037c07882e9032208140c985c30aba002206fc12d00f206f410280f103221cf413a9463032600240c685c30b46067498540b581be081402880f1032204d426386ab025a045c30f811d0e9e560409a81170c3e04b435580f10322131c08e8943031a0df4102873d031e19840a186ab01e20644263811d022e187c09680650016250c0c6874f040a1cf4004818b03c205649928359038602d20a1c5bb07090476078819100ca002c0a782e906da4a4208bc0f10322131c35591950332081439e86d911761fd4926844710ba142c174819f116204b408e80090a5e075c19f818f08f2045a096c11d040a03c40c8873d00ca002c0bc8079037a189c00485a309a204b409a86ab0a5e586c4ae81d7033222ec42e87f525a2142c92683e904c6111c1de949d09121c84af9412d81e2064403c81bd0012134410285a300ca002c0bc8627023a0fb422d84e722520e8432841258b86064a08ec03701e358ac0788007037a01940058205029e4e4c0bc80510f6503c600381bd040a1aac09a82310012168c0329393043a002c0a7836d0e0a0472032c06501bf01e40de406580ca560c0bc800901e2064426882050b4604a409680df04ea064c2b7837f0b860d242f240df80ca04a4096958302f20024078819109a208142d180df0c3e257409288b7031a2294194851d04ea22840c7412d8d561ab409a81e109ce183a092c65906fa134410285a30e7a2574458811781fe170c07bc2750325037e09480652b0605e400482050b4603c40c8873d07da0bac2b7872904c6072c1fc8457031a02d415593c504e2159472a40b583b6081413a891b032602d49854065801203c40c884d1040a168c0a780df00ca215c44182f103c204a432382eb052a096c0c640f18012081400381bd0b4603c49c9806481e30814ac195cb04ea05e40c681930ade170c1bd88850bad019610280090b4605e4398812900ca037c8c1811680cb04a410280090b460ab40a7873103ba13b4aed80f1266e04d40c781e1256e132c32b836305e2075c7f1812300ca22dc21680f706aa227c452829f0d11045e10285a3029e064417480df09a2027c430919506c6200430f81e105d60a5410c91a281e3072c0ee84ed07064e841e183c70055033606683ad02490196102873100ca053a06fc20503220ba43cc40ad82c6468492e40578c4e08fa005c173001203c406f8057001628d421680ad03d24b3408b82751681045e0f480f1014202b40e6830a81e3037c02b800b146a33bc26f8753218210b42c98017148a02b439781e9140e2b3c56885a30b8214bc3558d0929d21a0441186791bae068202bc0df001628d4a8980df000e008c056800b146a005c52281e90ade015c15e8b811706132c89284ed159609d48d6405783d2037c0058a35002e29142b78023015a01ac92a80571d8a168c14740ad81be002c51a87532182037c0038ad703d2073406f800b146a005c5228007025a09d45a280bb0466223c3c380db01422e4a005c0df000e291c056800b03d227fc3518008815b002c0f480df000e04b4104836f251e1ffc1a080f08017002c06f842d01be001c52380ad022e06ec5c585a302c1045e0568a4503d2074c08b8172815b050c06f93910986059c0b981e903a60e2405681470b464f320b3c1e903a606ec1f98b8a82c307a40dd81d3071229140d385028287037c1c480070286013a0a3c1e917de00220a1c0df03ba4304276870f0285002e0b981e901be001c0e9800b04a63a841658ff2801707a406f8007028e3b4c3fe888b00162cdc00480a102ce058456b4167a726037a0b0c1e90d46168ca5a8aca828f0c4c06f838928524f720a1d5f9240104662618cee81bf07a406f820b0286046452341438286037c52081d502e61cf41f682b5148a4b3c3e1924b270628c426183811479050e06f8a168233037c50b8a4103aa05cc2e1855d14710426196806681bf09d406f82b50211037e52081d501be28d4522810902e62904261873d07da1bdc30f83148213290406f8a4709a2002206fc1731482492c430880104ea28d47698f89148205cc13a8a35240a492c430880101be3b4c189804f23ea54a455140df948205cc9258861100209d451a8ed3056a) (ReplayFast.packedGroup 6 0x3b042308eb30aca394c0f580490ab6172430080bc8117022c0368a2e81fb077c2b780650cee28941f38eba80cb001c51780fd01fe077c02b89fd00ca002207fc56f03bd03f6b15820a81ef3cf47a2821b1c4903d60ea805681d72ee438140d9950a168c14040d181d6082a066c1b7063e055a062c2751981005600a902a816b4e6468f871f07ed026e12883ad0526176c1bc408788e2042203acbc5123d01461338e2a802301ac041809b23d6026c13a83d324aa00440188ec50106021c0db800700a205dc2d181aa80a30f4c92a809b000200440188ec500a20ca40418087036e0e241568007018a382403a80b4818b3b1404c80d90efe472405a80bb2366295205acb5d0b462d4a008c3d30021026e043808300360f4c282801100ae01fc0db81d3001201942d18a13009e3fca043c3d324aa020c2b9809b1d8e02d401980311d8a0a94062820b066e021c00d805703a61cec2b983d324aa00cc0188ec5000e03a49378b1112d22a7c59b849503fa03442ec9155155209140758eab2662102a062c57307a6495405a803300623b1404d8ec700a2020c003832900021b4c13a805714ae03a43e18a2e816b02d4041409b8106026c05ac31323d60c9c00d409b8ae6014415683d324aa00cc01882e305be3b1471f8e251ce6152401a80f522ed014603583d324aa026c01983390002020c005850500a201fc1b8962b142501461e9806b24aa026c01983390002002c041800700a203a41b8962b02a501461e9808324aa01ac04d80330672004400380231d8a015c3a9873700a209d45179571039a430450a409b81060c4c8f58f88811302a47df406b80d6015a041c3d3006d013e189801b0642002c01d804f01ee4e94065404f80360c8407f403b80360c840058129062622b4041820b007608dc06682450196193c90c403b841604a4041859300760c1c061403b840e0c3414b83ad08c5006e02b808903aa02d400d8a750012026c42b8819007616cc1f680fd018a0414a46811d1ca900ee0448057016a00ec004804f14ea13440ea809b0c8e079c07e80c50aba4b3c3828a1d246a37c461193250afe0cac4f4845b0252549a027c0b50112002402b81d503ce048c04d84d101fa03142ae92cf0e0a287491a8df1009d048e05a8a74820b168c04c841681b301ac06c40b5856a00ea053c7310b46135c05a4089803629ba041c139027a0eb492f403b81fa006c539856f007629bc02b8a69162a020c004403b803629bc004801b14e6083407e856f05d2015c04191e124b24b3c01d8a1c8107134c2688a0300f229d201dc0570076002400d8a73041a03f42b782e9018a0084041925b077a48a419b912f00f20fa450184d30146028496181a51e021c1425594e08107031407e859b0b4223e447a8057003629cc106856f05d20ed453593832926048cabe865710b2216c2df8079074a20d43c284d301460a6405080b9035202dc034834f02e901c62b78e650e0e079201dc0fd003649547238279007605340538bca8077006c537801b041a0ba492a8e4704f2144ca4988590e0e2294348902d02aa3aea00dc03b0036055453240658b46109a01dc01b011201c413c806508da11ac576800b0012001c01d808280cb002400d808900e209e40038ec1020a052426b806502dd041600d80fd00e2022413c8a73020a002400380c4820b06047624089803603f4038808881c7359c7154089800e002404480311846008a044ca650ae2020e0628ec480e3495400dc009085a03f40038a75000e038c00d80710b4658a44478083039e1074099408381c629b400380e3003601c41f58a6880e32fcc0388be517be1cc4082401ba726006c9f3800701c619d404482d708d6191c31b83e70106002c1848c33281204c2044d3930036128c3a682d7010a022410593250d3e511402d401b8b261d34071801b074211ac105842d0a2e054409a401b8b26082cab581b3085a4e4c3a680e307ce0e842e981252832101caac827300363492092c20b000e19d409a861f024a20740508056826b174c1489325256904960be8aff15e614bc57b40e3824a04d40be800701c6062426f842d0372058c3c091c510ca05c493e916d0ca904d60928365000e015c53a8a0301420c2c2168a68825b31b4176412589c6327c3878ddd272229cc003830514ea001c2c980c50016189c7c4833908ca433a091c2d9061e29ca08ec463041504661cb839e822f191c005410985ce417c00540ff8252002a07bd39f006d03c6164812281bf0b7c5e840c385ca0504005405381960e5c1ca80530186002a065c62d05da002a05ac341111e22ec93b407f957a001c55a405780ae06f4032815f01e20b5406582050322478442d888b00fe053c15a8179046603da03fc057037a03c40c88389056a037a02bc205001203c40c8806507da032c02b86c50b4601fc2798de304ea049405a40f1800e06f403f806502be03c41b8800b04ea045c0c940f1800e06f403f801702f2002410285a300ae04d4032815f253616c40eb88b9085a222c9ce81f280ff002402b813500ca057c03f814e81bf053c065827f1185032e02b813500ca057c26484cf0322001c0de40b580ae04d43558065050e081439e815f18ee340442a844701fe194c05a81790e9e406c43586a101960cbc909800a816b196432b818d2302063a02bc20501be)))) (q (q (ReplayFast.packedGroup 6 0x4e001948d00020b3c15b8e14801b000c16880468007000c005802f001a11c4015400d8046004c006802f8046000c0058395005e184c238808a805f004c00180430071008e001800b004611c401580030016008c2388c69005d00ae03480a08047004c001800b011e010c01140138006002c015847100d2004c050c0a5059e01ba009c003002600ac309847100160e54045c02f07b209ac06f402b8026000c005802b23d6032c1f6810308ce1a7c038846d058e09d412b80b507f630a40ed92e32cc61c446998a0a8057004c001800b0072016ca46802a80b70e5c17d83d904da066a01cc0030016008e054806e8027000c005801308e2008c1058463005f01bc167807c8027000c005948d002600c4105846300572e9c0374013811e000ea468013000600ac16f846b23d609d40378e2b0f220c2402484f903fa308c0108d470422098c95886cf08a100ae001802b00de0b74009825501de0e24156948d04a209d41ec800500fa395400a8e4f068a223401a81150f5a21bc3f8851f06ee1a040b48227008900ae0018013001b47ac065869f04ea0124081948d04aa38ac3c884f902f6008404580a28007000c16f82dd0026094410582590036095401f82ad00de00348e882fb18da4c940159529278a4e4c2398055057d00ae16f9325041609ac13691d104a2089c89780930e9a128c02d400da91a001403e8e55068a00d4446857b0f4e1ebc8af8793234e08ec006882e8007004c12a82ad00560b840018169274a308c232803b00ce029411490cb217215241dd4003802600ac3268013044e5234015846b06120b84715879100de09542bf92830006450c232877d07f6019c282822903e20ff2015d48d1c5601bc12a82ad0196040c0bd846d044e0c2437b857f27ea1df40338c1f005e08a48658c712161004e156948d00560e2401c80a105ba0b7c009912d01de07ec037807d002a37dc3d6816d166102860158275291a0d5c05b82e10c8e3c64170948d1c5607f48f5804929ba1e441088d4704c6525c05080bb2562044cafe40b7a91a00ac13a8e2b23d600e406580b70252032ca46846d2a8e0a2c18440b78e9e11ba015d48d00560b7489682ad05be00c407781fb0f5e1e4c08e806f00fa54f46fb402b841600aca468e2b037e118a015c20b05da02dc003948d1c56014423183a9044a11944a7802a816f082ca4683ed00a2095a051c0a31a8d02b60fc839281474ac413180bf042101bea46806e80fb523403e408f8016006ca468321006642fc16886bc8033371400c407d81ee08a41464069858603c2030c061041606dc034831300fa002c18b808f02ad01f61898c2280d301840db820b00d201de056800a80d3082c03081b7056a03a43a78069009201dc03395ff02a60dc46e291f520ee408203bc2b501d21ccc02b80bb02ba043c196815703fe04dc33094a707de1f8c3ee87e10e0a171c42e88830f8e097c03e815304020dc403b407d81ea046c9c3812a80d301840db86670a0a01f41668069012501f60248057017601840db80f500d603743c2885b04160ad43a780e9270e4d2c095815302361a82034c061036e199c19f820b0e9e3102030c0b70e7219dc024850500ae02ec14482cd00c201a410888a129ba0334026820b012614141088057077a033c22c82390146054c0ed83ad06761184aa1406980c2015c02480bb051202dc088810f0e7219dc07a887101da216442a885b064a093c17a8835114a47243c2800b114202e4a3f80dd02ba0264034821f0456195c929826504be1a242e285c700fa00240508153251603a431286210f4217240a2876508fe112c09540618a0a024c18980b700ae012405d8289059a19dc28283ed01ea02f410883bd24b611640ab8337066a07fc0638257072a004c11a825f0f8a1f243ef878726ea03740978061128a033c1d18026818f012402b80bb016e1ce407a80990042036c9aa80e90736131c0978827025502f618980b700ae012405d8289059a14141f680f510e2215442d91c90f0a51fc06e8099017a36bc12f40bd81ea07fc111815727f6496c0ae40b780921414119888f110a1e1c8e4805723ce520c11a809907da095a056c32f1845027e13a8048809713540e886270096068c0a58319054d012e313804b1282124c0cb408b8306015a038c00707da11c41ef404980920ad451780090416012400b805703be28a42d180f505b615743cc84d10e0e216406a87df0c3e250c50c807113fa0a649ab81a905f101c6105804903be168c00b8a2901ea134406a861f12861574382809f07da57fcac1800b00e20d9c50d407183b605641c78cc11caa0394177893e8093012451640659846002a024c00900ca024c33b8065015a289402480570416077c2b78a2905b628bc07a808b018e289c9258855108601ac50f80390e6e0ef492d82f500e2187c7a88d391436042c24340ad8092015c10581df0ade019451482db145e03d4045901b018e289c92c85a10b7e16f438288e911da01a403187372afa01e44fe80a1014634040ba80b7250d022e26184c505461ad45134065809201ac50f8065085a288a032c1df00ae082c05683eb13fa08c451340498cee01240088a1e809301240ef856f00ca28a402b8391144501260ef856f00ca03f41f383bd08320f4c74f800907da3b142d1859b008a16840458e09082a) (ReplayFast.packedGroup 6 0x7e00c800f072e43041ca800d055a00ac160812708da4b8c37c91332276017404983f104ad003e0078251003e006400682ad2c7202bc049401f8032003c083800d055a082c19880b101560bec1808207003e1194160400f803200341d1811d004201c4090846d004a000c1568467001e095c017802707c201d2017c003055a091c04a89f3203a151c1e7402583ba0f8419d4021801a00840ca4019804a11b400c402580320094006802188d60016001902b01120e64002822305a63cba00cc02f19de0e5c012800d00420cb415a8039003211c419e403998660ab400a8d1f07f500860178cef072a009400682ad00720cd42708e4f282209d401e92b10dee47a404b802103e900f6125914e807300bc1cb8395004a003415683351c9e504400a82fd00721bdc67391e9012e126c35980e727ce0eda01cc2ad19de4ac4125865e802b000c8158b71030e0ae400a402f804a00341568339056a006c006941120560dac50a4025804a11b4012800d00720ab4015802e8073009400682ad18d200be23582c080570f64135826d02310096015802519de00bc1968093044e595a017c02500560e5400682ad066a0c041a940258056094400682ad0416008c15a833105f6081c001803f004a003a015c00d055a04741cb802b065a00bc48f847110a60852017c003065a003c1cb8395005e1a5467780932cae0244062402f855a45e4a228d4a80570474677800d0056016c017800308e2119c0078071201246049588371125900be233856508e2000c00782ad0576402437b8fc107f653245758ae70ade124c179804b01ad00ae08e8cef072e0e5400682ad066a0bec18091d705822dc4001846507c243fc1088d470746024c2b7827504ae04340bf81c907e249f41e78bcf1811008e519800c802b383c1118f2e80274f9c01f822700b10036a4680030016003416e82e316c6004c12880f31caa37dc0c38015000a180c0118275008601c40018049030e07bc069802b0ec600ba015c0030ad6080c7d1402381e640ac105824100460ad4094857e8047082c0798243048204a4020902b05c60b7419b802b0afd004e001800b001a0b8c16e80131caa40ac1a281870f9a0012009c00d04ae00f4083801304ea0e540d882ae8027000c006800b04ae041c17182dd0416004c15a9325115e15fc0074013801a002c12b803d020e0b7401c80c9002600842bf40138006003a006c00b001a09440798e551bee004c16f802304ea0024021c003082600be9918f128047004c005800d04a203cc10582b10482191c005864d00160b7c815857f0c9e497c1a883368027003400580f31c9e008c0798005002a09d41cb832f065201240098f510e361bc4029808d25b9008e001800b001a03cc00a82511bee40ac72a820b0482008c03c86f71bf2104c8348f128047082c13482430482006c00580f3000a0bac1288df72056393c189857f24be065426180230cee0cac9e2851f113620fc021806b005d010e0018e0f260238e2017c8c30941008e1758011066e2a1414b83a30086009a006c00d0016008c12b846b19de0ca41978397072a09d42a8803f0c9a45cc0708465005e35fc1b9870d027e393ca0892b0805f00fc251822707ca0acc5704023801a002c001820b0aa2095c235803f001e0b7c326864701c2119431e83f504fa00e419b80c9060215fc055801e801b002c1758257001a0964105828507b20ca47278015000a0084009c02f00063e8c0ff8a56801b000c12b803f001e0c4c02482750036008c00680130f6e1ff48d18047008a4e4c2af825c808f000c80890130da603a4769805680470ad438d806d025a0342009c0030626012413a801b0026008c12b803f001e0bac006804506564c949ad8093278a5524b2b805508e501160968e4f002a0014017c6811579004e001800f04ae08bc00981fd0e3608b403640238006012413a801b04ae00fc00783130a0a001c0068013272604b47278015000a1a0403f401380064044117901303fa1b4caa480e9153e00245f78056801b4f942bf9477241e4c9419b4003800600c40114003802611c400680030185004e006800302110036006800b000601bc017832f056a004c128864705d6041c01ac03f094603242bf4013801a004a017c00b000652340098251007e00bc01a810701565784175846501c24df477f801f00870f8402f4035a91a0d1472a803f00de000c2518227019200d42368467004230cc15983fb19de37e41378044806b0b5c03d8227291a39542bd854900de002c00182eb00fa11ac01a87d1282230cc08a840f008a08a4735402f802600fc128801100de002c0018043094600bc06491730a52008410982750389010e01f82510006041c03c80ab299a5784175846526fa007c01c8275072e0ca408d891880735554105402f807e01bc005800309460b5c11380c9010a00bc175846d00420e8423383e1068e024c677857e805f0b5c042822709460c4c2a8864d08d618f412683e104ee3734677801b041e09bc13d926f01d5004e12b800b01e6004c09480030181004ea468e551bee49243d5887b0f5a21bc005800300260b8c00a8005005e241404e402fa91a001472a867d00dd004e2a4806f000601f40b68a07155e0272006c01300de11c400640138006004c1148f56805734e417b402387da001c001808702b5)) (q (ReplayFast.packedGroup 5 0x260078e2b002a004c038801303fa002c00791eb001239b41248093094600b46e640098016003c8f580190b86164c1ab8257046a09843e491c910ba221411987cb00120a7407a829a80275234009401b9a8e015c22892b08027002c00791eb013e0064007800b0026027c7158e6d019630a438895ff23d60e2c71581fd217e30a4396928b0f2211ac13192b106121b5c6c14013a91a006c005800f23d6027c2c984650aa2030c309846b01260c2410b800900260d5c12b8411082a00fc00f401b801e032a00cc0470359005604f800a801f164c002400b801e164c000804d001a164c00080650015003e0058593056a000407d8e2b008a42fc020800f070e00d4032400f8b26000485f80fb0036002c15a91f5001e0db41b58a6300562852007c5930002032c08b800b801e00ec2c98001004a002c007807901da0064174801504a2024c0108033070e006c0a080cb06da010c07c92b1003a36f410a40218b26024c05183bd0072417c238813a8033164c000804d0016003c0ee801501f638ac01383870282350c02140158b260052007c5930016000400785930016000400d80fb001a42fc022835f0046000c1b5836d004215042bd823b22be21e44d485a480170064005404784b20182022c0510091010e156809b009101062318048807f09640bf403d84b213e201cc2ad0cbd00d6156810080675524024402f855a53d2016c2592a9d00aea9480488007000c7ea402784d60122012c0031f91008e0018fd68043000c7d5401f80063fe200cd48d00060004105805100360ab471583a904da026400c816900f2013c08f80331f56029406581ed00ae00b40e98063015a11943ff8fcf0f0e21fc04080da803342fc00d8019074a22b419383612c6a410453040198f22000c7ea8fab00660ea485f8259044e3f3444c87bf10160f840098fcb000e18bc5b0857f006a3f3c23a8df123a90056000820b009a01441d4400f809a0036190801a80035234000800d0022005c041400d801a0054276800e802b001401b8cef000100360028037000a001c542800d059a00542d18a76802b000c7209011200e3f9c1b880b28003001401b80232726003401182b500360054035800106d60db450a4015800a008c15a800d055a465c0008a05150a0b3402b80a70501003e01b8005a91a003400c800f000a007c083839500420ab40da846b003a183c69480148043041c1cb8395055a094401594cd23ae07f4b1584650aca09d403c80490e1a518c6a382632562114c10840058032007c083800f001a0ab4160802b0009007e00c801f08e23c6200fc019001e0e54006801f000a0e8c23683e1038d) (q (ReplayFast.packedGroup 2 0xdc00380d88017001492a8001001600447158003205a292c8f5809f1cda00a2001c2cd2a66000a005c065000300c40004009806e00160028009001e0b14026400980160014007809f23d630a494595ff0e5a38ac3c8803d03fa006c108400587ce004c00a800900161d3c2c9800500e6038a00ac00b00ee) (ReplayFast.packedGroup 1 0x200140058007002200bc0014007800e005c0044007800a0004005800d00ce01ac166823d0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33882 : (runProg 6 (evenMask 217) (s33882,get4 s33882 0) p33882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h12 h20 h76 h82 h84 h86 h88 h94 h98 h102 h104 h106 h108 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R Z7281 u82 82),(R u1 Z3 1)⟩,⟨(R u20 Z923 20),(R (R Z4909 u12 12) u76 76),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1912,(R Z5760 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z6723,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,Z7619,(R u1 Z206 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5018 u12 12) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2212,Z5999,Z2212,Z2212⟩,⟨Z3085,(R Z6824 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4087 u12 12) u76 76) u102 102),(R Z7791 u116 116),(R u65 Z437 65)⟩,⟨Z1375,(R Z5148 u102 102),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z6978,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,Z4710,Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5542 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6483 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3393,(R Z7160 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7332 u94 94),(R u65 Z28 65)⟩,⟨(R u20 Z979 20),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 Z2004 104),(R Z5795 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2966,(R Z6743 u108 108),Z2966,Z2966⟩⟩,⟨⟨Z262,Z3858,(R Z7641 u94 94),Z262⟩,⟨Z1280,(R (R Z5042 u12 12) u76 76),Z1280,Z1280⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6035 u82 82),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6854,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z492 106),Z4175,(R (R Z7847 u108 108) u116 116),(R u106 Z492 106)⟩,⟨(R u20 Z1405 20),Z5179,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2515 49),(R Z6219 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4747 u12 12) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5585,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2765,Z6588,Z2765,Z2765⟩,⟨Z3464,(R Z7184 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3732,Z7426,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u86 Z1051 86),(R (R Z4975 u12 12) u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5826,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u106 Z3003 106),(R Z6762 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R Z7680 u108 108),(R u15 Z320 15)⟩,⟨Z1298,Z5094,Z1298,Z1298⟩,⟨Z2347,(R Z6089 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z6878 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1456,Z5423,Z1456,Z1456⟩,⟨(R u49 Z2542 49),(R Z6250 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R Z7052 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4821,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,Z5704,Z1799,Z1799⟩,⟨(R u63 Z2814 63),(R Z6656 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3525,(R Z7223 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7580 u94 94),Z141⟩,⟨(R Z1151 u24 24),(R (R Z5000 u12 12) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 (R u98 Z2167 98) 106),Z5871,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u63 Z3037 63),(R Z6788 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4034,(R (R Z7723 u94 94) u108 108),(R u88 Z382 88)⟩,⟨Z1324,Z5128,Z1324,Z1324⟩,⟨Z2377,Z6135,Z2377,Z2377⟩,⟨Z3203,(R (R Z6912 u82 82) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),Z4539,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z5510,Z1503,Z1503⟩,⟨(R u113 Z2633 113),Z6316,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3322,(R Z7113 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z793 79),(R Z4871 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5731,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨Z2870,(R Z6692 u116 116),Z2870,Z2870⟩,⟨Z3577,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R (R Z7286 u82 82) u108 108),(R u1 Z7 1)⟩,⟨Z961,(R (R Z4913 u12 12) u76 76),Z961,Z961⟩,⟨(R (R Z1920 u97 97) u102 102),Z5777,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2930 49),(R Z6728 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R (R Z7624 u108 108) u116 116),(R u65 Z226 65)⟩,⟨Z1241,(R (R (R Z5023 u12 12) u76 76) u102 102),Z1241,Z1241⟩,⟨(R Z2237 u108 108),(R Z6011 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3092,Z6828,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4109 u12 12) u76 76),(R Z7811 u108 108),(R u65 Z449 65)⟩,⟨Z1388,Z5153,Z1388,Z1388⟩,⟨Z2467,(R Z6186 u82 82),Z2467,Z2467⟩,⟨(R u63 Z3242 63),(R (R Z6987 u94 94) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z712,Z4726,Z712,Z712⟩,⟨Z1606,Z5550,Z1606,Z1606⟩,⟨(R u113 Z2733 113),(R Z6511 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3399,(R Z7166 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R Z7349 u94 94),Z35⟩,⟨(R u20 Z986 20),(R (R Z4962 u12 12) u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z2010 104),(R Z5805 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2983,Z6747,Z2983,Z2983⟩⟩,⟨⟨Z275,Z3862,(R Z7657 u116 116),Z275⟩,⟨Z1286,(R (R Z5046 u12 12) u76 76),Z1286,Z1286⟩,⟨Z2318,Z6055,Z2318,Z2318⟩,⟨(R u63 Z3126 63),Z6859,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4370,Z7851,(R u106 Z504 106)⟩,⟨Z1421,Z5184,Z1421,Z1421⟩,⟨(R u113 Z2525 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z7032,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4754,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5654 u102 102),Z1765,Z1765⟩,⟨(R Z2778 u22 22),Z6596,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3489,(R Z7189 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R Z7465 u116 116),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R (R Z4980 u12 12) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2095,Z5834,Z2095,Z2095⟩,⟨(R u106 Z3008 106),(R Z6768 u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,Z7684,(R u79 Z340 79)⟩,⟨Z1302,Z5104,Z1302,Z1302⟩,⟨Z2352,Z6100,Z2352,Z2352⟩,⟨Z3185,(R Z6884 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z620 15),Z4470,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1470,Z5460,Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z6272,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),(R Z7079 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4830,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1812 u97 97),Z5714,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u63 Z2826 63),(R Z6663 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3542,(R (R Z7227 u82 82) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3771,(R Z7587 u94 94),(R u20 Z153 20)⟩,⟨(R u88 Z1158 88),(R (R Z5004 u12 12) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2172 106),Z5957,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3051 127),Z6809,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4061 u12 12) u76 76),(R Z7728 u94 94),(R u88 Z393 88)⟩,⟨(R Z1338 u82 82),Z5135,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2384,Z6147,Z2384,Z2384⟩,⟨Z3214,(R Z6916 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z671,Z4586,Z671,Z671⟩,⟨Z1510,Z5522,Z1510,Z1510⟩,⟨(R Z2645 u116 116),Z6416,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3335,Z7117,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4877,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z5747,Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6704 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3591,(R (R Z7247 u82 82) u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R (R Z7290 u82 82) u116 116),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R (R Z4918 u12 12) u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1933,Z5782,Z1933,Z1933⟩,⟨(R u113 Z2943 113),Z6732,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,Z7629,(R u65 Z237 65)⟩,⟨Z1259,(R (R (R Z5027 u12 12) u76 76) u102 102),Z1259,Z1259⟩,⟨Z2247,(R Z6017 u116 116),Z2247,Z2247⟩,⟨Z3096,(R (R Z6834 u94 94) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z465,(R (R Z4118 u12 12) u76 76),(R (R Z7834 u108 108) u116 116),Z465⟩,⟨Z1393,(R Z5157 u102 102),Z1393,Z1393⟩,⟨(R Z2478 u40 40),(R Z6199 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),(R Z6991 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4738 u12 12) u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),(R Z5556 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6532 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3417,(R Z7171 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,Z7371,(R u1 Z40 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4966 u12 12) u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2063 104),(R Z5809 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2990 u42 42),(R Z6752 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u86 Z290 86),Z3873,(R Z7664 u116 116),(R u86 Z290 86)⟩,⟨Z1290,(R (R Z5050 u12 12) u76 76),Z1290,Z1290⟩,⟨Z2330,Z6071,Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z6869 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4406,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5189,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),(R Z6232 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R Z7040 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4764,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1785,Z5661,Z1785,Z1785⟩,⟨Z2790,(R Z6611 u108 108),Z2790,Z2790⟩,⟨Z3496,(R (R Z7197 u82 82) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R Z7483 u116 116),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4987 u12 12) u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2107 u42 42),Z5858,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3013,Z6775,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3974 u12 12) u76 76),(R Z7701 u94 94),(R u79 Z346 79)⟩,⟨Z1306,Z5110,Z1306,Z1306⟩,⟨Z2362,Z6107,Z2362,Z2362⟩,⟨Z3194,Z6899,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z632 15),Z4502,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1492,(R Z5473 u102 102),Z1492,Z1492⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6282 u116 116),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u127 Z3298 127),Z7101,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4851,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1817 u97 97),(R Z5721 u102 102),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2846 127),(R Z6675 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3559,(R (R Z7233 u82 82) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3793,(R Z7602 u116 116),(R Z189 u76 76)⟩,⟨Z1168,(R (R Z5009 u12 12) u76 76),Z1168,Z1168⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5966,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u127 Z3062 127),Z6814,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4070 u12 12) u76 76),Z7770,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1357,(R Z5139 u102 102),Z1357,Z1357⟩,⟨(R u106 Z2393 106),Z6155,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3225 u94 94),(R Z6941 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z690,(R Z4614 u102 102),Z690,Z690⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨(R u20 Z2666 20),(R Z6451 u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3352,(R Z7124 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4894,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z5751,Z1885,Z1885⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6712,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3602,(R Z7264 u82 82),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z7296 u94 94),(R u65 Z22 65)⟩,⟨(R u20 Z972 20),(R (R Z4953 u12 12) u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6737 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z3847,(R Z7635 u94 94),Z247⟩,⟨Z1265,(R (R Z5032 u12 12) u76 76),Z1265,Z1265⟩,⟨(R Z2263 u42 42),Z6027,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6838 u94 94),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4146,(R (R Z7843 u108 108) u116 116),(R (R Z483 u12 12) u42 42)⟩,⟨Z1398,(R Z5164 u102 102),Z1398,Z1398⟩,⟨(R u104 Z2500 104),(R Z6211 u82 82),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3253 127),(R Z7013 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),Z5577,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2755,Z6580,Z2755,Z2755⟩,⟨Z3452,(R Z7176 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R Z7392 u116 116),(R u65 Z63 65)⟩,⟨Z1038,(R (R (R Z4970 u12 12) u76 76) u102 102),Z1038,Z1038⟩,⟨(R u104 Z2074 104),(R Z5815 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u106 Z2997 106),(R Z6758 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z305 15),Z3877,(R Z7675 u116 116),(R u15 Z305 15)⟩,⟨Z1294,(R (R Z5054 u12 12) u76 76),Z1294,Z1294⟩,⟨Z2342,(R Z6083 u108 108),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6874 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5418,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2536 113),Z6243,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z7045 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4814,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,Z5686,Z1789,Z1789⟩,⟨(R Z2800 u102 102),(R Z6619 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3517,(R Z7218 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R Z7573 u108 108),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z4991 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u106 Z2113 106),Z5864,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3025 63),Z6780,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4002,(R Z7711 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1311,Z5116,Z1311,Z1311⟩,⟨(R Z2369 u42 42),Z6120,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3198,(R (R Z6906 u82 82) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R Z4518 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),Z5487,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),Z6291,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z7105,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z786 79),Z4857,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,Z5726,Z1828,Z1828⟩,⟨(R u127 Z2852 127),(R Z6683 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3566,(R Z7237 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3810,Z7608,(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5013 u12 12) u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2192,(R Z5985 u94 94),Z2192,Z2192⟩,⟨Z3073,(R Z6818 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4079 u12 12) u76 76),(R Z7787 u108 108),(R u1 Z423 1)⟩,⟨Z1366,Z5144,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u94 94),Z6973,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z695,Z4678,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5537,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6474 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z879 20),Z4902,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1894,(R Z5756 u102 102),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6718,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3615,(R Z7270 u82 82),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R (R Z7283 u82 82) u108 108),(R u1 Z4 1)⟩,⟨(R u20 Z924 20),(R (R Z4910 u12 12) u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1917,Z5765,Z1917,Z1917⟩,⟨(R u49 Z2921 49),Z6725,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z7620 u116 116),(R u1 Z213 1)⟩,⟨Z1235,(R (R Z5019 u12 12) u76 76),Z1235,Z1235⟩,⟨Z2215,Z6000,Z2215,Z2215⟩,⟨Z3086,Z6825,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4098 u12 12) u76 76),(R Z7795 u116 116),(R u65 Z440 65)⟩,⟨Z1376,Z5149,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6175 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6979 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,Z4714,Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5546,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),Z6490,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3394,Z7161,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z7338 u108 108),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R (R Z4958 u12 12) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2006 104),(R Z5802 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2972,Z6744,Z2972,Z2972⟩⟩,⟨⟨(R Z268 u22 22),Z3859,(R Z7642 u94 94),(R Z268 u22 22)⟩,⟨Z1282,(R (R Z5043 u12 12) u76 76),Z1282,Z1282⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R (R Z3123 u108 108) u116 116),Z6855,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z495 106),Z4178,(R Z7848 u108 108),(R u106 Z495 106)⟩,⟨Z1407,Z5180,Z1407,Z1407⟩,⟨(R u49 Z2518 49),(R Z6220 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z7029 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4748 u12 12) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5595,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2767,(R Z6589 u116 116),Z2767,Z2767⟩,⟨Z3465,(R (R Z7185 u82 82) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7429 u108 108),Z88⟩,⟨(R u86 Z1052 86),(R (R Z4976 u12 12) u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5828,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3004,(R Z6763 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R Z7681 u108 108),(R u79 Z328 79)⟩,⟨Z1299,Z5098,Z1299,Z1299⟩,⟨Z2348,(R Z6091 u116 116),Z2348,Z2348⟩,⟨Z3175,Z6879,Z3175,Z3175⟩⟩,⟨⟨(R Z562 u76 76),Z4458,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1464,Z5427,Z1464,Z1464⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z7060,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4822,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1800,Z5706,Z1800,Z1800⟩,⟨(R u63 Z2815 63),Z6659,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3536,(R (R Z7224 u82 82) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3765,(R (R Z7583 u94 94) u108 108),(R u20 Z147 20)⟩,⟨(R Z1153 u24 24),(R (R Z5001 u12 12) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2169 106),Z5872,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3045 127),(R Z6790 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4038,(R (R (R Z7724 u94 94) u108 108) u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1330,(R Z5129 u102 102),Z1330,Z1330⟩,⟨Z2378,Z6136,Z2378,Z2378⟩,⟨Z3208,(R Z6913 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),Z4542,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,(R Z5512 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2634 113),(R Z6332 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z7114,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z794 79),(R Z4872 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u98 Z1848 98),Z5743,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2880 u40 40),Z6693,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3578,(R (R Z7244 u82 82) u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R (R Z7287 u82 82) u116 116),(R u1 Z9 1)⟩,⟨Z962,(R (R Z4915 u12 12) u76 76),Z962,Z962⟩,⟨(R (R Z1922 u97 97) u102 102),Z5778,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2932 49),Z6729,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7626 u108 108),(R u65 Z227 65)⟩,⟨Z1242,(R (R (R Z5024 u12 12) u76 76) u102 102),Z1242,Z1242⟩,⟨(R Z2238 u108 108),(R Z6012 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R Z6830 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4110 u12 12) u76 76),(R Z7812 u116 116),(R u65 Z452 65)⟩,⟨Z1389,Z5154,Z1389,Z1389⟩,⟨(R Z2475 u40 40),(R Z6187 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3244 63),(R Z6988 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z715,(R (R Z4733 u12 12) u76 76),Z715,Z715⟩,⟨(R Z1627 u24 24),(R Z5551 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6519 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3412,(R Z7167 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,(R (R Z7350 u94 94) u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z990 20),(R (R Z4963 u12 12) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2029,(R Z5806 u102 102),Z2029,Z2029⟩,⟨(R Z2986 u42 42),(R Z6748 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z281 86),Z3864,Z7658,(R u86 Z281 86)⟩,⟨Z1287,(R (R Z5047 u12 12) u76 76),Z1287,Z1287⟩,⟨Z2319,(R Z6059 u94 94),Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z6860 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4374,(R Z7852 u116 116),(R u106 Z505 106)⟩,⟨Z1424,Z5185,Z1424,Z1424⟩,⟨(R u113 Z2526 113),(R Z6227 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z7034 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4756,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1770,Z5655,Z1770,Z1770⟩,⟨Z2781,Z6600,Z2781,Z2781⟩,⟨Z3491,(R Z7190 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z113,Z3745,(R Z7476 u116 116),Z113⟩,⟨(R u86 Z1059 86),(R (R Z4981 u12 12) u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2096,Z5853,Z2096,Z2096⟩,⟨Z3009,Z6771,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z341 79),Z3927,(R Z7685 u116 116),(R u79 Z341 79)⟩,⟨Z1303,Z5105,Z1303,Z1303⟩,⟨Z2356,(R Z6103 u82 82),Z2356,Z2356⟩,⟨Z3187,Z6889,Z3187,Z3187⟩⟩,⟨⟨(R u15 Z621 15),Z4474,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,(R Z5464 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z6274 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),(R Z7096 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z758,Z4838,Z758,Z758⟩,⟨(R Z1813 u97 97),Z5715,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u127 Z2834 127),(R Z6664 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3543,(R Z7229 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3773,Z7599,(R u20 Z160 20)⟩,⟨(R u88 Z1161 88),(R (R Z5006 u12 12) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5959,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u127 Z3056 127),Z6810,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4062 u12 12) u76 76),(R Z7729 u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5136,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u106 Z2386 106),Z6148,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3217,(R Z6921 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z685,(R Z4598 u102 102),Z685,Z685⟩,⟨Z1512,(R Z5523 u102 102),Z1512,Z1512⟩,⟨(R u20 Z2654 20),Z6436,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3341,(R Z7119 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4890,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,Z5748,Z1873,Z1873⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6706 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3593,(R (R Z7260 u82 82) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R (R Z7291 u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R (R Z4919 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1934,Z5783,Z1934,Z1934⟩,⟨(R u113 Z2947 113),Z6733,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3841,(R Z7630 u116 116),(R u65 Z238 65)⟩,⟨Z1260,(R (R (R Z5028 u12 12) u76 76) u102 102),Z1260,Z1260⟩,⟨Z2248,(R Z6019 u116 116),Z2248,Z2248⟩,⟨Z3097,(R Z6835 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z476,Z4134,(R Z7837 u116 116),Z476⟩,⟨Z1394,(R Z5159 u102 102),Z1394,Z1394⟩,⟨(R Z2479 u40 40),(R Z6200 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),(R Z7004 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4739 u12 12) u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5558 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),Z6571,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3418,Z7172,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,(R Z7374 u116 116),(R u1 Z41 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4967 u12 12) u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u104 Z2064 104),(R Z5811 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2991 u42 42),(R (R Z6753 u82 82) u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z295 u102 102),Z3874,Z7666,(R Z295 u102 102)⟩,⟨Z1291,(R (R Z5051 u12 12) u76 76),Z1291,Z1291⟩,⟨Z2331,Z6072,Z2331,Z2331⟩,⟨(R u127 Z3152 127),(R Z6871 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4410,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1442 u84 84),Z5190,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2531 113),Z6234,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),(R Z7041 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4765,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1786,Z5662,Z1786,Z1786⟩,⟨(R u86 Z2792 86),(R Z6612 u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3508,(R (R Z7199 u82 82) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z7487 u116 116),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4988 u12 12) u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2108 u42 42),Z5859,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,(R Z6776 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z349,Z3978,(R (R Z7702 u94 94) u116 116),Z349⟩,⟨Z1307,Z5111,Z1307,Z1307⟩,⟨Z2363,Z6108,Z2363,Z2363⟩,⟨Z3195,(R Z6901 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),Z4506,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,(R Z5479 u102 102),Z1493,Z1493⟩,⟨Z2594,Z6286,Z2594,Z2594⟩,⟨(R u127 Z3300 127),(R Z7102 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4854,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,(R Z5722 u102 102),Z1818,Z1818⟩,⟨(R u127 Z2847 127),(R Z6676 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3560,(R Z7234 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3794,Z7604,(R Z190 u84 84)⟩,⟨Z1181,(R (R Z5010 u12 12) u76 76),Z1181,Z1181⟩,⟨(R (R u106 Z2185 106) u108 108),Z5968,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3063 127),(R Z6815 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R (R Z4074 u12 12) u76 76),(R Z7773 u116 116),Z406⟩,⟨Z1362,Z5140,Z1362,Z1362⟩,⟨(R Z2398 u102 102),Z6156,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3226 u94 94),(R Z6960 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z691,(R Z4618 u102 102),Z691,Z691⟩,⟨(R Z1521 u22 22),Z5532,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u20 Z2667 20),Z6458,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3357,(R (R Z7125 u94 94) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4897,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,Z5752,Z1886,Z1886⟩,⟨(R u104 Z2899 104),Z6713,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3603,(R (R Z7267 u82 82) u108 108),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R Z7304 u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z973 20),(R (R Z4954 u12 12) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1989,Z5788,Z1989,Z1989⟩,⟨(R u113 Z2958 113),Z6739,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,Z3848,(R (R Z7638 u94 94) u108 108),Z249⟩,⟨Z1267,(R (R Z5033 u12 12) u76 76),Z1267,Z1267⟩,⟨(R (R Z2264 u12 12) u42 42),Z6028,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3119 u116 116),Z6850,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4154 u102 102),(R Z7844 u108 108),(R Z484 u42 42)⟩,⟨(R u20 Z1399 20),Z5166,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2503 u108 108),(R Z6212 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7022 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4743 u12 12) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5580,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2756,(R Z6583 u108 108),Z2756,Z2756⟩,⟨Z3455,(R (R Z7177 u82 82) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3727,(R Z7395 u116 116),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1045 u22 22),(R (R Z4971 u12 12) u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2076 104),(R Z5816 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2998,(R (R Z6759 u82 82) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7676,(R u15 Z308 15)⟩,⟨Z1295,(R (R Z5055 u12 12) u76 76),Z1295,Z1295⟩,⟨Z2343,(R Z6084 u108 108),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R Z6875 u108 108) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4430,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z5420,Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3271 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4815,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,Z5695,Z1791,Z1791⟩,⟨Z2806,Z6624,Z2806,Z2806⟩,⟨Z3521,(R Z7219 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7575 u116 116),(R u65 Z129 65)⟩,⟨Z1141,(R (R (R Z4993 u12 12) u76 76) u102 102),Z1141,Z1141⟩,⟨(R u106 Z2115 106),Z5868,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3031 63),(R Z6782 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4006,(R (R Z7718 u94 94) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1314,Z5124,Z1314,Z1314⟩,⟨(R Z2370 u42 42),Z6122,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3199,(R Z6908 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),Z5498,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,Z7106,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z787 79),Z4858,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1838,Z5728,Z1838,Z1838⟩,⟨Z2855,(R Z6684 u108 108),Z2855,Z2855⟩,⟨Z3572,(R (R Z7239 u82 82) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3813,(R Z7609 u116 116),Z194⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5015 u12 12) u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2193,(R Z5987 u94 94),Z2193,Z2193⟩,⟨Z3075,Z6820,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4082 u12 12) u76 76),(R (R Z7788 u108 108) u116 116),(R u1 Z424 1)⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6164,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z6974,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z696,Z4694,Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5538,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6476 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3378,Z7148,Z3378,Z3378⟩⟩,⟨⟨(R Z889 u22 22),Z4903,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1896,(R Z5757 u102 102),Z1896,Z1896⟩,⟨Z2912,Z6719,Z2912,Z2912⟩,⟨Z3616,(R Z7271 u82 82),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u1 Z5 1)⟩,⟨Z936,(R (R Z4911 u12 12) u76 76),Z936,Z936⟩,⟨(R (R Z1918 u97 97) u102 102),Z5775,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2926 49),(R Z6726 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z7622,(R u65 Z221 65)⟩,⟨Z1236,(R (R Z5020 u12 12) u76 76),Z1236,Z1236⟩,⟨Z2235,Z6007,Z2235,Z2235⟩,⟨Z3087,(R Z6826 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4102 u12 12) u76 76),(R Z7805 u116 116),(R u65 Z441 65)⟩,⟨Z1381,Z5151,Z1381,Z1381⟩,⟨Z2454,(R Z6176 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z6980,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,Z4718,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5547,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6500 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3395,(R Z7163 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7339,(R u65 Z31 65)⟩,⟨(R u20 Z984 20),(R (R Z4960 u12 12) u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u104 Z2007 104),(R Z5803 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2976,(R Z6745 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R Z270 u22 22),Z3860,(R Z7655 u108 108),(R Z270 u22 22)⟩,⟨Z1283,(R (R Z5044 u12 12) u76 76),Z1283,Z1283⟩,⟨Z2300,Z6040,Z2300,Z2300⟩,⟨Z3124,Z6857,Z3124,Z3124⟩⟩,⟨⟨Z502,Z4182,(R Z7849 u116 116),Z502⟩,⟨(R u20 Z1409 20),Z5182,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2522 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3259 127),(R Z7030 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4749 u12 12) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5640,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R Z2775 u22 22),(R Z6591 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3467,(R Z7186 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R Z7441 u94 94) u116 116),(R u1 Z91 1)⟩,⟨(R u86 Z1053 86),(R (R Z4977 u12 12) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5831,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u106 Z3005 106),Z6764,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R Z7682 u116 116),(R u79 Z331 79)⟩,⟨Z1300,Z5102,Z1300,Z1300⟩,⟨Z2350,Z6095,Z2350,Z2350⟩,⟨Z3177,(R Z6881 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨Z1465,Z5430,Z1465,Z1465⟩,⟨(R u49 Z2545 49),Z6264,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R Z7065 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4823,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,Z5707,Z1808,Z1808⟩,⟨(R u63 Z2821 63),Z6660,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3539,(R Z7225 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z148,Z3767,(R Z7584 u94 94),Z148⟩,⟨(R Z1154 u24 24),(R (R Z5002 u12 12) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5955,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u127 Z3049 127),Z6791,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4046,(R (R Z7726 u94 94) u108 108),(R u88 Z391 88)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5130,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u106 Z2380 106),Z6139,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3209,(R (R Z6914 u82 82) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),Z4543,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,Z5520,Z1506,Z1506⟩,⟨(R u113 Z2635 113),Z6335,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,(R Z7115 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z810 u76 76),(R Z4874 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1851 104),Z5745,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2881 u24 24),Z6700,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3579,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7288 u82 82),(R u1 Z12 1)⟩,⟨Z963,(R (R Z4916 u12 12) u76 76),Z963,Z963⟩,⟨(R Z1923 u97 97),Z5779,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2935,Z6730,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7627 u116 116),(R u65 Z232 65)⟩,⟨Z1247,(R (R (R Z5025 u12 12) u76 76) u102 102),Z1247,Z1247⟩,⟨(R Z2240 u108 108),Z6015,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3094,(R Z6831 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z455,(R (R Z4111 u12 12) u76 76),(R Z7815 u116 116),Z455⟩,⟨Z1390,Z5155,Z1390,Z1390⟩,⟨(R Z2476 u40 40),(R (R Z6191 u82 82) u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3247 63),(R (R Z6989 u94 94) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4736 u12 12) u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1628 u24 24),(R Z5554 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3413,Z7168,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R Z7351 u94 94),(R u1 Z37 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z4964 u12 12) u76 76),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u104 Z2061 104),(R Z5807 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2988 u42 42),(R Z6749 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z284,Z3866,(R Z7662 u108 108),Z284⟩,⟨Z1288,(R (R Z5048 u12 12) u76 76),Z1288,Z1288⟩,⟨Z2326,Z6067,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6861,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4386 u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1427,Z5187,Z1427,Z1427⟩,⟨(R u113 Z2527 113),(R Z6228 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z7035 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),Z4757,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,Z5659,Z1782,Z1782⟩,⟨(R u86 Z2783 86),Z6607,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3493,(R (R Z7191 u82 82) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R Z7479 u108 108),(R u65 Z115 65)⟩,⟨Z1064,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1064,Z1064⟩,⟨(R Z2104 u42 42),Z5855,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3010 106),Z6773,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3939 u102 102),(R Z7686 u116 116),(R u79 Z343 79)⟩,⟨Z1304,(R Z5106 u102 102),Z1304,Z1304⟩,⟨Z2357,(R Z6104 u82 82),Z2357,Z2357⟩,⟨Z3190,(R Z6896 u108 108),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z622 15),(R Z4478 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,Z5465,Z1490,Z1490⟩,⟨(R u113 Z2572 113),(R Z6276 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3296 127),Z7098,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4845,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1814 u97 97),Z5716,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2837 127),Z6668,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3553,(R Z7230 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3774,(R Z7600 u108 108),(R Z163 u12 12)⟩,⟨(R u88 Z1162 88),(R (R Z5007 u12 12) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5960,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u127 Z3057 127),Z6812,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4063 u12 12) u76 76),(R (R Z7730 u94 94) u116 116),(R u88 Z396 88)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5137,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u106 Z2387 106),(R Z6151 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3220,(R Z6929 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z688,(R Z4606 u102 102),Z688,Z688⟩,⟨Z1513,Z5528,Z1513,Z1513⟩,⟨Z2664,Z6444,Z2664,Z2664⟩,⟨Z3345,(R Z7122 u94 94),Z3345,Z3345⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4891,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1879,Z5749,Z1879,Z1879⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6707 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3596,(R (R Z7262 u82 82) u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R Z7292 u82 82),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z4920 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1944,Z5784,Z1944,Z1944⟩,⟨(R u113 Z2953 113),Z6735,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R Z7631 u116 116),(R u65 Z239 65)⟩,⟨Z1262,(R (R Z5030 u12 12) u76 76),Z1262,Z1262⟩,⟨Z2250,Z6023,Z2250,Z2250⟩,⟨Z3101,(R (R Z6836 u94 94) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4138,(R Z7840 u116 116),(R (R Z481 u12 12) u42 42)⟩,⟨Z1395,(R Z5160 u102 102),Z1395,Z1395⟩,⟨(R u104 Z2494 104),(R Z6203 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3251 127),(R Z7006 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4740 u12 12) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1649 88),Z5563,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2750,Z6572,Z2750,Z2750⟩,⟨Z3420,(R Z7173 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R Z7385 u116 116),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4968 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u104 Z2065 104),(R Z5812 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2992,(R Z6755 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z300,Z3875,(R Z7673 u108 108),Z300⟩,⟨Z1292,(R (R Z5052 u12 12) u76 76),Z1292,Z1292⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6872,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4419,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5191,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),Z6236,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4767,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,Z5671,Z1787,Z1787⟩,⟨(R u86 Z2794 86),Z6615,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3510,(R Z7215 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7567 u94 94),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4989 u12 12) u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2110 106),Z5861,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3023 63),Z6777,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,Z3994,(R (R Z7707 u94 94) u108 108),Z353⟩,⟨Z1308,Z5112,Z1308,Z1308⟩,⟨Z2364,Z6112,Z2364,Z2364⟩,⟨Z3196,(R Z6904 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),Z4510,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),Z5484,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2595 49),Z6288,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3316,Z7103,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z767 15),Z4855,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1826,(R Z5723 u102 102),Z1826,Z1826⟩,⟨(R u127 Z2849 127),(R (R Z6679 u108 108) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3561,(R (R Z7235 u82 82) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3799,Z7606,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5011 u12 12) u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2189,Z5972,Z2189,Z2189⟩,⟨Z3068,Z6816,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4077 u12 12) u76 76),(R Z7782 u108 108),(R u1 Z414 1)⟩,⟨Z1363,Z5142,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u94 94),(R Z6966 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z693,Z4646,Z693,Z693⟩,⟨(R Z1522 u22 22),(R Z5533 u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2668,Z6460,Z2668,Z2668⟩,⟨Z3359,(R Z7126 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4899,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,(R Z5753 u102 102),Z1892,Z1892⟩,⟨(R u88 Z2900 88),(R Z6714 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3613,(R Z7268 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R Z7321 u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z974 20),(R (R Z4955 u12 12) u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2001 u40 40),(R Z5791 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,Z6740,Z2961,Z2961⟩⟩,⟨⟨Z256,Z3849,(R Z7639 u94 94),Z256⟩,⟨Z1268,(R (R Z5034 u12 12) u76 76),Z1268,Z1268⟩,⟨(R (R Z2265 u12 12) u42 42),Z6031,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R Z3120 u108 108),Z6852,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4158,(R Z7845 u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨Z1401,Z5171,Z1401,Z1401⟩,⟨(R u49 Z2509 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z7024 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4745 u12 12) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5581,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2761,(R Z6584 u108 108),Z2761,Z2761⟩,⟨Z3456,(R Z7180 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R Z7396 u116 116),(R u65 Z66 65)⟩,⟨(R Z1046 u22 22),(R (R Z4973 u12 12) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5823,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z3001 106),(R Z6760 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7678 u108 108),(R u15 Z309 15)⟩,⟨Z1296,(R (R Z5056 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2344,Z6087,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R Z6876 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4434 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5421,Z1452,Z1452⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6246,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3272 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4817 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,Z5701,Z1796,Z1796⟩,⟨(R u63 Z2808 63),Z6628,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3522,(R Z7221 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z7576,(R u65 Z130 65)⟩,⟨Z1142,(R (R Z4996 u12 12) u76 76),Z1142,Z1142⟩,⟨(R u106 Z2116 106),Z5869,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3035 63),Z6784,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4014 u102 102),(R Z7719 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1317,Z5125,Z1317,Z1317⟩,⟨(R Z2371 u42 42),Z6123,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3200,(R Z6909 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,Z5508,Z1499,Z1499⟩,⟨Z2619,Z6302,Z2619,Z2619⟩,⟨Z3320,(R Z7107 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z788 79),(R Z4868 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1841 u34 34) u40 40),Z5729,(R (R Z1841 u34 34) u40 40),(R (R Z1841 u34 34) u40 40)⟩,⟨Z2859,(R Z6688 u108 108),Z2859,Z2859⟩,⟨Z3574,(R (R Z7240 u82 82) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3814,Z7611,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5016 u12 12) u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2197,Z5995,Z2197,Z2197⟩,⟨Z3083,Z6821,Z3083,Z3083⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4085 u12 12) u76 76) u102 102),(R Z7789 u108 108),(R u1 Z426 1)⟩,⟨Z1370,Z5146,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6168,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),Z6976,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,Z4698,Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5539,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2712 49),Z6479,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3380,(R Z7149 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z917,(R (R Z4906 u12 12) u76 76),Z917,Z917⟩,⟨Z1897,(R Z5758 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2914 49),(R Z6720 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3617,(R (R Z7278 u82 82) u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R (R Z7285 u82 82) u108 108),(R u1 Z6 1)⟩,⟨Z960,(R (R (R Z4912 u12 12) u76 76) u102 102),Z960,Z960⟩,⟨(R (R Z1919 u97 97) u102 102),Z5776,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2927 49),Z6727,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,(R Z7623 u108 108),(R u65 Z225 65)⟩,⟨Z1238,(R (R (R Z5021 u12 12) u76 76) u102 102),Z1238,Z1238⟩,⟨(R Z2236 u108 108),Z6008,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3091,Z6827,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4106 u12 12) u76 76),(R (R Z7809 u108 108) u116 116),(R u65 Z446 65)⟩,⟨Z1382,Z5152,Z1382,Z1382⟩,⟨Z2466,(R Z6184 u82 82),Z2466,Z2466⟩,⟨(R u63 Z3241 63),Z6981,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,Z4722,Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5548,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6503 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3397,(R (R Z7164 u108 108) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3688,(R Z7340 u116 116),(R (R u65 Z34 65) u97 97)⟩,⟨(R u20 Z985 20),(R (R Z4961 u12 12) u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u104 Z2009 104),(R Z5804 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2978,Z6746,Z2978,Z2978⟩⟩,⟨⟨(R Z272 u22 22),Z3861,Z7656,(R Z272 u22 22)⟩,⟨Z1285,(R (R Z5045 u12 12) u76 76),Z1285,Z1285⟩,⟨Z2313,Z6043,Z2313,Z2313⟩,⟨(R u63 Z3125 63),(R Z6858 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4186,(R Z7850 u116 116),(R u106 Z503 106)⟩,⟨(R u20 Z1412 20),Z5183,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2524 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R Z7031 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4750 u12 12) u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5653,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R Z2776 u22 22),Z6595,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3488,(R Z7187 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7458 u116 116),(R u1 Z92 1)⟩,⟨(R u86 Z1057 86),(R (R Z4978 u12 12) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2083,Z5832,Z2083,Z2083⟩,⟨(R u106 Z3007 106),Z6767,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,Z7683,(R u79 Z335 79)⟩,⟨Z1301,Z5103,Z1301,Z1301⟩,⟨Z2351,Z6096,Z2351,Z2351⟩,⟨Z3182,(R Z6882 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z619 15),Z4466,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1469,Z5441,Z1469,Z1469⟩,⟨(R u49 Z2546 49),Z6270,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z7067,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4825,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R Z5708 u102 102),Z1809,Z1809⟩,⟨(R u63 Z2824 63),(R Z6662 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3540,(R Z7226 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3769,(R (R Z7585 u94 94) u116 116),(R u20 Z151 20)⟩,⟨(R u88 Z1156 88),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5956,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u127 Z3050 127),(R Z6807 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4050 u12 12) u76 76),(R (R Z7727 u94 94) u116 116),(R u104 Z392 104)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5134,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u106 Z2381 106),Z6140,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3211,(R Z6915 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z669,Z4550,Z669,Z669⟩,⟨Z1507,Z5521,Z1507,Z1507⟩,⟨(R u113 Z2636 113),Z6402,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,Z7116,Z3327,Z3327⟩⟩,⟨⟨Z811,(R Z4875 u102 102),Z811,Z811⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5746,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6703 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3589,(R (R Z7246 u82 82) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3654,(R Z7289 u82 82),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R Z4917 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1932,Z5780,Z1932,Z1932⟩,⟨(R u113 Z2940 113),(R Z6731 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7628,(R u65 Z233 65)⟩,⟨Z1248,(R (R (R Z5026 u12 12) u76 76) u102 102),Z1248,Z1248⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨Z3095,(R Z6833 u94 94),Z3095,Z3095⟩⟩,⟨⟨Z459,(R (R Z4114 u12 12) u76 76),(R Z7816 u116 116),Z459⟩,⟨Z1392,Z5156,Z1392,Z1392⟩,⟨Z2477,(R (R Z6192 u82 82) u94 94),Z2477,Z2477⟩,⟨(R u127 Z3248 127),(R Z6990 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R (R Z4737 u12 12) u76 76),Z719,Z719⟩,⟨Z1629,(R Z5555 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2743 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3415,(R Z7170 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R Z7352 u94 94),(R u1 Z38 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4965 u12 12) u76 76),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u104 Z2062 104),(R Z5808 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2989 u42 42),(R Z6751 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u86 Z287 86),Z3868,Z7663,(R u86 Z287 86)⟩,⟨Z1289,(R (R Z5049 u12 12) u76 76),Z1289,Z1289⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6862,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨Z1433,Z5188,Z1433,Z1433⟩,⟨(R u113 Z2529 113),(R Z6231 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),(R Z7037 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4759 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z5660,Z1783,Z1783⟩,⟨(R u86 Z2788 86),Z6608,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3495,(R Z7194 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,(R (R Z7480 u108 108) u116 116),(R u65 Z116 65)⟩,⟨Z1075,(R (R Z4983 u12 12) u76 76),Z1075,Z1075⟩,⟨(R Z2105 u42 42),Z5857,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3011 106),(R Z6774 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z344 79),Z3959,Z7687,(R u79 Z344 79)⟩,⟨Z1305,Z5107,Z1305,Z1305⟩,⟨Z2358,Z6106,Z2358,Z2358⟩,⟨Z3193,(R Z6898 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1491,Z5470,Z1491,Z1491⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6280,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u127 Z3297 127),Z7099,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4848,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1815 u97 97),(R Z5720 u102 102),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2840 127),Z6672,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3557,(R Z7232 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3792,Z7601,(R (R Z188 u76 76) u84 84)⟩,⟨Z1167,(R (R Z5008 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u106 Z2181 106),(R Z5964 u82 82),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3061 127),(R Z6813 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4066 u12 12) u76 76),(R (R Z7731 u94 94) u116 116),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1341,Z5138,Z1341,Z1341⟩,⟨Z2390,(R Z6152 u108 108),Z2390,Z2390⟩,⟨Z3224,(R Z6935 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z689,(R Z4610 u102 102),Z689,Z689⟩,⟨Z1516,Z5529,Z1516,Z1516⟩,⟨(R u20 Z2665 20),(R Z6450 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3351,(R (R Z7123 u94 94) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4893,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1880,Z5750,Z1880,Z1880⟩,⟨(R u88 Z2889 88),(R Z6708 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3598,(R Z7263 u82 82),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7294,(R u65 Z21 65)⟩,⟨Z969,(R (R Z4952 u12 12) u76 76),Z969,Z969⟩,⟨(R (R Z1950 u34 34) u40 40),Z5785,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u113 Z2955 113),Z6736,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z3845,Z7632,Z244⟩,⟨Z1264,(R (R Z5031 u12 12) u76 76),Z1264,Z1264⟩,⟨Z2259,Z6024,Z2259,Z2259⟩,⟨Z3110,(R Z6837 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4142,(R Z7841 u116 116),(R (R Z482 u12 12) u42 42)⟩,⟨(R u20 Z1396 20),(R Z5163 u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u104 Z2495 104),(R Z6204 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3252 127),(R Z7011 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4741 u12 12) u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1650 88),Z5565,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2753,Z6579,Z2753,Z2753⟩,⟨Z3451,(R Z7175 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R (R Z7389 u108 108) u116 116),(R u65 Z62 65)⟩,⟨Z1037,(R (R Z4969 u12 12) u76 76),Z1037,Z1037⟩,⟨(R u104 Z2073 104),(R Z5814 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u106 Z2994 106),(R Z6756 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z302 15),Z3876,Z7674,(R u15 Z302 15)⟩,⟨Z1293,(R (R Z5053 u12 12) u76 76),Z1293,Z1293⟩,⟨Z2341,Z6080,Z2341,Z2341⟩,⟨(R u127 Z3154 127),Z6873,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5192,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),Z6242,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R Z7044 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4799,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R Z5679 u102 102),Z1788,Z1788⟩,⟨(R u86 Z2797 86),Z6616,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3512,(R (R Z7216 u82 82) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7570,(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4990 u12 12) u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 Z2112 106),Z5863,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),Z6778,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,Z3998,(R (R Z7709 u94 94) u116 116),Z354⟩,⟨Z1310,Z5114,Z1310,Z1310⟩,⟨Z2368,Z6119,Z2368,Z2368⟩,⟨Z3197,(R Z6905 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),Z4515,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),Z5486,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),Z6290,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z7104 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z768 15),Z4856,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1827,(R Z5724 u102 102),Z1827,Z1827⟩,⟨(R u127 Z2850 127),(R Z6681 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3563,(R Z7236 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3800,(R Z7607 u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5012 u12 12) u76 76) u102 102),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2191,Z5982,Z2191,Z2191⟩,⟨Z3071,Z6817,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4078 u12 12) u76 76),Z7785,(R u1 Z415 1)⟩,⟨Z1364,Z5143,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6159 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u94 94),(R Z6971 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z694,Z4674,Z694,Z694⟩,⟨(R Z1526 u22 22),Z5534,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2700,Z6470,Z2700,Z2700⟩,⟨Z3372,(R Z7127 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z878 20),Z4900,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1893,(R Z5755 u102 102),Z1893,Z1893⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6715,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3614,(R (R Z7269 u82 82) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z7324,(R u65 Z26 65)⟩,⟨(R u20 Z978 20),(R (R Z4956 u12 12) u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2002 u40 40),(R Z5792 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,Z6742,Z2965,Z2965⟩⟩,⟨⟨Z258,Z3854,(R (R Z7640 u94 94) u116 116),Z258⟩,⟨Z1273,(R (R Z5035 u12 12) u76 76),Z1273,Z1273⟩,⟨(R (R Z2266 u12 12) u42 42),Z6032,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6853 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z491,Z4174,(R (R Z7846 u108 108) u116 116),Z491⟩,⟨(R u20 Z1403 20),Z5178,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2511 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R Z7027 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4746 u12 12) u76 76),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5583,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,Z6587,Z2764,Z2764⟩,⟨Z3458,(R (R Z7183 u82 82) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3730,(R Z7423 u94 94),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1048 u22 22),(R (R Z4974 u12 12) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5825,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3002,(R (R Z6761 u82 82) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z317 15),Z3880,(R (R Z7679 u108 108) u116 116),(R u15 Z317 15)⟩,⟨Z1297,Z5088,Z1297,Z1297⟩,⟨Z2345,Z6088,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z6877 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4450,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1455,(R Z5422 u102 102),Z1455,Z1455⟩,⟨Z2541,Z6248,Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z7051 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4818,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,Z5702,Z1797,Z1797⟩,⟨(R u63 Z2811 63),(R Z6655 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3524,(R (R Z7222 u82 82) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7577,Z139⟩,⟨(R Z1150 u24 24),(R (R Z4998 u12 12) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2135 u97 97),Z5870,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3036 63),Z6785,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4018,(R (R Z7720 u94 94) u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1318,Z5127,Z1318,Z1318⟩,⟨(R u106 Z2375 106),(R Z6128 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3201,(R Z6911 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),Z4538,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,Z5509,Z1501,Z1501⟩,⟨(R u113 Z2632 113),Z6303,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3321,Z7110,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z792 79),(R Z4870 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1844 u34 34) u40 40),Z5730,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z2860,(R Z6691 u116 116),Z2860,Z2860⟩,⟨Z3575,(R (R Z7242 u82 82) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3816,(R Z7618 u108 108),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5017 u12 12) u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2210,Z5996,Z2210,Z2210⟩,⟨Z3084,Z6823,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4086 u12 12) u76 76) u102 102),(R Z7790 u108 108),(R u65 Z434 65)⟩,⟨Z1371,Z5147,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6977 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,Z4706,Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5541,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),(R Z6482 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3392,Z7151,Z3392,Z3392⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4907 u12 12) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1911,(R Z5759 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2917 49),Z6722,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3618,(R (R Z7280 u82 82) u116 116),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33882 ok33882)
