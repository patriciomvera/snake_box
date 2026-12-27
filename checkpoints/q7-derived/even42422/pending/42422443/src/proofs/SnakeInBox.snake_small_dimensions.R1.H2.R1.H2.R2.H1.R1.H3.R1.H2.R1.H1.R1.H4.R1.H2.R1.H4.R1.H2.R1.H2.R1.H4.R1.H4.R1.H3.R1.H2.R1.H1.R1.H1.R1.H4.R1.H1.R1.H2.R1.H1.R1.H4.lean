import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s28055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214866432016) (lf 9002956972751445442630) (lf 57349)) (node (lf 1387172460931465252) (lf 7084387479601361141788) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 12765696388745191374922) (lf 1004392886252634124) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8121147479) (lf 127554355527716) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 878307491996762156) (lf 11745222795) (lf 11745222795)) (node (lf 11806208975238779568160) (lf 9150422822457658785832) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 13557555274) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 9003056034351061729318) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564827) (lf 963877535526600768) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 1116987273641558060) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404841) (lf 1099000917779185732) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473693) (lf 14765654108) (lf 3473693) (lf 3473693))) (node (node (lf 6862972516324592599178) (lf 864783491727163408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092925651) (lf 927847081589702720) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194347) (lf 801717703244398604) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 115454627168312) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 756694358065217564) (lf 127557308317784) (lf 4630618117)) (node (lf 66524816023607) (lf 9298023790048298139676) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869901) (lf 105014366765092) (lf 6241869901) (lf 6241869901)) (node (lf 66528305946681) (lf 882795691481989156) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269907) (lf 864786796906020910) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 954855485617045544) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 105015306289202) (lf 7047258181) (lf 7047258181)) (node (lf 2105535) (lf 11946098738) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 1117002671837872200) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 900815588086579246) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 1062972121162809418) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326251) (lf 134156257230956) (lf 3326251) (lf 3326251))) (node (node (lf 11068532865973856059404) (lf 105558217064464) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995625029) (lf 9150566950839874437184) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 7453367388276404027404) (lf 132507192107241) (lf 132507192107241)) (node (lf 3514795) (lf 990899676335603772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 89620667269148) (lf 8707908158857985982556) (lf 5033271307)) (node (lf 1126004372998078618) (lf 9150539909450900865052) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718556701) (lf 122606687060006) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 9002902910864219226148) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 878307492667850806) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 9298140890235679752232) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 1098983324385181746) (lf 15369543845) (lf 15369543845)) (node (lf 8658067521) (lf 13288128572) (lf 8658067521) (lf 8658067521))) (node (node (lf 100616656707719) (lf 981897981551394894) (lf 100616656707719) (lf 100616656707719)) (node (lf 1504245711217672206) (lf 9298023804341949300790) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16846250155) (lf 1044956072647655516) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 945870282903142450) (lf 3473729) (lf 3473729))) (node (node (lf 11142328850567594819598) (lf 6346436651858344083484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832804037) (lf 8043744296414825070664) (lf 14832804037) (lf 14832804037)) (node (lf 16577896691) (lf 8117477196528920117260) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 134154378182716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42333143965709) (lf 927848736896958504) (lf 42333143965709) (lf 42333143965709)) (node (lf 35738221912093) (lf 9150359772062875484200) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657805401) (lf 1004413778987139114) (lf 8657805401) (lf 8657805401)) (node (lf 70926889492573) (lf 801731997163995174) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736280076) (lf 107214866579514) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 9297996777246626889772) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 122608700391484) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 129755526299716) (lf 3285391) (lf 3285391))) (node (node (lf 11342766245) (lf 1135026965952036954) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595529) (lf 9298023806540972556346) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823917) (lf 8560036924712169029644) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162443) (lf 127550328635448) (lf 3162443) (lf 3162443))) (node (node (lf 837769598262853778) (lf 7084324429206577840156) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254830145746) (lf 1117012562409111628) (lf 135254830145746) (lf 135254830145746)) (node (lf 8389566549) (lf 747687701855387684) (lf 8389566549) (lf 8389566549)) (node (lf 3416479) (lf 8117477227315245695044) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939367440) (lf 945870284513755210) (lf 77978150488493595035746308)) (node (lf 65424633258023) (lf 7896044218846057807900) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 1004411577950584844) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130791) (lf 801730897652367396) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 107213927055404) (lf 13892968591) (lf 13892968591)) (node (lf 11806492703664705568800) (lf 7822284270745919422504) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 14094426194) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703836) (lf 11409227818) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 122058542629006) (lf 1116998268757737507) (lf 122058542629006) (lf 122058542629006)) (node (lf 99740291233316286277107722) (lf 9150548925446248644652) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789388489) (lf 122608834773062) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408159) (lf 14093582418) (lf 3408159) (lf 3408159))) (node (node (lf 8633913991695749628042) (lf 1116985074618007568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 1080969471202000960) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943823) (lf 990868890009927692) (lf 16040943823) (lf 16040943823)) (node (lf 3178841) (lf 120952453791800) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1171591) (lf 774704902311346204) (lf 1099005866386817128) (lf 1171591)) (node (lf 8120639529) (lf 9150485866255372320796) (lf 8120639529) (lf 8120639529)) (node (lf 51133398294557) (lf 1004410480049553444) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445950812216) (lf 1044925280483246116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 107214061273134) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115943860034904130) (lf 1134999473396219944) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 882810542271004722) (lf 7315693605) (lf 7315693605)) (node (lf 2056383) (lf 491576) (lf 2056383) (lf 2056383))) (node (node (lf 3020234789) (lf 116559171977292) (lf 3020234789) (lf 3020234789)) (node (lf 59929625468997) (lf 954858784151928878) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 122610312151132) (lf 7315742795) (lf 7315742795)) (node (lf 3375413) (lf 945853783786061874) (lf 3375413) (lf 3375413))) (node (node (lf 130303739076749) (lf 1135012667535654928) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327672078421) (lf 954873077803089992) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507057856721) (lf 8117450174931155845132) (lf 132507057856721) (lf 132507057856721)) (node (lf 3228003) (lf 909835981346619452) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11476770955) (lf 954870333855924252) (lf 11476770955) (lf 11476770955)) (node (lf 35738222026797) (lf 9298140883638609985564) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733455517) (lf 1004423674323501094) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599027) (lf 1044925280483475492) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 7379481350381815316524) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 107764957872184) (lf 7047274567) (lf 7047274567)) (node (lf 1056881) (lf 720956) (lf 1056881) (lf 1056881))) (node (node (lf 6715398561535624495238) (lf 1135020368882270286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967755) (lf 954863182198439990) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930667) (lf 6125057699778824273932) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 1098992670234017842) (lf 3178821) (lf 3178821))) (node (node (lf 131403384938639) (lf 7379454319987958022172) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 9298140907827865796680) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 990906276626792460) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 127550328864828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 81000834017453136196747268) (lf 981877088682983464) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8389107757) (lf 9150368779262130241576) (lf 8389107757) (lf 8389107757)) (node (lf 1585337443753328672) (lf 1062972119015325738) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 68726792364093) (lf 945847186716295206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832345243) (lf 963877535123947578) (lf 14832345243) (lf 14832345243)) (node (lf 1477229061188665412) (lf 8043645201829859950636) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 62129454243881) (lf 122609103093820) (lf 62129454243881) (lf 62129454243881)) (node (lf 3482023) (lf 120959567364166) (lf 3482023) (lf 3482023))) (node (node (lf 127554691580068) (lf 1135039060579942512) (lf 127554691580068) (lf 127554691580068)) (node (lf 16107839694) (lf 1116994970222952506) (lf 16107839694) (lf 16107839694)) (node (lf 9298240007368016167084) (lf 7231889365801174908940) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457357) (lf 114362363183160) (lf 3457357) (lf 3457357))) (node (node (lf 8929061901273685835922) (lf 7822194192156302082076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401673) (lf 9150548944137946316878) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576213) (lf 8707610890496253411364) (lf 139104664576213) (lf 139104664576213)) (node (lf 3383707) (lf 1062963874422947908) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 117660831105040) (lf 8560235117180634153034) (lf 1597575)) (node (lf 104465887019174) (lf 7379562406379015110684) (lf 104465887019174) (lf 104465887019174)) (node (lf 138003407790235) (lf 1062972117002059788) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577880247) (lf 8117369123332002562084) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 963864889196724268) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1597507) (lf 9150449844055423057960) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 14765514844) (lf 1925315) (lf 1925315)) (node (lf 1007735) (lf 945849385739550762) (lf 1007735) (lf 1007735))) (node (node (lf 4362346513) (lf 1135012670153392192) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461643) (lf 7822239238048180518958) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905372803273) (lf 1062972120894373958) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227941) (lf 15570108504) (lf 3227941) (lf 3227941))) (node (node (lf 59926403964965) (lf 1116987273641295888) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 9150512907644345892928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040714415) (lf 882782497342455820) (lf 16040714415) (lf 16040714415)) (node (lf 3473755) (lf 1098999263142838328) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355835527) (lf 819744752848519196) (lf 9003002015344788996178) (lf 13355835527)) (node (lf 32439015923739) (lf 963856087936237596) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 122606553071652) (lf 6241820749) (lf 6241820749)) (node (lf 1153058410315284712) (lf 7748515306650433257508) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1745053) (lf 981891932828155950) (lf 1745053) (lf 1745053)) (node (lf 97926681115943859833552900) (lf 8855392010868080934952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1004413779524010034) (lf 16443580645) (lf 16443580645)) (node (lf 1958111) (lf 1703992) (lf 1958111) (lf 1958111))) (node (node (lf 125355601207458) (lf 131952334995532) (lf 125355601207458) (lf 125355601207458)) (node (lf 12249124504285601153092) (lf 8855392014166615818286) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7181262891) (lf 122609640079442) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 1098976173398360114) (lf 3424567) (lf 3424567))) (node (node (lf 129753983303820) (lf 981894675969933328) (lf 129753983303820) (lf 129753983303820)) (node (lf 12544308438262711230546) (lf 1135017065582264392) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153054011731837160) (lf 7453376395475658784780) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211625) (lf 1062958370958917692) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11476885643) (lf 1080971123422527516) (lf 11476885643) (lf 11476885643)) (node (lf 4094124061) (lf 6715389554328785485864) (lf 4094124061) (lf 4094124061)) (node (lf 121510666338460) (lf 14966669354) (lf 121510666338460) (lf 121510666338460)) (node (lf 16846315739) (lf 9003056033251550101540) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 981891933365026870) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 7084369473998944649260) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 13960208440) (lf 16040927463) (lf 16040927463)) (node (lf 17249050865) (lf 16375513148) (lf 17249050865) (lf 17249050865))) (node (node (lf 8486322024707295297670) (lf 1117009268907638868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967695) (lf 9150566945342316298294) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 738667308729532428) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293509) (lf 9003001997752602951730) (lf 3293509) (lf 3293509))) (node (node (lf 1071961176664227982) (lf 7895963154052764991516) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 963886874261880908) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 8707809035685718540300) (lf 16309182643) (lf 16309182643)) (node (lf 3277173) (lf 1098999263142838332) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11543879818) (lf 1134999476013858856) (lf 11543879818) (lf 11543879818)) (node (lf 516155) (lf 819747496258879528) (lf 516155) (lf 516155)) (node (lf 876647) (lf 1564728) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 882796790993616934) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 1135009371618508858) (lf 270363) (lf 270363)) (node (lf 14027399367) (lf 7822320301741961707564) (lf 14027399367) (lf 14027399367)) (node (lf 62129453998121) (lf 1004411581708681284) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326221) (lf 115462277578826) (lf 3326221) (lf 3326221))) (node (node (lf 90068884532266470469812234) (lf 774704900767711248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 9298276008120105762874) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135039063399366828) (lf 108861046964236) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3457359) (lf 1098986069003108408) (lf 3457359) (lf 3457359))) (node (node (lf 4094058533) (lf 9150359765465805717532) (lf 4094058533) (lf 4094058533)) (node (lf 8120901717) (lf 9298140914424935563348) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 765702100633337892) (lf 139104664461525) (lf 139104664461525)) (node (lf 89620666875920) (lf 9002956971651933814852) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 1335443) (lf 131954482479120) (lf 1062960569982320714) (lf 1335443)) (node (lf 4362543159) (lf 7896071240443822080028) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029609626) (lf 12819136548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9150697582724241866934) (lf 114360215601188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570224147) (lf 1116987276527599660) (lf 5570224147) (lf 5570224147)) (node (lf 680003) (lf 7896107275837910876200) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 15839256684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105595) (lf 11945836594) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 954873085252239432) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 864786791067549742) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052579048063176) (lf 1004418179181199434) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 129757136912476) (lf 3309863) (lf 3309863))) (node (node (lf 33538124849165) (lf 900819985864507408) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 9298113881832055013440) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 76971720015884) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3408225) (lf 891820483057057852) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646761) (lf 864776894657355804) (lf 1098999263142838360) (lf 1646761)) (node (lf 102816351084699) (lf 1134992876326453276) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 1099000915631702052) (lf 6241755165) (lf 6241755165)) (node (lf 140754200477928) (lf 7453376408669798318116) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3959660571) (lf 1135002774548742190) (lf 3959660571) (lf 3959660571)) (node (lf 125358554259650) (lf 8855401018067335692328) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676933) (lf 990896933328093234) (lf 15906676933) (lf 15906676933)) (node (lf 2105473) (lf 15570108472) (lf 2105473) (lf 2105473))) (node (node (lf 88859811120682653817520134) (lf 138551552344140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 7379562420672666271798) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1099000918718709842) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 936857586090164274) (lf 3350935) (lf 3350935))) (node (node (lf 25841409253391) (lf 136347495530512) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 8043735289215570313288) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011597586640) (lf 9002902897670079692812) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3244397) (lf 990902974870536252) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1155085) (lf 774711505823563816) (lf 1155085) (lf 1155085)) (node (lf 68723570860061) (lf 7600833269868454576168) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297895580) (lf 122606955462698) (lf 138553297895580) (lf 138553297895580)) (node (lf 16846119099) (lf 11140792358) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 864793393975787578) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 7084387488397454164012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 122610311200824) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 115461874925636) (lf 17248952513) (lf 17248952513))) (node (node (lf 57728185999399) (lf 1117010368419266646) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191291231262545068174) (lf 7896071256936496496698) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 8560027917512914272268) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260743) (lf 13959135288) (lf 3260743) (lf 3260743))) (node (node (lf 7717969971) (lf 9297915703657241051164) (lf 7717969971) (lf 7717969971)) (node (lf 12618104419557713690646) (lf 1135023662652096588) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727329415253) (lf 1098955282677694476) (lf 68727329415253) (lf 68727329415253)) (node (lf 3506553) (lf 9002902928456405270596) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1140973575) (lf 878301994438541356) (lf 1140973575) (lf 1140973575)) (node (lf 1564859) (lf 9150404808059149271080) (lf 1564859) (lf 1564859)) (node (lf 942147) (lf 13154902084) (lf 942147) (lf 942147)) (node (lf 141304224719085) (lf 1044926379994873894) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 107215269232704) (lf 221199) (lf 221199)) (node (lf 15638012101) (lf 927836086473424940) (lf 15638012101) (lf 15638012101)) (node (lf 108807751456828358694338600) (lf 122608700555332) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522833) (lf 129755928952906) (lf 3522833) (lf 3522833))) (node (node (lf 129205167038635) (lf 954848888546885648) (lf 129205167038635) (lf 129205167038635)) (node (lf 102157552558725185994768402) (lf 7896107289032050409536) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211023) (lf 120955675049996) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 1062960569982206008) (lf 3195219) (lf 3195219))) (node (node (lf 7852236857) (lf 7822203199355556839452) (lf 7852236857) (lf 7852236857)) (node (lf 51133398278219) (lf 9150566962934502342742) (lf 51133398278219) (lf 51133398278219)) (node (lf 1117027414004498644) (lf 107763145932836) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 95668450738192) (lf 8707854102468317904964) (lf 95668450738192) (lf 95668450738192)))))) (node (node (node (node (node (lf 155653) (lf 105564055535632) (lf 990900775847395398) (lf 155653)) (node (lf 1499191) (lf 7379535384781250838556) (lf 1499191) (lf 1499191)) (node (lf 12765561280206010400794) (lf 12818939916) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8121147447) (lf 129753378816036) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 900814494413422636) (lf 13892706443) (lf 13892706443)) (node (lf 11806492703664705601592) (lf 7379562412976084877352) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 14966931530) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 11408965674) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826971) (lf 981891934036115520) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 1135001672419475500) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 909835989198389318) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 15570960488) (lf 3490077) (lf 3490077))) (node (node (lf 8633913991695816810658) (lf 92364077334544) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 118211795902611) (lf 954868679756578880) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194343) (lf 801717703512834060) (lf 16175194343) (lf 16175194343)) (node (lf 3408215) (lf 990907372917112888) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 878294296783290396) (lf 129756331606104) (lf 4630814725)) (node (lf 66524279136297) (lf 900805692481929244) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 105014366797860) (lf 8389369947) (lf 8389369947)) (node (lf 66527500640313) (lf 114360215633956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1466515) (lf 878307492130979886) (lf 1466515) (lf 1466515)) (node (lf 1613893) (lf 981877083783921704) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 122607492333618) (lf 7047258149) (lf 7047258149)) (node (lf 2056439) (lf 120958225186866) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 7822320302841473335342) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150666052578913616040) (lf 1099000918181838922) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391789) (lf 97860561862706) (lf 3391789) (lf 3391789))) (node (node (lf 95119232770189) (lf 954868679756480528) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327672045651) (lf 9150666030031676768320) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107217) (lf 936856484028383244) (lf 132507192107217) (lf 132507192107217)) (node (lf 3539297) (lf 1044942872669356092) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033517067) (lf 107212853313564) (lf 9003074078436385194076) (lf 5033517067)) (node (lf 1126004372998013082) (lf 9298113862040845713436) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718491165) (lf 1004410480183771174) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615675) (lf 7748542328248197529636) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 900827140072210486) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 9150666016837537234984) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 1099000916571226162) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 13556596796) (lf 8658034801) (lf 8658034801))) (node (node (lf 127005875314855) (lf 1080977171206242382) (lf 127005875314855) (lf 127005875314855)) (node (lf 1504262753983479822) (lf 900819986133090358) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 15772246187) (lf 1062972122370768988) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 114361155387442) (lf 3506497) (lf 3506497))) (node (node (lf 96218744414351) (lf 6420223628153316507676) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482325) (lf 9150548940839411433544) (lf 16443482325) (lf 16443482325)) (node (lf 16846332147) (lf 8707773006888699510796) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 115454627168316) (lf 3375473) (lf 3375473)))) (node (node (node (lf 42334217707533) (lf 954870334661230632) (lf 42334217707533) (lf 42334217707533)) (node (lf 68723839311917) (lf 9297933724652820332584) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241853473) (lf 1004418177033715754) (lf 6241853473) (lf 6241853473)) (node (lf 68727329366109) (lf 91263492096038) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020038606860) (lf 927843788759089210) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259987013) (lf 7379562415175108132908) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 108856349286460) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 134153572876356) (lf 3293443) (lf 3293443))) (node (node (lf 128104447402149) (lf 1117024659922944112) (lf 128104447402149) (lf 128104447402149)) (node (lf 131955422773448) (lf 900822185156345914) (lf 131955422773448) (lf 131955422773448)) (node (lf 139104396091565) (lf 93467883945996) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260747) (lf 134148203708472) (lf 3260747) (lf 3260747))) (node (node (lf 1089973376620322978) (lf 7379472334386467536924) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135254830145734) (lf 1135026961187029068) (lf 135254830145734) (lf 135254830145734)) (node (lf 112434676557187077582389332) (lf 747687702123823140) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3506557) (lf 8707773037675025088580) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 13086851088) (lf 990906280787542090) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 122609506287628) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130775) (lf 7231925407792333471780) (lf 16712130775) (lf 16712130775))) (node (node (lf 927837190347636870) (lf 927848737165393964) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1581246) (lf 7896071247040891846696) (lf 1581246) (lf 1581246)) (node (lf 1892547) (lf 14966997074) (lf 1892547) (lf 1892547)) (node (lf 1153060609204256988) (lf 129753781469226) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2214830097) (lf 1116998271643877440) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 9298140892434703007788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388457) (lf 990900782491205702) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490079) (lf 120960372670546) (lf 3490079) (lf 3490079))) (node (node (lf 1417261) (lf 1134999473395925008) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 1116998268757835840) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040943791) (lf 1044912086343680012) (lf 16040943791) (lf 16040943791)) (node (lf 3277145) (lf 134148203937848) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1368199) (lf 878296495806578716) (lf 990907372917162066) (lf 1368199)) (node (lf 66524816023593) (lf 9298059818845317169180) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605901) (lf 1004411579561197604) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643749955258445145505848) (lf 1062939679261163556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 954858789453594670) (lf 14161436819) (lf 14161436819)) (node (lf 97926090784102505085681668) (lf 8855364989270316662824) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1004410480989077554) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 13153894456) (lf 2023663) (lf 2023663))) (node (node (lf 88255274378863047984037892) (lf 116561319460940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458639373) (lf 7822347324439237607470) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742763) (lf 127557309030504) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 990889780730855474) (lf 3391797) (lf 3391797))) (node (node (lf 95119165653132) (lf 109956263641104) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327403610181) (lf 963880277192048712) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347153) (lf 8560172032700990390284) (lf 141303419347153) (lf 141303419347153)) (node (lf 3309923) (lf 108857557303356) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624254603) (lf 963877533110681628) (lf 13624254603) (lf 13624254603)) (node (lf 35738222026781) (lf 9150666010240467468316) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766813) (lf 1062972118746890278) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 8560280132286187012132) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 954870335600754742) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 7822203208151649861676) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 122608700391480) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 14764703804) (lf 8657969217) (lf 8657969217))) (node (node (lf 8486322024707362447522) (lf 963886881576763476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912858300559) (lf 981884780365316150) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 90169349013516) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 8117513246216660074546) (lf 3195205) (lf 3195205))) (node (node (lf 855780147877691534) (lf 756690504405811228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 9298276015816687157320) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 1044949472155336716) (lf 16577880243) (lf 16577880243)) (node (lf 3506545) (lf 129749620555836) (lf 3506545) (lf 3506545)))) (node (node (node (lf 95118293049483) (lf 1080956280485314600) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389107741) (lf 9297942731852075089960) (lf 8389107741) (lf 8389107741)) (node (lf 193522637176864) (lf 1099000916034355242) (lf 193522637176864) (lf 193522637176864)) (node (lf 114852675792889672658419804) (lf 990883183661088806) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230797) (lf 1080966176089964602) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912455614661) (lf 9150449846254446313516) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227497) (lf 122609640030268) (lf 62129454227497) (lf 62129454227497)) (node (lf 3383707) (lf 127556637229126) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 1135043453861691459) (lf 1400875) (lf 1400875)) (node (lf 131955422773448) (lf 1135009369000869946) (lf 131955422773448) (lf 131955422773448)) (node (lf 1080994218402152620) (lf 9395699724) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359055) (lf 945863679390810168) (lf 3359055) (lf 3359055))) (node (node (lf 4094107699) (lf 7895981168451274506268) (lf 4094107699) (lf 4094107699)) (node (lf 8120901719) (lf 8855401042256591503444) (lf 8120901719) (lf 8120901719)) (node (lf 139104933028069) (lf 9002758795676143108132) (lf 139104933028069) (lf 139104933028069)) (node (lf 3506559) (lf 945863679793578052) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204363) (lf 119857706909712) (lf 8707809069770579001418) (lf 1204363)) (node (lf 135252682399922) (lf 864776895462899740) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956933029675210) (lf 1099000914021089292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 9002812838871671652388) (lf 16577781975) (lf 16577781975))) (node (node (lf 149535729000462) (lf 963877534184423468) (lf 149535729000462) (lf 149535729000462)) (node (lf 565315) (lf 9298023796645367906344) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 14967079004) (lf 1925283) (lf 1925283)) (node (lf 1007727) (lf 990885382684344362) (lf 1007727) (lf 1007727))) (node (node (lf 270353) (lf 1135014321366990912) (lf 270353) (lf 270353)) (node (lf 1053962173398212802) (lf 9150404811357684154414) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803241) (lf 1098987173548294214) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309861) (lf 15838576728) (lf 3309861) (lf 3309861))) (node (node (lf 33538124898317) (lf 864786790262095888) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929188018558074372242) (lf 9298086860234290741312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 891789696731414540) (lf 1974385) (lf 1974385)) (node (lf 3277149) (lf 1062977062656868408) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13356032135) (lf 878301993364799516) (lf 9003074072938827055186) (lf 13356032135)) (node (lf 67623924949035) (lf 981870486714155036) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369941) (lf 1004423674189283364) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284712) (lf 882795692824231972) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14228357266) (lf 1080959579020197934) (lf 14228357266) (lf 14228357266)) (node (lf 1026937276696404162) (lf 9150539916047970631720) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241477) (lf 114362028539954) (lf 15638241477) (lf 15638241477)) (node (lf 1958079) (lf 14093533240) (lf 1958079) (lf 1958079))) (node (node (lf 125355869642914) (lf 131954482479180) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249052438445024641036) (lf 9150539919346505515054) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040960235) (lf 1004423677276291154) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 114361155158066) (lf 3359035) (lf 3359035))) (node (node (lf 1062944631225090188) (lf 1117002666804314128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262711230532) (lf 9150512912042392404040) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1085498367919587536) (lf 936857583540027404) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3260777) (lf 1098987168514752572) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13624369291) (lf 1116999920441557020) (lf 13624369291) (lf 13624369291)) (node (lf 8389107771) (lf 6862963506918730334248) (lf 8389107771) (lf 8389107771)) (node (lf 1135028616763703452) (lf 860285396771553322) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846315707) (lf 11140530214) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 1080963977066709046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 7379517379178834346028) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 14966980664) (lf 16577798375) (lf 16577798375)) (node (lf 17249050817) (lf 108864805060676) (lf 17249050817) (lf 17249050817))) (node (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 7379562422871689527354) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630434348) (lf 7305649320498383061004) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3342661) (lf 107756703416376) (lf 3342661) (lf 3342661))) (node (node (lf 8781505959233624260750) (lf 8043537106642709839900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788998) (lf 981901273039798348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056519836713138) (lf 9002956940865608237068) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3252619) (lf 1099005860212703292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 94568470126730) (lf 1135014319756378152) (lf 94568470126730) (lf 94568470126730)) (node (lf 516151) (lf 7822239234749645635624) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1826872) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 114360349851686) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 1135014320964337722) (lf 270359) (lf 270359)) (node (lf 15638012103) (lf 7896107278036934131756) (lf 15638012103) (lf 15638012103)) (node (lf 66527500509225) (lf 1004413780731969604) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375377) (lf 13556711498) (lf 3375377) (lf 3375377))) (node (node (lf 102816082665643) (lf 864776894657298448) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026216531) (lf 900825483691229248) (lf 63228026216531) (lf 63228026216531)) (node (lf 1957999) (lf 111060070252556) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 1062958370958917688) (lf 3490127) (lf 3490127))) (node (node (lf 7852236851) (lf 9297933718055750565916) (lf 7852236851) (lf 7852236851)) (node (lf 8120901705) (lf 9150666041026793046100) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618513108) (lf 936842191987621924) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 107212852920336) (lf 990899676335767620) (lf 107212852920336) (lf 107212852920336))))) (node (node (node (node (lf 1597587) (lf 136352529055760) (lf 1098989367538155594) (lf 1597587)) (node (lf 3825655849) (lf 8043645193033766928412) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 14966620196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 990882084149461028) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 1135001675037114412) (lf 5570256915) (lf 5570256915)) (node (lf 1614019) (lf 8855337967672552390696) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 15839518828) (lf 1876069) (lf 1876069)) (node (lf 2105591) (lf 11945869362) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 7822284274044454305838) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063144) (lf 122609103208522) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326247) (lf 134155183489116) (lf 3326247) (lf 3326247))) (node (node (lf 59927477723173) (lf 1116992771199516688) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133264076883) (lf 8855401031261475225664) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657395039200723052) (lf 1062926485121630220) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440993) (lf 909834881834975292) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13423149190) (lf 864780749122306076) (lf 1062977062656868440) (lf 13423149190)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369885) (lf 1004396186532397094) (lf 8389369885) (lf 8389369885)) (node (lf 140754200461544) (lf 7748524313849688014884) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 6107144219) (lf 1135014320159031342) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 9150548923247225389096) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1004423675128807474) (lf 15906676901) (lf 15906676901)) (node (lf 8658067577) (lf 15838576696) (lf 8658067577) (lf 8658067577))) (node (node (lf 100617059377319) (lf 954876383787122766) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556295) (lf 864791189114060854) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 122610311200856) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 8117459203021131530290) (lf 3375425) (lf 3375425))) (node (node (lf 61026049810471) (lf 138546787221520) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916741) (lf 8855392028460266979400) (lf 14295916741) (lf 14295916741)) (node (lf 1990771) (lf 936859782563315724) (lf 1990771) (lf 1990771)) (node (lf 3260781) (lf 1062960569982206012) (lf 3260781) (lf 3260781)))) (node (node (node (lf 42332338626571) (lf 878297596123529256) (lf 42332338626571) (lf 42332338626571)) (node (lf 4362575917) (lf 7822194198753371848744) (lf 4362575917) (lf 4362575917)) (node (lf 1827035) (lf 122606955495466) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 127554489745446) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020867438799962124) (lf 878307492936286266) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466154191170060422) (lf 837764093791649836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 129755190755384) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 13154058308) (lf 3162371) (lf 3162371))) (node (node (lf 57728185999397) (lf 1135024766928781398) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297806) (lf 8043645209526441345082) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 9002749775282748817420) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293511) (lf 115454224334904) (lf 3293511) (lf 3293511))) (node (node (lf 7718002739) (lf 6420241642551826022428) (lf 7718002739) (lf 7718002739)) (node (lf 135804116164807) (lf 981902372551442508) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867093) (lf 8560280119092047478796) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539321) (lf 936859786321412164) (lf 3539321) (lf 3539321)))) (node (node (node (lf 3154255887) (lf 837764099630121004) (lf 3154255887) (lf 3154255887)) (node (lf 1564855) (lf 7084387486198430908456) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 14966882372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719069) (lf 1044926379995103270) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 927848738507571264) (lf 188431) (lf 188431)) (node (lf 15638077641) (lf 954857684640301100) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205353373736) (lf 1004423676336767044) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391763) (lf 134153975529546) (lf 3391763) (lf 3391763))) (node (node (lf 129204227498123) (lf 1116978477548142608) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438002440724053245970) (lf 8043681241621995257920) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584210991) (lf 127552744914956) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 13959364664) (lf 3277139) (lf 3277139))) (node (node (lf 7852204069) (lf 6863008536317934354460) (lf 7852204069) (lf 7852204069)) (node (lf 67626206978123) (lf 9298276025712291807322) (lf 67626206978123) (lf 67626206978123)) (node (lf 1135041812513980628) (lf 13959987236) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 100066497314832) (lf 9003002007648207601732) (lf 100066497314832) (lf 100066497314832)))))) (node (node (node (node (node (lf 155655) (lf 107215269134352) (lf 1062958370959065158) (lf 155655)) (node (lf 31339772796967) (lf 837755297698627612) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696388745191374874) (lf 14966423564) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 7986667575) (lf 134151425392676) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 900827139401121836) (lf 11745222791) (lf 11745222791)) (node (lf 96718788228421268288241696) (lf 864783492532666408) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 1704127) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975708) (lf 11408998442) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564815) (lf 1080969474624847936) (lf 1564815) (lf 1564815)) (node (lf 99739700883462732043010058) (lf 9150539918246993887276) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915945) (lf 1004413780866187334) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522845) (lf 15839395948) (lf 3522845) (lf 3522845))) (node (node (lf 8633859947400709554314) (lf 954855485616750608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361361107) (lf 963875879145537600) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194319) (lf 882782497342423052) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 1062964968028782648) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 774704900767768604) (lf 134154378182744) (lf 1105927)) (node (lf 4362543145) (lf 7822320292945868685340) (lf 4362543145) (lf 4362543145)) (node (lf 6241869853) (lf 122606552842276) (lf 6241869853) (lf 6241869853)) (node (lf 113643749955258445950943320) (lf 90165859549220) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1728659) (lf 900827139535339566) (lf 1728659) (lf 1728659)) (node (lf 46734412161093) (lf 1080956277062467624) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 105015306321970) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 129754318340146) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 113262784528460) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 9150485876150976970798) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925227) (lf 122609641062482) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 891810587452309554) (lf 3359023) (lf 3359023))) (node (node (lf 130303739125925) (lf 1080969471201902608) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158341) (lf 9298239982621621616704) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192074449) (lf 7748515293456293724172) (lf 132507192074449) (lf 132507192074449)) (node (lf 3162467) (lf 1062957271447273532) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597722763) (lf 927831143905607708) (lf 9003074085033454960744) (lf 9597722763)) (node (lf 9224227823600260169882) (lf 8043744272225569259548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105181121517887267174711324) (lf 1004411579695415334) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8255332443) (lf 990906278237405220) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550643867) (lf 107214598144054) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 9298239969427482083368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 12818284600) (lf 7449944167) (lf 7449944167)) (node (lf 1056889) (lf 1703996) (lf 1056889) (lf 1056889))) (node (node (lf 100617059360903) (lf 1117005970372755534) (lf 100617059360903) (lf 100617059360903)) (node (lf 1504262753983447054) (lf 7822320307239519846454) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9224444023324234301610) (lf 1099000919389798492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 990906279176929330) (lf 3522881) (lf 3522881))) (node (node (lf 131403384971431) (lf 6862945485923151052828) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416773) (lf 9298122893429356281928) (lf 16443416773) (lf 16443416773)) (node (lf 16443662547) (lf 945870280353005580) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 1098993765584617532) (lf 3441009) (lf 3441009)))) (node (node (node (lf 42334217805837) (lf 963862690173468712) (lf 42334217805837) (lf 42334217805837)) (node (lf 68723839311901) (lf 7084333443002902364200) (lf 68723839311901) (lf 68723839311901)) (node (lf 193522637176920) (lf 122606955724842) (lf 193522637176920) (lf 193522637176920)) (node (lf 68727329366077) (lf 882796790993584166) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020239958028) (lf 927848738104918074) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57730333745223) (lf 864785691555921964) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 108864469516348) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 13960265798) (lf 3326211) (lf 3326211))) (node (node (lf 15637749927) (lf 1117024662070427760) (lf 15637749927) (lf 15637749927)) (node (lf 14027440328) (lf 9298059835337991585850) (lf 14027440328) (lf 14027440328)) (node (lf 139104127590573) (lf 765688906225369100) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375437) (lf 891820483057057848) (lf 3375437) (lf 3375437))) (node (node (lf 1089971177395601554) (lf 774704902915325980) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973401685) (lf 1135039055815114828) (lf 5973401685) (lf 5973401685)) (node (lf 139104933028083) (lf 747687704002871332) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539325) (lf 114362363347012) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 113260637044752) (lf 1044949476316086346) (lf 1204359)) (node (lf 93696104730989123407757334) (lf 9150422815860589019164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 1004418175020449804) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 7748434241857140441124) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784716) (lf 954857689941966892) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 17181450430) (lf 8043645199630836695080) (lf 17181450430) (lf 17181450430)) (node (lf 1892515) (lf 1564760) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 801734195918815274) (lf 1056891) (lf 1056891))) (node (node (lf 4362346525) (lf 1116998268757762112) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 9298276000423524368428) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835899593) (lf 1004423676470984774) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 129756465823826) (lf 3178789) (lf 3178789))) (node (node (lf 33538124898341) (lf 900814488306286608) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361344659) (lf 1135012667535753280) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040911055) (lf 1062926485121597452) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 1044956066809086008) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 783715955829489692) (lf 1062964968028831826) (lf 1630343)) (node (lf 1531963) (lf 927827290380402716) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 1004413778584485924) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775554793) (lf 1098968476816998436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286291) (lf 954870335063883822) (lf 1286291) (lf 1286291)) (node (lf 97926681079912863791333380) (lf 9150512894450206359592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 891817741525762098) (lf 6778560549) (lf 6778560549)) (node (lf 2023647) (lf 13288128568) (lf 2023647) (lf 2023647))) (node (node (lf 94569275629730) (lf 117660831105100) (lf 94569275629730) (lf 94569275629730)) (node (lf 59928551661581) (lf 7896161322331974303790) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960523) (lf 129757339058284) (lf 7449960523) (lf 7449960523)) (node (lf 3424565) (lf 1044932977064607794) (lf 3424565) (lf 3424565))) (node (node (lf 129753983303844) (lf 954873077803057168) (lf 129753983303844) (lf 129753983303844)) (node (lf 64327672045637) (lf 981894675969966152) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419314385) (lf 8707745985290935238668) (lf 141303419314385) (lf 141303419314385)) (node (lf 3342691) (lf 990900775847247932) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11476787339) (lf 981891931620196380) (lf 11476787339) (lf 11476787339)) (node (lf 68723839311931) (lf 9298275991627431346204) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 1099000915765919782) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 9003001990056021557284) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 963877534855512118) (lf 12550627467) (lf 12550627467)) (node (lf 113812943986823) (lf 9150368781461153497132) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449927751) (lf 111063492804664) (lf 7449927751) (lf 7449927751)) (node (lf 1056833) (lf 15570108476) (lf 1056833) (lf 1056833))) (node (node (lf 8486285992611741450374) (lf 981901280086278228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967751) (lf 1116992771199696950) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 6567779557548658819084) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 990889780731117618) (lf 3227973) (lf 3227973))) (node (node (lf 1071961176664260774) (lf 7600815248872875294748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254355) (lf 954876376337989708) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315731) (lf 1062963870664851468) (lf 16846315731) (lf 16846315731)) (node (lf 3539313) (lf 134148203937852) (lf 3539313) (lf 3539313)))) (node (node (node (lf 94568470126730) (lf 1080971124227833896) (lf 94568470126730) (lf 94568470126730)) (node (lf 68723570745373) (lf 7084369471799921393704) (lf 68723570745373) (lf 68723570745373)) (node (lf 193522637144096) (lf 12819251250) (lf 193522637144096) (lf 193522637144096)) (node (lf 114852675792889672658288700) (lf 1062940778772758566) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 1116994973108994106) (lf 14832345229) (lf 14832345229)) (node (lf 128106595147973) (lf 9298023798844391161900) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 14965997628) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244301) (lf 129755660517446) (lf 3244301) (lf 3244301))) (node (node (lf 32438747504683) (lf 1135043458626453624) (lf 32438747504683) (lf 32438747504683)) (node (lf 16107839688) (lf 9298113878533520130106) (lf 16107839688) (lf 16107839688)) (node (lf 1135039063399415980) (lf 9395732492) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3408207) (lf 990899676335603768) (lf 3408207) (lf 3408207))) (node (node (lf 3825623077) (lf 8043555121041219354652) (lf 3825623077) (lf 3825623077)) (node (lf 66526426882121) (lf 9150548947436481200212) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028053) (lf 93469494558756) (lf 139104933028053) (lf 139104933028053)) (node (lf 3539327) (lf 8117513256112264724548) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335435) (lf 119859854393360) (lf 9002956974950468698186) (lf 1335435)) (node (lf 135252682399910) (lf 7600923335263932383260) (lf 135252682399910) (lf 135252682399910)) (node (lf 8191345281055680184474) (lf 1004393987374891044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 90163980468260) (lf 16577781943) (lf 16577781943))) (node (node (lf 149535729000460) (lf 981879287706239020) (lf 149535729000460) (lf 149535729000460)) (node (lf 581699) (lf 900812289551695912) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 15570821224) (lf 1990851) (lf 1990851)) (node (lf 974959) (lf 1062942977796014122) (lf 974959) (lf 974959))) (node (node (lf 532513) (lf 109964249628744) (lf 532513) (lf 532513)) (node (lf 981897982089117834) (lf 7822257252446690033710) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789159081) (lf 1099000917913403462) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326245) (lf 16375513176) (lf 3326245) (lf 3326245))) (node (node (lf 59927477723179) (lf 954858784151683088) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206032956583854226) (lf 8855392024062220468288) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129856946281) (lf 909804095509331980) (lf 62129856946281) (lf 62129856946281)) (node (lf 3318163) (lf 1099005860212703288) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384583) (lf 837759151358033948) (lf 1044956066809086040) (lf 1384583)) (node (lf 94905178124558541550665754) (lf 1080949679992700956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 1044940127917113380) (lf 6241820701) (lf 6241820701)) (node (lf 140754200477940) (lf 8117450188125295378468) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5838921751) (lf 1116988376039227438) (lf 5838921751) (lf 5838921751)) (node (lf 116561655931074) (lf 9298113868637915480104) (lf 116561655931074) (lf 116561655931074)) (node (lf 15638241445) (lf 945860937054306354) (lf 15638241445) (lf 15638241445)) (node (lf 1827007) (lf 720952) (lf 1827007) (lf 1827007))) (node (node (lf 1368103) (lf 136352529055820) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 9298113871936450363438) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 990889780730888242) (lf 3440955) (lf 3440955))) (node (node (lf 129753983254668) (lf 1135017065582231568) (lf 129753983254668) (lf 129753983254668)) (node (lf 134705007206611) (lf 9298086864632337252424) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011731837136) (lf 8117459182130410602508) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3309929) (lf 945866977925742652) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13624500363) (lf 1134996726765027356) (lf 13624500363) (lf 13624500363)) (node (lf 33539064438813) (lf 7084324435803647606824) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553297944732) (lf 1004400584847409194) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250203) (lf 11140562982) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1286173) (lf 1286173)) (node (lf 8486466157489772093634) (lf 819749695282135084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 122609640030264) (lf 15638257863) (lf 15638257863)) (node (lf 17249018097) (lf 111063828348996) (lf 17249018097) (lf 17249018097))) (node (node (lf 31338833174565) (lf 981902379597906006) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717199) (lf 864793388137316410) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 7748371178268217606156) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162439) (lf 108856349261880) (lf 3162439) (lf 3162439))) (node (node (lf 1466419) (lf 8855193845887406506012) (lf 1466419) (lf 1466419)) (node (lf 12617969311018801217558) (lf 1080980466318344268) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2007157) (lf 990868890010189836) (lf 2007157) (lf 2007157)) (node (lf 3424633) (lf 7453376426261984362564) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11544002701) (lf 783720904101576748) (lf 11544002701) (lf 11544002701)) (node (lf 516143) (lf 7896026211044618059816) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1564732) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 945847186716327974) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270351) (lf 900827140743299136) (lf 270351) (lf 270351)) (node (lf 128107132035269) (lf 9150485875051465343020) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 122609506746436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457297) (lf 120959835799626) (lf 3457297) (lf 3457297))) (node (node (lf 96218878664843) (lf 900805692213133328) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618214931) (lf 7600959383852160712768) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584211051) (lf 13959790604) (lf 7584211051) (lf 7584211051)) (node (lf 3539279) (lf 1098987168514752568) (lf 3539279) (lf 3539279))) (node (node (lf 7852154917) (lf 7084333436405832597532) (lf 7852154917) (lf 7852154917)) (node (lf 12691900403601495457864) (lf 9298239993616737894484) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1135043461982863588) (lf 11006312484) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 107213658325008) (lf 1062957271447437380) (lf 107213658325008) (lf 107213658325008))))) (node (node (node (node (lf 873787397950750854) (lf 138549404860432) (lf 8707854105766852788298) (lf 873787397950750854)) (node (lf 8120639543) (lf 8855301932278463594524) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 860285396368900132) (lf 1810525) (lf 1810525)) (node (lf 66528306077785) (lf 1062939679261130788) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 819750800632234030) (lf 5570453523) (lf 5570453523)) (node (lf 1630403) (lf 9150485872852442087464) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 16376127604) (lf 7315726437) (lf 7315726437)) (node (lf 2105583) (lf 107764085456946) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 981894683016511560) (lf 417827) (lf 417827)) (node (lf 51132458688581) (lf 9150449847353957941294) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855486620552901755048) (lf 1004423676739420234) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424553) (lf 129757942218856) (lf 3424553) (lf 3424553))) (node (node (lf 59926403915789) (lf 1116994970222805008) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972369477) (lf 9150548936441364922432) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200723048) (lf 1098955282677465100) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3473761) (lf 945863679390810172) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1138699) (lf 878307490923020316) (lf 1099005860212703320) (lf 1138699)) (node (lf 855786745484361882) (lf 8043735265026314502172) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718556749) (lf 12819152934) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056315) (lf 891802892078989348) (lf 2056315) (lf 2056315))) (node (node (lf 6107127827) (lf 837769597188259894) (lf 6107127827) (lf 6107127827)) (node (lf 47834058006599) (lf 8855419032465845207080) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 1044940128856637490) (lf 16443547845) (lf 16443547845)) (node (lf 8658067569) (lf 16375513144) (lf 8658067569) (lf 8658067569))) (node (node (lf 96218610196615) (lf 963883583041880142) (lf 96218610196615) (lf 96218610196615)) (node (lf 43435743043599) (lf 7822284278442500816950) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 129757338239064) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 936859785113452594) (lf 3408193) (lf 3408193))) (node (node (lf 11142112669538808283150) (lf 1080980466318344208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443416787) (lf 9150539933640156676168) (lf 16443416787) (lf 16443416787)) (node (lf 7852679251) (lf 7748542315054057996300) (lf 7852679251) (lf 7852679251)) (node (lf 3309933) (lf 1098989367538040892) (lf 3309933) (lf 3309933)))) (node (node (node (lf 42332338626565) (lf 864783498371137576) (lf 42332338626565) (lf 42332338626565)) (node (lf 4362575901) (lf 7895981175048344272936) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 1004410480452206634) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 129753513033766) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875817996) (lf 900827140340645946) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489704943750) (lf 7822257251347178405932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 129757338239032) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 120959433146436) (lf 3187075) (lf 3187075))) (node (node (lf 1333122668064743462) (lf 1080983768276009050) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8781650092566125265038) (lf 8855301948771138011194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 91268860657676) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342663) (lf 5906071608) (lf 3342663) (lf 3342663))) (node (node (lf 133603213631667) (lf 6715389547731715719196) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 1117010363385823308) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389599349) (lf 8707854071681992327180) (lf 8389599349) (lf 8389599349)) (node (lf 3187075) (lf 7748542345840383574084) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5301739535) (lf 878304193461829676) (lf 5301739535) (lf 5301739535)) (node (lf 1564847) (lf 7379535391378320605224) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 13289119814) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 8560280133385698639910) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551816850932691550222) (lf 954870336271843392) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1044949476249747652) (lf 963864884029259820) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803303) (lf 1044942878508122180) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 14094565458) (lf 3375389) (lf 3375389))) (node (node (lf 102816082649227) (lf 1134992876326060048) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 9150485886046581620800) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449960527) (lf 129751768203276) (lf 7449960527) (lf 7449960527)) (node (lf 3391829) (lf 127557308317752) (lf 3391829) (lf 3391829))) (node (node (lf 7852236837) (lf 7379517370382741323804) (lf 7852236837) (lf 7852236837)) (node (lf 51133398212635) (lf 14965792828) (lf 51133398212635) (lf 51133398212635)) (node (lf 1135043461982748884) (lf 11006574628) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 107214597963792) (lf 8707773038774536716358) (lf 107214597963792) (lf 107214597963792)))))) (node (node (node (node (node (lf 286739) (lf 109964249595920) (lf 1098987168514900038) (lf 286739)) (node (lf 30239992635415) (lf 7822257242551085383708) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191309338) (lf 1004410478438940684) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16712130803) (lf 801730897383931940) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 94568939356204) (lf 13892706439) (lf 13892706439)) (node (lf 11806492703664705601568) (lf 7600923341861002149928) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 1827024) (lf 1925351) (lf 1925351)) (node (lf 1153060609606910172) (lf 13960036394) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1826959) (lf 1080971125838446656) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 9298113870836938735660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 122609506762822) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 16376266868) (lf 3359007) (lf 3359007))) (node (node (lf 8633913990596238000266) (lf 1080956277062172688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410819158163) (lf 981890277923455040) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194287) (lf 909804095509299212) (lf 16175194287) (lf 16175194287)) (node (lf 3473751) (lf 1098993765584617528) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4765048839) (lf 774708756574732316) (lf 1062970472298020956) (lf 4765048839)) (node (lf 8120705081) (lf 7896107269240841109532) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294605) (lf 882810541331480612) (lf 51133398294605) (lf 51133398294605)) (node (lf 113643749955258445950943288) (lf 990882084149493796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 95668450983982) (lf 12013756563) (lf 12013756563)) (node (lf 55531042086981) (lf 1116985074618302504) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 122607492366386) (lf 7315693637) (lf 7315693637)) (node (lf 2056415) (lf 134152364916786) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 116553870311459) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 9298059828740921819182) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 14966980696) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 114361155125298) (lf 3522863) (lf 3522863))) (node (node (lf 130303739125901) (lf 1116998268757737488) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076869) (lf 9298276011418640646208) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419347177) (lf 882782498684698636) (lf 141303419347177) (lf 141303419347177)) (node (lf 3195235) (lf 1098986069003108412) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10403029131) (lf 927848736091652124) (lf 10403029131) (lf 10403029131)) (node (lf 4362575931) (lf 9150566931048665137180) (lf 4362575931) (lf 4362575931)) (node (lf 139103053766869) (lf 122606687289382) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255135803) (lf 1098992669294493732) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 927841589735833654) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 9298275998224501112872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 14965768248) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 14093533244) (lf 8658034753) (lf 8658034753))) (node (node (lf 127005875364007) (lf 1135020366734786638) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 9150485880549023481910) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941613) (lf 1099008066416705644) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 1044949474705473586) (lf 3547567) (lf 3547567))) (node (node (lf 131403384971407) (lf 7084306414808068325404) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364932) (lf 9150566955237920948296) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 114358605250572) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 120952453791804) (lf 3457393) (lf 3457393)))) (node (node (node (lf 81000834017446539126980612) (lf 963877533915988008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094009373) (lf 7822203205952626606120) (lf 4094009373) (lf 4094009373)) (node (lf 193520221224992) (lf 1004423674591936554) (lf 193520221224992) (lf 193520221224992)) (node (lf 68727329235005) (lf 909818389160460326) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361549) (lf 954870335869190202) (lf 10537361549) (lf 10537361549)) (node (lf 57730333745221) (lf 7822284272944942678060) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 122608834625596) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 13288276038) (lf 3350935) (lf 3350935))) (node (node (lf 15637749925) (lf 1135039058432458864) (lf 15637749925) (lf 15637749925)) (node (lf 131955422773448) (lf 954865381221695546) (lf 131955422773448) (lf 131955422773448)) (node (lf 1135039063399416036) (lf 765688906493804556) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391821) (lf 909834881834975288) (lf 3391821) (lf 3391821))) (node (node (lf 1089973376418857106) (lf 7600833263271384809500) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882133) (lf 1135043453861691468) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641320661) (lf 8117315080136474017828) (lf 136905641320661) (lf 136905641320661)) (node (lf 3359103) (lf 990906280384888900) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 116561319460880) (lf 1062963874825601098) (lf 1335431)) (node (lf 135801968418983) (lf 9297996768450533867548) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 122604942458892) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 801730899531415588) (lf 16577880279) (lf 16577880279))) (node (node (lf 149534722342924) (lf 954870334929666092) (lf 149534722342924) (lf 149534722342924)) (node (lf 17181450430) (lf 8855301938875533361192) (lf 17181450430) (lf 17181450430)) (node (lf 1990891) (lf 1826904) (lf 1990891) (lf 1990891)) (node (lf 1056879) (lf 909820588183715882) (lf 1056879) (lf 1056879))) (node (node (lf 270365) (lf 1116999922857476160) (lf 270365) (lf 270365)) (node (lf 120410416439435) (lf 7084369475098456277038) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899561) (lf 1044943978019749958) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 14764703832) (lf 3195173) (lf 3195173))) (node (node (lf 24741897609229) (lf 94563100622864) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056162730178) (lf 8855365002464456196160) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040911023) (lf 1098955282677432332) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 1062970465587003448) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 1098993765584666706) (lf 11208351879)) (node (lf 33539064487979) (lf 954848888547278876) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1004418176631062564) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 7305793448880598712356) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1745043) (lf 981880387217866798) (lf 1745043) (lf 1745043)) (node (lf 97926681115941660810297348) (lf 7896161319033439420456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 909832140035276850) (lf 15906709733) (lf 15906709733)) (node (lf 2023615) (lf 13556596792) (lf 2023615) (lf 2023615))) (node (node (lf 1026915284316102818) (lf 119859854393420) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 59929625468941) (lf 8043735274921919152174) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255266891) (lf 134155385569396) (lf 8255266891) (lf 8255266891)) (node (lf 3359031) (lf 1062947375842525234) (lf 3359031) (lf 3359031))) (node (node (lf 1062944631225090188) (lf 963880277192015888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544200349672429731908) (lf 1117002666804346952) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445818464107210014928) (lf 9002893890470824935436) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3178857) (lf 1044943972181000252) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13624270987) (lf 1080953531236483100) (lf 13624270987) (lf 13624270987)) (node (lf 4094124077) (lf 6420241649148895789096) (lf 4094124077) (lf 4094124077)) (node (lf 138553297944788) (lf 12819185706) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980598971) (lf 8707908128071660404772) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 981884785264377910) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 6863008545114027376684) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 122609103093816) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 15838576700) (lf 17249050873) (lf 17249050873))) (node (node (lf 8486322021408760414342) (lf 1080980471888609364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858267791) (lf 9150539923744552026166) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792233005) (lf 738667308461096972) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260741) (lf 8560280139982768406578) (lf 3260741) (lf 3260741))) (node (node (lf 1071961176664260750) (lf 7822176177757792567324) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 1135020364117164108) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315699) (lf 8117513225325939146764) (lf 16846315699) (lf 16846315699)) (node (lf 3178869) (lf 1062970465587003452) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10470137994) (lf 1116999921246863400) (lf 10470137994) (lf 10470137994)) (node (lf 532543) (lf 7379517376979811090472) (lf 532543) (lf 532543)) (node (lf 876645) (lf 14966734898) (lf 876645) (lf 876645)) (node (lf 114852675792889672121417788) (lf 1098969576328593446) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120956816408716) (lf 1116999922454822970) (lf 120956816408716) (lf 120956816408716)) (node (lf 13490512069) (lf 900814488574951468) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 122610311200828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 13960298570) (lf 3293453) (lf 3293453))) (node (node (lf 90068884478223274941366282) (lf 756690501989793808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 9150566947541339553850) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 107761535320076) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440975) (lf 1062957271447273528) (lf 3440975) (lf 3440975))) (node (node (lf 7852204083) (lf 8855211860285916020764) (lf 7852204083) (lf 7852204083)) (node (lf 5973385289) (lf 9150566961834990714964) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 765702100364902436) (lf 136905641205973) (lf 136905641205973)) (node (lf 107215269134371) (lf 8707809066472044118084) (lf 107215269134371) (lf 107215269134371))))) (node (node (node (node (lf 1597579) (lf 131952334995472) (lf 990902974870650954) (lf 1597579)) (node (lf 1107989974220161190) (lf 7822284264148849655836) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675162) (lf 1004396186398179364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 909817289648832548) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1080958479508570156) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 7822320299542938452008) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 15571083368) (lf 1990819) (lf 1990819)) (node (lf 14093889000144529899582) (lf 114360618287146) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 303139) (lf 927851487487967304) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 7379562416274619760686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835670185) (lf 122609506795594) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162407) (lf 127558113624156) (lf 3162407) (lf 3162407))) (node (node (lf 59926403964941) (lf 864791188308672528) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 9150539929242110165056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186217) (lf 945832893065166860) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375457) (lf 1099008059235991608) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646727) (lf 878304192388087836) (lf 1062970465587003480) (lf 1646727)) (node (lf 94905178124558541550600218) (lf 1116978477548535836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 1062972118612672548) (lf 8389369933) (lf 8389369933)) (node (lf 136905708437736) (lf 8560172045895129923620) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1269787) (lf 1116999921649516590) (lf 1269787) (lf 1269787)) (node (lf 125357748953282) (lf 8043744278822639026216) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443613413) (lf 122607492595762) (lf 16443613413) (lf 16443613413)) (node (lf 9445859000902036996286) (lf 14764703800) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 30239724216359) (lf 138549404860492) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601103884) (lf 837769591349788726) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726091) (lf 1098993765584617535) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 1098976173398392882) (lf 3506491) (lf 3506491))) (node (node (lf 1433647) (lf 116553870311440) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 7896161336625625464904) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731804368) (lf 8707754992490189996044) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3178861) (lf 111056580591676) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570860077) (lf 774711499985092648) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 105014769418282) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846250171) (lf 13960003622) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025421) (lf 1135014320695902262) (lf 33537051025421) (lf 33537051025421)) (node (lf 7896134315035445444742) (lf 9150404810258172526636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 14965997624) (lf 15638257831) (lf 15638257831)) (node (lf 17249018049) (lf 13960249412) (lf 17249018049) (lf 17249018049))) (node (node (lf 57727112241189) (lf 1080981569252753494) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 7822284280641524072506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623227781164) (lf 8117306059743079727116) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3211591) (lf 111055640952888) (lf 3211591) (lf 3211591))) (node (node (lf 3959873587) (lf 9150341751067296202780) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788950) (lf 1117009263874179148) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131123) (lf 1062926485121859596) (lf 8121131123) (lf 8121131123)) (node (lf 3449251) (lf 8707755023276515573828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171471) (lf 819749701120606252) (lf 1171471) (lf 1171471)) (node (lf 1581247) (lf 8855256902879259574312) (lf 1581247) (lf 1581247)) (node (lf 876579) (lf 1826876) (lf 876579) (lf 876579)) (node (lf 139105067180253) (lf 91265371176998) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 105564055633984) (lf 221207) (lf 221207)) (node (lf 14027399365) (lf 9298059827641410191404) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 1004418178778546244) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490065) (lf 127556905664586) (lf 3490065) (lf 3490065))) (node (node (lf 102815948431499) (lf 85767007469584) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222141603906) (lf 7822320312737077985344) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211047) (lf 9395961868) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 1044946171204288568) (lf 3162451) (lf 3162451))) (node (node (lf 4094107685) (lf 783712102170083356) (lf 4094107685) (lf 4094107685)) (node (lf 1794139) (lf 9298276022413756923988) (lf 1794139) (lf 1794139)) (node (lf 1135043461982863572) (lf 11006345252) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 94568939094032) (lf 1098986069003272260) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 2483134469) (lf 138551552344080) (lf 120960238452824) (lf 2483134469)) (node (lf 35737953558569) (lf 9150449837458353291292) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869909) (lf 1004400584444756004) (lf 6241869909) (lf 6241869909)) (node (lf 66528306077753) (lf 1098968476816965668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10109185075051814371347) (lf 837765199141748782) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1663171) (lf 9298059825442386935848) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 16376389748) (lf 7852597349) (lf 7852597349)) (node (lf 2105567) (lf 13960101938) (lf 2105567) (lf 2105567))) (node (node (lf 1351843) (lf 1080973872671359048) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 9298023799943902789678) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150634525732254580904) (lf 1044946177043005514) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162411) (lf 134155988795496) (lf 3162411) (lf 3162411))) (node (node (lf 59927477723149) (lf 900825483422728208) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610195) (lf 9298122889031309770816) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200706664) (lf 7305793435686459179020) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3490145) (lf 107758045659196) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885787659) (lf 900827138327379996) (lf 1099008059235991640) (lf 2885787659)) (node (lf 1126004372998078634) (lf 8855392004271011168284) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 51132995575837) (lf 14966636582) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615723) (lf 8560181053094384680996) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 6107389979) (lf 6107389979)) (node (lf 43435608825863) (lf 9150566937645734903848) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443547813) (lf 1062972119552196658) (lf 16443547813) (lf 16443547813)) (node (lf 1056893) (lf 13153894460) (lf 1056893) (lf 1056893))) (node (node (lf 127005338443943) (lf 981897979403911246) (lf 127005338443943) (lf 127005338443943)) (node (lf 1504262753983479878) (lf 9150449851752004452406) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16846250187) (lf 134155384815704) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 8117477217419641045042) (lf 3440961) (lf 3440961))) (node (node (lf 11142328850567594852366) (lf 1117009263874179088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134705007206597) (lf 9298113886230101524552) (lf 134705007206597) (lf 134705007206597)) (node (lf 7718199347) (lf 909804096448970764) (lf 7718199347) (lf 7718199347)) (node (lf 3342701) (lf 120960238452796) (lf 3342701) (lf 3342701)))) (node (node (node (lf 24740957921293) (lf 107213658619944) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389140541) (lf 8043555127638289121320) (lf 8389140541) (lf 8389140541)) (node (lf 1827023) (lf 1004411579963850794) (lf 1827023) (lf 1827023)) (node (lf 68727732019293) (lf 801731996895559718) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164998020239958042) (lf 102265520750650) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1646665) (lf 8043618180232095678508) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 134155384815672) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 127556503011396) (lf 3219847) (lf 3219847))) (node (node (lf 1333122668064743460) (lf 1117012567442522202) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 8781650092016033906830) (lf 9150449853951027707962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 747674507715854348) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424585) (lf 120952453562424) (lf 3424585) (lf 3424585))) (node (node (lf 133603213598867) (lf 6862963500321660567580) (lf 133603213598867) (lf 133603213598867)) (node (lf 122060220809414) (lf 1135024762163740748) (lf 122060220809414) (lf 122060220809414)) (node (lf 8121131093) (lf 91270471270436) (lf 8121131093) (lf 8121131093)) (node (lf 3391869) (lf 909834882774548548) (lf 3391869) (lf 3391869)))) (node (node (node (lf 5301985295) (lf 864785697394393132) (lf 5301985295) (lf 5301985295)) (node (lf 1581121) (lf 8855274917277769089064) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 14966898758) (lf 1925349) (lf 1925349)) (node (lf 139104664527069) (lf 8707908129171172032550) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269903) (lf 963875884313002048) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 981879282807177260) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1062972120760156228) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391773) (lf 1704024) (lf 3391773) (lf 3391773))) (node (node (lf 129205167055019) (lf 774711497837576208) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953392339) (lf 9298059838636526469184) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449731119) (lf 134149814779916) (lf 7449731119) (lf 7449731119)) (node (lf 3424597) (lf 134154378182712) (lf 3424597) (lf 3424597))) (node (node (lf 1387172460931514418) (lf 819740899189112860) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 50033349713947) (lf 122608700391487) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023543) (lf 120957285662756) (lf 2023543) (lf 2023543)) (node (lf 102265520603152) (lf 9002920943954426413126) (lf 102265520603152) (lf 102265520603152)))))))
set_option maxRecDepth 524288 in
private def p28055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105e22d8416882b116c20a441988b610628a8c29d22a10e3e150838ea223048c888515f897e41aa098c11f026141e622e9078a13b049484e508584f642128aec0a501651c2638480fca2b712242fa471d8fae1c72398c7d70e6145662c385b0a2af00bc8a7814ca2ab12e415c51538ab2157c24c45b9819e16e20e4c6b7039204228a8c03309c20b728a7c08501020072157c293055d453624580110299452e13d860d04254526366846887270a841c95147886a44c23c1c0b901bd03ce362914106e21e343c787e90fc21e5c3c190f501e60f5a8a2c4af0a3d450e08787a301be1c163a38704a26304548985141817e191c89fc371080944f6327823ea277160c2c08498842309ec10851398f361f563eb87d4a26f1a6c3518680872717441c951358da2158c341513388ba184c16783e2872702ac1c951318d9a11a485586eaa25f02ec1b88402a25b0a7c2a18498848309e412047218a5600fc23d816f0f5a1ce4390512b814a0e52894d1232249449e6198c2f073630c2892c02b029d0e3e22d845d071d448e26f84db0d6d44860cf8d4aa23f0a840528392a23b193c12050a18da2428288dc2a10725446609084d702951d8603d82730af61b2485d859d0e4b1d84392511780f60702121c2790485445613c864f0485444e06280eea223150c02a8186a21f1aec2ee866c83a309f40e8428b84ee0a2a099c11f097e04ca886c4a109f1442e0e691098b1e162c24c510587960fd2155c293055536b608d803f02e12bbe4d58a2300be2bba38fc1970e3d36866d08dad1b520c7c6ee4dad9b42441418e8daca20f047c1098150a20b0c8c6d0cdc31b820ca46d051038d461a6431c4ff9864a0c847fc5101804243ea87fc2790b86171c11f50fd8236010c0b850fb894e0ac238fc32d094e14ac149811b007e00840b8871f05611d463ca87508263130409850f9897e17d2807c4e1201d43de25784d7218d43d61f88468a1e71b4c34350f1822643be03d90ed8f3a1bd63e486f5012543ae2bd827500f606fa874c6d305190a1e35f826f022a098c14350e78d820a12872c6c908d51a2e035868b005e0072871c4a50cca1552870d0c70d9e1ada86fc29d08be117416e50dd893217942b350db81560e5a105c2730415436625a812ea14f09bc85350d7853a00c404482dca1ab012c18a50d38e7643463f4872481bb11ac06e90cf8f3243363f086fea1971b242bc83450b3a43263b0876aa18f192c3248498a17f109457f412f823e04ba0a6c121029941460258316a01f04848284fe99e0a0c7c777428f84ee1b5c1474dcd9b9a3fa485f8fda9b9b403c190831f1b99403e807832d1b75431607c8090a18719342258686a18302ec20350bf864e0c7c6d150bd8af6167285dc57b026e07021adc45f01120d6a85cc04b063142de3288385082d42d685a8fe90656373285ac329065e368a859cdc9204e0cb47f350b1895e14dc2b550af822a429c856c46b21571d0c3cfc7a10f3d42a6139821f214f045414450a584e604dc2bd81c101f60832851c2790cae42862c086b6a13f17b4342509d8ba202ac0f2509b8b82126430485f8a11b11ec8468554a133133c01382c6a12f161c2da509586de0f1a31dc64f0d6d18de31d869b0c6d424e3688680a1231ee4388508f8cc60cbc2aa508d8f6e1f743d2508b855a42262aa90818e9a1ee63e987b88e3f420438f508781da01ba842c6170425420e09584f10aa142063ee8748a0ff011c0228108a0fb169c2d086b6a0f7173c32c81e6a0f3185c1f050778c5a18bc35b50738b0e07422dcc64d082d155e14f90728aa7155c23785528b6716cc34e85b8a0eb14a41918554a0e7150c02a8316a0e311c427b506f814204221adc59106b5073e13e81cea0db117c2c8835e8d17039c08446898d121a64345504d824a413238dc45f06b51b9e373871a8eb71e543ad47618fd21f0a3aac7dd0ec11b7636e8754a0d7047c09847698f921da2830c29b20c11dee3ee871e8dc31b843bd506989920b123d8c4f90dbf1b7c3d8506789f211cc2f150638966418a3abc6df0ead41963b087dd0f6d418e14d82f5056d418625e83c50571072e13e81ca8e2f1f7438b505f823e04ca82ec09520b71e742b8c7c90de915b62b8847f0ad90a3613b828ca0b319340638416a0af01ec04950558a9e018c19a50538b6a12bc2db50518066053a375c26f050d1ba62bd86c900f6044c23587970f3a1bac374878d0dea1f1c2038091064e166a2fec0a303c917de2fe84810bed29e682882270432089453c5051a0a22cfc10d8a90a0a308741148a6c96b7358c0ce8e8a95d3352c70181971bd92b7e574825b048e2b7c20f8adc95d341445ad824f083e2ba25adc41f16b54146573824f16ad413605185c703c93d9e8268f79065a3d9a826c32706423dba79bc32d1f353c9e350869f1c5b03a40844e139c2638b479381f31efd38b60fc81eb1e91384e7998f5903de3f02704c0ff01dd381e7c881fd1c3504ae08b812a9b3b381c7048f309b07360c6a881f51b3938267048e2d03da3cda703ce0703f207ac0fb8e129c0b41340fc81f71c09413e4978371125938260f781fb1c11412e1fc892e9e63412c703cf3103e607f47034f319c3e07c4798504d9bea07f475e504b9c2a3c8c0fa8f62a09306540cd8deca08f411c6eb832b206d411e19683291ba9) (q (ReplayFast.packedGroup 6 0x1d0a913c07d012148960248070a1eb15e403e90f4a447152c8fb51bba3760a32910c1732229487e0b58237817208da060c0c10186007211bc259046d48763c7876ca437031488a521985760d12902c57b00f61e5c3ce90d10ae21eb487592050121485e34d86a30d0d485637887bea42735e46b7831d1ae548460b68e84a41f0c84770520d8c1e1ada905c3010afe0d0a904c6530482481e2e586b6837f15fc0df47a782261e9a902c1970b35480e36f870ea4031d0c3cf846ca3ff008403451fda3fa0cac1928ed4a3fb3b741908ef4a3f715040c451f98cae090a8fbc07b0af643d28d4c265235147d603d8090a3e710ec8f8c6bf08d546ee0b986990d3a090c07f91ba846f190c11b51ef8a72060a8f6c45d021147ae36086eb0cde47a63d5873ca3cf044403191bea3cb02b400e51e3827608528f0c78507b1477e08a9116a30f461c2cd51dd86fe0f828b3c6c922ce45828edc1cb03a2162c0c351d98e2a1d4a8ebd05b08d9475686886f2a3a7191c1808406a3a301fc1a251cf887646428e6c6d90519472e32c841aa323043c02f916123221e7407c8571012147262b08498a38f106c20c837f08b147161f482bd2387181405a83d8a31f15e48c751c180f646fe3759195012146f632980c903be09128ddc173039d46e633791b78e0a1f928dac02b029946ce35f84370a9e46c68b3846aa18b431407051af89ae05328d6c4b9056546ae8ca86eaa3531b0437551a7897604ba8d2c0c70831468e07c85790685468627082daa323043c8c8517f822601f42bc917f0b35467e06886590831167e35583e28b33167c3478598a33b043c235519b821a466636586eaa32f024c8cac6f70e85464e36686eaa323458486780e0a22f1b3488b518f80fa0d0a8c6c7ad0b39462e07090cf08d546262bc82bd06891f363a287cca30f46042365185a20200ea8c1c46b23031e7c3e5517f8df2024a8bec76b0de545ee2c381cea2f316440e75177a15a0a128bac57f038145ce016803aa2e312cc159516f812645b637c859c8e0315c4380516b8dc21d3a8b4c6410809459e33791658f561e628abd0ed22c144a63a886faa24312d48355117a15a1baa372c6e50f2d442e089806320bb417423551018052042287dc6e30df543de257851a8f4f41748b040fd81fa1e9a87ac0910b361be637c87cc8b5f16142d750e785920f8a86ec641218142d603e8092a1671afc21d8468a15f1eb42cd50a98b0e0732850c0ab0ba2079a84fc00d0165072613e81c88e43046c390508f896e4372845c2932115419e24f90668dd3108437440f38c0203ca834c27d22153fe6090912881bb043c06e47ed8242455a3f5c6c521e91fa6252908e8fcf09bc85747e1a16a42ca3efc3271ff11f7619691008faf192c85047d3833644823e8c275222d1f2609090f68f8f09bc87347c1852643ea3d0c29520d11e5636690a88ee71b3c84f428984de0a220dfc275037d05c608d817082df046c0b7430b852e0c2a3a3c11120ad0b0e14a82c2858f0a54163420d84e6083209cc1190271070613a81c0837b09d40de4307852e0c1a142c26f05090a0e1378282850309bc14042ad85260ab2154c29305510ac614982b086f70a641bd42c5852a0b121bbc29906ed0de614c83788e8b1d1c3a247278e8e1c9a37cc7470df103f63d080fc8e071e8438147398f421dca37bc7a10ded002639c80088e2b1ce438a46f18e721bc2371c7950dc51bbe3ca86ee8f5b1f243e347718f921dc23bfc7d70efd1cb63eb872c8f0b1f5c3c2475f8fae1d7a04fc7e1013d1eae3f087de8f1f1f843c7477d8fc21df23b3c7e10ecd1cae3f0872a8e471f8439147a58fd21e92372c7e90dc91e363f4878c8f031fa43c0476b8fd21daa399c7e90e651cbe3f4872e8f531f043e847938f821e4a3c5c7c10f151bb63e986ec8e171f7438546db8fba1b6a3bbc7dd0eed1a5e3f686968f4f1fac34b47a58fce1a5a23dc7a908f51e0e3d3847a8e171e9423d47078f5a11ea37dc7ab08f503f638580fc8dcb1c1c07e409f8df6027a004c6e500111b8e37180088db71b6c00446ff821e11ac3cc87e10dfe1e0a8b1c3c1057108d61388234846f09c411b4305852e0c12184c29706110df614c837ca2ab0a6c8aa45b988b616e28a4c115229144f613c913ca24b0484892512d824644b288ec279223944ae150912aa2c3044c87250a78d9a429a87ec53121f9435614f90d4a1b7174486d50b9853e42e283dc12520f5414614f9050a1330a5484c50b788b642da839c27d20e541662259058839b09f40e641d384fa074a096c11f02590d7e22f835e8303048c0c04185824606120c1c12303050ade14d82b68827116c20942b585360ad215cc29b05710ace14d82b286370a7c18d4315853e0c52189c29f062517f609285fc86b3117c1ac435788be0d5a1aec45f06b9085613d8214842f09ec10b424584f2091211fc279047d08f613c823c829f04840a7414b8242052a0a8c12102a1061e091818683c304940f041e5824a07921cbc2a1072d0e461508390829304840a442db853a0b6a1f1c45d07c50f8622e83e0842709ec10941e9824a07a20f1c12503c5079e09281e68313048c0c442dd853a0b7216cc29d05b10b5614e82d485af0a7416b4317853e0c5a18cc29f06310e56150839487bb11741ee43df88ba0f7a20dc45b0835) (ReplayFast.packedGroup 6 0x56427c532f82ae04e2648c041064a3242996c22d03cd4cae26a82d8a6530014163532586de107499253278c9a104a992c41307f20c945e9532387f22f4a990c537062d4c7e2f1854b09e94c762a18318a407480c095531b80820c9c0335319889e031c22c5317889e116498ac0c708354c46020852926214c4e29581971b594c461938306a61f0cb4156530d8c2e0f72982c47f08fa0d1c16c800b062d4bee01682dca5e745ac15852e9881244aa914c10d245142c604e85bf06f9424633f9083896e17ea689c31f0a52155267ec2890fb71d143ed47bb8f521eea66dc6c7051133261328ae09983123c2f94cbd8a56154265cc00b00e132d613c827b24b532b6009806e9953067409547e98a561fa2648c3f9061130f6848855083b301a42179074829330f40ec8148991316a48584c7d836a06ac29c818883b309ec13e81652231052661e81d9029130d63ad86fa82e31dec0b84c27890e15ba0ecc161259105260a481d9186a128c2508c26986b33f42568c3483b305240ec8c3c9847121c2b34b378a6e41420ecc1d919122cdc6138ca903da332259bcc89166e30746118c2098a7171405283bd2235308e0f58c22966f324459b81f103da331259bcc8925f6330463e8cbd166e314c0118cad0255314e0c592eb18a606346524cad85c612dc389870f0ea21b7c157910d0732186c2fc85f70b8a19fc65a83a11971324664481f518d907660ec8c6d191309e413d827d03c60784244800d02a131f613c827b195a4ba468941d983b23252383c0490311076e01f806683b3306463c81d903da336a0ecc1d919024c240ed852b189d076e0ec8c8103b616fc3834c578dbe13da383c707166f054c964470780464bec13d827d00560544243930d02561c4c3a88c7d19120b8c1568329065a32449798c0283b7008c1498b37023a09e438387152592054c09581ed031606440ed911118ad07660118293166e047417f831f0a52076c0ec86fb0e0e11ec3a887150f72420c1564b3784f609f4261930483b71aa413c86b304f609f40c5930d090e15140a8800b0301076613c827b03b6076459b530d84f209f40c581910306313a985c48702a14c2613c827d260f150c02a8188829330f413d827d029211f4982c02b02a1052615b8c3d04f609f4982803902914c160158c3ca607121c18b5301858e0dec97fc6e10eb11ba605f86470dd11ece24f84f90f661ea421b85e2a5fb1b3421087e6a5f709ec13e92f989c200cc0a850b98a6e42e297bc4b322c54bd602087130dde01a2979c40921714bc601682daa5df010c2988308a5db12f4976517185f245c2976c3bf05714b6613c827d25b14bae13c827d23dd4ba62e381e2a5cf12ec0d4905ea5cb00fc03452e3809601ba970c2f505654b7e2e292dd896217e296dc0ed01654b660248180a5af12f415952d58d421abc31c510d85c6132488652d38b7e02741bd52d185f20ada967c4bd05714b362e2912aa597416c95152c984f609f4963c02b02914b162bd859aa587097c3e352c184e2190c3d252bf84a6097c5a951bf822246fa8ecd1d902554af6091812103994aee36a85130b61481e2e79206a573190c3375247803a453c92352b787c24ad634d86ab0b611e1e1358b608f0301f43c387810ee21e5c1a2868f25454ace173910ca563034432c8416a55f1b3c2f68634a4b31afc92c5195a32a0a22956c0b90c8608d2955c6bf084611aa954c4210602402a953c6cd25454a960899226a547044c236420d8c0a02d410652a18876038294fc60107ad4a7622191b8a53712b41575299a2ca19c28dcc25923714a5e301820ca52b35ac0ce8df4a08b4a547c9862120894a5630e86231f2d2c2e94a8b0b084a27ca94ac423087627b2949d1110246106c02880cb030e124400e52918c8246c280ec6010c513f866d087df1fc20cb480e40a981520422947d0191bae0c847fa528d886e10e42108a48a5170dfc1ee528981de444c0618186a08f411c7f95287886e10e42188a42a50b09e40628108a463021c2c29230a507031412150538d32194c32b905309314a062c8808906b949fe0c78c18a4fb37dc6b6818f1d09494605a9250a4f7496c6ce5279809249e2920d241055949e629c8184a32704548c95277818a44724cdc219133549d62e385f8a447017c6a5452382161af403092228a43148423e8522a18b042c37b8703218949ce030810b23e747cc938d05b012149be0629220a4db05cc12150f58d92044c87a526b810a05140e85269809601c2933c4b70be9494e2c89252a4cb043c8f952638c8219ba39bc73701bd498621d8437146d41ee351907b0425497e3b8879ca4bb075c11a525b8146078292cc46922ca19b28d8c6bf2361495e8a781d0a4ab0a8414f8414a4a702240e852518c0a082a927c03523c302bc00e476fa3c21dba8bed17d01252dbe321864116dd1c06049870101bd4936146924b8d36478a924d1b701c11cde3818736a37302e432191b901c142be2a686bf22c2459c3ce8693215d1bfe21d86fea48f05d40e7524583aa084a8bcc08922f1490e3788752a48313e491fc6df0e9548f63548686a477195c0bc8242a41309e49045239a202007291bd16508d13fa67f48ed6a46b11fc24785f8825f12fc09752338976417a918c2cd06b948be235922da0b647d2915c78f0f3148a637580e10e06))) (q (q (ReplayFast.packedGroup 6 0xff68358c2887f71174356845b17de257c1e390db060e122401c821322490f3e1fe83fb01f9036622e845b08be2ecc5e38bc3067a0cec231846107fa0fec1e883cf01f9009635680090d3e18c40018c9701b20094370c61f0c3a335a012c02109421b849ac874b0dbe130c012476388ba117c62391511a11036664b87630996132406c4763992e34fc01084a10dc24d643a586df0d5a1a7c31880250e57188c66f46e1875a0e9c69f44c38042128422d84730996132406c84c3075a0f1c9ac8bef0e9e108c9b044c38042117422f839107324d643a787a90bc6199c620915119cd036622e845f189a454468a402586560084250829308ba116c0128d231a7e0e9c9ac87490eaa036426182a121b60e44661811d0e162f84181c45f060610940588a3a8987116c1e38d3907f22fba183c45d08b64d3206cc45d08b611d42dd8c91269a34e2012c02109421a9c34f845b075a4d643a787a9004a0f1c5f784230d0a2fda012c3ad0942117422d82a121b602941cb85bb0902178c3338025184a07d46534025a0d6054c9598cec8007002464b845d08b634746a2849f03b200941cc800301b233ec19082b10e961b7c1838d330542436c0528cbb1a760e5c30e92b30902054c0fa906b18650c1e68e8009004a425406ccc971a8a1a7c356936f1a6618c469d861d01b2117422d845f17f22fa41808bdc80070e640ec80010006008467d936f26f634cc69d8d0d0b7a0f2c1729300804b0094010801f19f630cc26082b305ee34a2012cd45072234cc2de8c97093e347402084c3060e455467d83a50642117422d845f17a22f4c5e682b106ea0c0c012874889870e446998d43064e351464b869f0d5a18c469d839f0c3a2f5a183c117023630cc63384bb034a417a0ecc45d08be132c2648c4922a23432004c00920c21b840ec84c319f500963aa8297004a0c1a261c3210042325c250838f1a66010414b845d08b6117c3958bd117a62f3449382b106e60dd41818749004b1b6c38580250582130a395c38f1a660e7469d41d98dc21a9c395876303b20e3c1d38d3083b30c9402c81d88ec70e84992472b864a0e3c02c86a70206116c67b83f9264a10d40778a328dc30e3c02c8d191a3a33cc19583a103b3040c22d8bd3084a03bc51740d987964dec686409987f242c2004cc9707320f141de809903b200fc08d80d91a7634cc68e8cfb053214c4250802106420ac43a487530eee1cac2228cbb013a16fc1bd80090e160f2c01284c38986437c68640d9992e0e641e283bd0132076401f811b00b2040c08380570d4e1b8468c8d1b19e61284010832b05621d243a987770ec611d452380d91961291e1de8d190532346c1cc809d06f600241e580251a0a437c14e848d23c11d8e3bb8299007e046c3958445196202742df837b00121c2c1e580250986437c682472b8d4e040c12146e18d4e040c298872b19ee0fe464887630dc242c43c9c0d919551cae29883250942008415887490eaa324464544458b8e0de605181e683b31a9c0818c5d18c2318c63384a100420fe49ba87490eee42c462a80d98b8e028c12181e681330ef41e283990d3e1174356845b01320de40ec8cf919ee33cc67d83f90fbe03620eccc9305261f743a687b90ea61bc43a48755065a008464b849d190601042948c91061207640c5819d026630ba0ecc04103b10de634f845d0d5a116c6908d431a7a34d467f832107f203665ed83eb0c722f8204cc3bd078a0e6464b809906ee30a46198c2f185a1284010832b26b20fe402087530e9e1bc43c98c2501b201a4134844486ef06940994099992e0e641e283bd06ee0164353869f08ba040c22d80ef013233e467b8cf319f633841fc80d9148a291c2f68a49051a097c99f4099803e128c04c82af26b20b9c69d4099803e128c3a487530eaa1ddc37887150256056c6678321008201a43958cef19d60fe42ea8ccf21620c84020830500d20c240338475021601f41be809901360de4395c0d919b10de65fe81ff0e561c221bbc01f0946117422f819919c233bc6768ceb19d20fe49ac87490e2e1d543bb8c91216211c423a8ca706fa0ddc82680050796080c6739151265e3102161c6dd0eee0dec1bc847306020b0a9c0d1390c554dfe0b08214a6f7117422f937aa6fb08548264c2788fa309a9bdc02d05de0b5a9bcc67f08b60f0c22753778972458a9bac32105614dce25c937185ee0ada523c45b07d6291a9b7c3bb07211fa60cb87e8a6db117422d845f062a0c4c009848f072d4dae32e85f4a6d306c4099536788b6117c02a854306354d9622d845f062611fc15c53638d1e11aa9b0c7a90bc54d7e22e845b26954d7622e845b08be0b5416b848700160c6a9adc02323b20ac29acc32b056106fe03f81be97bf117422d8bdb08462f7a9abc4b9056d4d563658579022246368c68288a6a71b248b09351a30216728c6d18d0e814d3e08a86cd0c82108c12f92c323d347a4336534d814a0e5a1c8c45d08b60e421c7c5c5071d0e460528390a6970a8486d5349897641aa9a3c45b08be4d1629b8312a68700b416b46718d7e19c2521ca43084628f2909c65901a2090a8fed1fd24254d06090811f02d1468601991a0a67f1074211841714354cf61b0835ca67710cc2ed87eb267344e431453378daa18e231dc6d10c754cd691f84f6a6670b9c25093318c46) (ReplayFast.packedGroup 6 0x16ec0ec830702a6318c8af85bd193d041e2738375192e127408d810708f211cc2dd83070f66327c8af815303b633e467b87110f5e13e416f82e526ba33c20edc5bb060e11cc24e8021065a076469885bf196e111469d83a1045a1c7a0ecc2e7256648fc156410789ce0dd464b849d0d4e1a7c35681070d0218c40ed831b0986076218dc2930a56046c23d870b1a8a34ec3a483ab0fb9076e29581970236127406c8cfb1a020cbc331896b2119041e295811b093a457c0a98107060e076c67b80d90f620a64388935d0f5e0b7c27c41db8a56065c01f849d00420cb43de84c5098e132c26481d90ec60b9c1d382ad21161c7c3a487530cc2197c138877b0de21a5c0b781db0e4e1f42083c1530a56046c24e93670d6a1ac408386ad08b6117c244848f0b8a171c18d800b21be1ec43de84cb09921bb23dec2930a56046c24e878308f61b7c9598d3a8f6333dc06c8cf919e20a643c182e50f611bb662281cf220d11ee1968021052614ac0cb811b08f61c2c84686ed0e924b9422087dc8f6714ac08d849d0f7a0a4c3d981d91a660e942de91290fb91ef629581970236127467b80d90f7a33ea273c37509cd1ef614c832f0cc616f484644e7a6ce325c273861d18ca33e469d87b385260eb43f490810fb9139e9b38c9709ce319467c8d3f032e008419687b305be0b8c9ae8d088f6714ac30d849d21160ffc32e85bb21f1139e30d8c97093a4d9c3d98c6719f635140cb852b00420cb417384bf2116139c9b547b3992e188c9b38c9f18b21ecc099818b097e0cbc64b861b093a046c29584e7060e17e42fa83990cba15543db87bd0ea20aa467b80d905321c423d9cc970c460b7c17282e726ba3d92273c5bb18f6008417383ff8a56046c24e8293055a1d243a6870b0f72139c2a8437589824dc464343738bbe2fd214bc3c526c9045e0048003192e30dc9b68d35052e128408b8cfe852f325c0018009186e4db469a936718d20dd414b805908b6117c189852508fe045c67f802106e61d2415783a526d2351a1b9c11b15fa062c82f411788b6117c18a800b0626121c86f8d1108fe325c1ba82970d4e1a7c9b2906122c60e646a386811a8604c469e85bd02a618741e587b317bd00260018c9700120ffc1b98297022e4db469a429788ba117c26584c916a1045e5fb9367052e128c08b845b08be2bf4292831297ef4d9c14b801f09461c34095815b19b92bf614c877b0e1636b42df85bd045a32fc2228d4686eb0b7c9ae8d1105ca34f21b9c3ff0a5600fc001936700120a5c00f8c970946049c08b8059035e116c22f936d062a0c4c645800b090e11fc86f8c7f09920dcc197832d1926458c63d43738532117422d845f15fe2be457e837505820dcc87d47118a561dec38593130b7e16f41168cab088a3402380c3c126c90ffe001936718a10a5e0ce818f18d100269a38003800600241ff801f192e128c08b8c831936067438083270a520104493871107320f041e182968e0332a427dc15b18e50ffe63b81fd193e07c42318c6e8013000c00483ff004231ea1ffc3c117de306a004c00919360ffc60d818b24650ffe001937707fe31ec4938c97093e320c6458c1b00820c841d282b118ee1d243a9877b0de201a491981a518a2094487e446188b6113c22a839901aa0ac4921806887ff00240018c9b26f2327a004c003192e00241ff83c3193d0ffe24e8c83193e306c099818b17de13ec63d8461191d0026001800907fe1c046414bef89820ae2380c529064e1c0437887bf21c631da380c3270082116c03480d508a113ee19385290082116c3a9874d0de22fba1ffc19f18ed00262ea8c97093a000c493839907821c041ff818b18f6320c6478c8b1836002430e82e70b7a1d3c3a5812d0f521b7c0a985e30a9a13ea380c52919050ffe64180030782325c493841d18f60c9c02085d5093a00243a487530e9a1d5437887b919164c44184931b00d2438c1ff807d02161c0214bc2970e1a1c4c3a8937519ee340406c85bd0e151c4622d87130e221bbc5f7c7b900d2155406a865d08a52fa622f83689767128c0954b519a2245446254a478c061e9251dc539030d249e1db83908dc330548a88c2a88c7171c1fe40098012118619082e705590ff61e19090804b0454366828921564522004ccf91a3634fc69883a526e9000e0048003004a0ff4230832526de1a7c356845b0c62118c370892707f20e6c5f749279a720ea45eb46e18dc202c4395c425146d1b8622d8be088c70c9422d8d3107f22f82230c009192e1b843958d3e87fb325c691846107fa187468d44618d3e1ab431843fd9a464dbc68c83a3192e346c9b78d191a2e0ff423082e526f63412230c45b178e2ef421280b114510ff622e845b05d634141e58bf908422f721fdc66317b10c0e03e811d822604668eb809281b3117422f84cb0992310c8a88cf0804b000c0048c970d3e1174356845f0c6200946798d0119f20ea430e80d9188604741fc811919ee0b7c172830719e2122416a411d98861174356845b17de257c1e390db1956085c5a882051995046626581190c3a127c14b83f919ee0e4418383030b7612043c186df09f2054c0ab83fc81b3340467c861d0752127c14b8bff08ba116c22f915119e2132417280d907f60fe467b82a121b60e441838cab060616ec240811d0f061b7c27c815303ea)) (q (ReplayFast.packedGroup 6 0x335608983f324e211b2667c10d04ca1f1a054c0a90729332e8ec8bb881e302ec924926281cb1e3461d40e381c603c40724cc786fe4ac2661c06114ad32fe15d83e2997710ec93290cf01c91bfe35f86fe996f454486b81ca99630b6404281ca932f08744cb4c6f8d8a31ba655c033029932a62ee933908d90dce2ee8372994f1a74355863899471aec2ee862895af328c56b821915d51d6e84087c08e331c643ad9098992304546484ca3843a089c5684c9ba29242ac5fb4c918d9a48045fb4c8f8c3e40fa645cb070bba2c1263fc69d0d5618c2637c3f318d74e042364c698c0618aa633c2f3005a4caa632d13908d92b86632825f048e2b82632cad904a62bb2631cd95063e3642630c3211b35317e5818adb049a2b9262ec5e10bbe2c3262dc02d05b1316699a82ac8d17048434541d98942076262ad2bd248d314635290528fbb1aec3ee4c4d88464a42625c10f2541312608891c081e70fac07946ff84a61bfa623d2c91ff11d4e26887528e03043c38046658226199227dc42509f5311600f8ca88c7709e431d4c4389964cca620c4a71a2530fe03f920a987702fc8e94c33822247d2615c26d239d306e0899116982b10a48974c0584ea42ea5dcc4ad17712ffe130919a97fb161499e4bfb84b24ab25fcc10d23512fde366828297bf069c93c4bdb877a4b325e4c36124612f0622d90589773008c1564bad975a2ee4478824b10a92ee6126826510692eb646c891104b220ea5b7c52b02dd2d468ed818095fb41bc0594a45878a12f417782b292d7185c1f1492789a2134c35b47e989664b423f3c4b3056d1f761f8933a8f6311243d847bd8c06082a3ddc17324251ede0248045039d1ece235925f06891ec61bf87628f27059c86c4763818e105a3a9c533095e1262393c4d905b11c8601881088e3f050410a434180fa0d02388c16722411c1690381e68e03109423444c387d6130a378c6f106520c7c7dc46f19f420c8c7cd46ed83ae07fa370c07d232d1a5e2c484988ccb01ec93891608cc31b343f3465f80fa15e41a2440d80a6103418c45bb8d3a1a9434045978d9e18c22cac42122c115262bc935289f702ec26344e7821e037a263c10f01c1130e362901c88f71e8c3a290a68237046c18dc45d08b610e42128bda8237117422d8a3108422912083d061020d045e1e592d2820f0c6c15d84e5020e036408d811705fa1ac434f845f09ca16c41b441178d5a139434f8639020e11ec69384e5022d11ee272811708ba334c3118bc30796349223cc3eb155d11ce2e385f488c3058401d43b588ba117c3704375814602ca18dcc7f08be11748a88c3e860f012403742c388862fea149c48f090215ba06cc0d905250a6602481848527002460d40d981b24de464940d98006301414980d908b642e46414293823633540fb8cea81b3418414c83f9192e128c22f8293060e0bc41b4859309f60a4c1fc8c9706360c7406c8cf919e213dc1e587af05861b74994431b88b600e4551430788ba116c5dc8bc1175a0c7421b8cf917920fac2f68bc685330fe4830845d08b60a645e083071a4e0f2c683430788ba117c9a1429988ba117c17e9151052e1ab49be429387420a4a14bc29703da07dc6534297998e07c46514293873633e20edc3a1063a4c8a0d1c3cb17f1046e1de83908013010c9738009008603b4353869f08b6114422a83c30d05045e358869f08be16c41b1410785ca0b8c67c404380063012004c6a70d3e002434380090086326c63b86691925010e0048003192e041c0c5845b08be301464d8c930346127463b8c510086435464140438a560c8c83a80430f6e1dec3aa90fd061208bc1fc8c6f26be322a083c69f192e1ab422d81330c66324c64f8c730c3e2fec2108be68013000c9738c048007000c9a3800880cf0ed41c74009822e00240019367192e019c60b81071866046c614936f185e30c489381db052e30e20edc49d0c3a16f43f487bb060d046e6188021065e14ac0cb803f093a0b9c84582ad0ea61bc421d8068820f4d9c60b852b032e00fc24e8701185200841968c3105ce1182033cc97022e1274001936708b6117c1ba8107124e0c6c239806718ba036467b811b032e14ac14c87830e421d5c0db83150626002c24390df19e20b941e59099188605840a64067992e000c08b8375020e11cc18d892726ce019c0ed839d18c5076e9b381db052631aa1ffc54909e90a4e24e8021065a0b9c156874f0f524d9c30e85e30cca316a033cc97022e1274010832d00060dd4083831b05ce0ab43a687b90ea61bc43a4877b052611cc20e93670d3e1ab422d811b007e065c29581db07fe4c4c033908b25ca1544385863104e208b45b780b904b2042c2ca8597098e037c382869688e70c6c493849d26ce11d42dd847300420cb417382ad0e921dec23c85bd0b7e076c6618c6b01464cb49894479893a0084196936718c600fc0cb8461a1161974230431b924e0c6c69893670b7a076c69f4473924e1a9c0818cf70b7a16fc3c98d00863733e49b38c650526249c24e9367023614ac69881db1a7e0e943ee87490e16132c264876283b701649b4410786ea325c9b384e7020e319462e802118ce0cbc24e845d08be0b9c1d382ad0e9e1d2c3d486df03b60c1c635915f02a6076488684cb18be454461d43078cc6178a0edcc5d0042319c197849d08e6) (ReplayFast.packedGroup 6 0x137435b4b65924e14621f6d2bf16c90ace26082b287b30fb41ec539b815a09f48a780c102114e6695e801d229e00ac0e853978242074a9cac1110f994e4e129825f16ad4e4608886ea96cb2dfc1238b64a6771b0c99d43d98af21b0c276859d0f8a1f2c3c2873907b1330625b8cc10ad14e3e9c78ae304be2bda9c7c25b04d22dfa8d5d1ab01294e362448030a71700ec014802d06b939ee75c8e7b1be9462e29f831284171cfc39d87310e66462c1055389889a1a229c3c6a50d3216c299ec6c326794e1634c86a30c6148063638115214e0fcc90053838a0e13f486353818a02142c8634107820e325a80bc29d202d4d664e38a9304b229ea819c6c90d7e2e92079c41f01e531162548c449a53193469443818c1e0e02655c61704292f0e2708caa976f3ae475582e31d5929c65db938107ca2f0a111ca712066088c5c55033843e08ac5a6422384462cea72dd35919f1380672d81551c0140b681690328e4f0d3439344d18b42134273dc1571ca5379673d815b02b2379273dce4902aa39ea9afcebb1d560cb46b5501789b212626f7c19d1bdd39be36284689bab3fcc6ea8321202d379e0ac815b1bcd387e73781571c3d1cae3958be09f1b39ac7c681571c352d6e99686210c463c7a574cae926be2d6c0c78d7ca7030fc45dbcbbd07d62eda7f2c15d0e3a1cfa6e3cfe50656371a9bec4af0ad54de601592709b770c746dd537786563b5a9bacdfb1e06055c72b51838d92460c2cd536b8a5214ac7474a71954e2a141108a70a6c338746c6818f1d294d7e574819116b51f368cc87cd26652b7657389e904962b729aec5b9264149c626d814ca21b3a240c88f1289a31344257851ca0672a741f58a98a05b0fcc8864eeb9dd60e741d590329dd740fc1d2902c9dbf17449384ed3a6ba3b4c77582e11dbd3b4e17282e71da54d767738edb05c63c42745ce8b26b9412676b8ee505c63c0a745d0491d160634701535d9d0a3b3c0c88df6a6b31b249a8534d884a2f4a99fc01500e54cf667c84ed26a14cee276859ca67302ec21284e6a66b1b2c1444ccb895a332a999c6cb0b354cbe7878edb1de6076c7845181a3021662996ceb51e22187c78a51878d92461a994c115264b1b3423690ab2325425689e909522394c8e0b99282a63701640d542c3885a0b0a989c7670f312dc61238b70a4b3477422a4a0da4b209341328a0ca4b329341258b70a0a70e048294ca98d8a32a2632c6c507d6319426147bd8f7a462e07b82349fc7111c3404fe18226462a6d0c5db07e210cc92c47df9b423f843ef832f06563f8a8b2c25316a9443e8b2910ea317018421c918a99471f6c65153018246047c0d552d1804e04e290fc733243d4b362a592b8a04b09441298a209efb097c1298b5e9ef73df430e8f7e9a733dec69c9024a59314cc2b352b3843a2d02956c11508d940861b69020a543159424c52998f5619aa948c169006a0542680c6cd1a0131ae362860107d631aa93cc2c912d549c60558394962749c4233499b84322c4a4cbc99b132e269a4cdc2271335494601883dca4931afc3d95247822631ba921c01700dd48de352869d0d0548c605283c6a43b0054037520b8a1615842d951db84a22d7a8ebc25116a534f621d8d3ca3a712dc2b351d182ee015a8e7c425170d47066cc8fb706423e7a16ec4d905b946de2a58c4c96bb152c8d84a0b94162d741288a1ca353152c5c5519b84d62e9a507c24704ba097c5075143a28645de1f983eb12352d1e1138b46a28725641f48920a25f0fcc1f58b788b7717c42dd512984ba097c5264a0b84ba091c5054cef91ea097441f403180620b621ecc601057a33bc1ec512783ae494288bc439154144361f48abaa20f01440844cf7a30233da87ec4d918b534d61f88d34a1f70a8414d83c69a2303fc12246298bba1b143144c4b88763444625488588720372441c8851106126286dc2bd21b611b2871c4d10a39436e92f91d0850b043412e8284a19f19fc2b750bba426114266ec22719b942c61c48bc0a15b097412389dea12b03340c2508b8172094406f4bfb8242049410b46298c5211a239bcbfb04b202e439b46978b1a1a5a630cfbb18c23e9283ac01700e5416613589e099e30864678487985420a74449930d10f1414e24c901d85420a741ee4ff9824a0a842e8849898d308846344b0987e60fa45844fb985e20f8a1c0c38107c13e8608a86cd086e42b47cdc225258536b635f8dac9ecf043c4b94d358d8a177c2188d349a03045412e8d009ecb17841d84dad886e11926cdc43108662c0a314c79b0f321f543d586290d22443a263c4c708cd36461978da69b0f01340c24d479796177c5df4d458bbe2f9a6a1cc3b243a30fa3b7c07f016a1dba69fc641017619b48db80de9a7b48dc95c476f857a18143b74d3b8e62082a69cc61f204134d699c84649a6710f4698c2a5066d34a622591a49a4749c42354d1d8d8a11b268dc06113c5346621a84668ce348dc33843d7816a0f5a68ac43b24ca09ac94c4d13a28611aa688d0cf08d134363628ac2898f433c2634d098d7e10cc234476f8ede0d12682c25b1921340621c917699f71b348bb4cf98d9211b267bc6c908c933c612e8c9099df03ec1a24b07960e10dc57d4cdf9ece36346c2831f1b0d337612e8c9a99ab1b1466a4cd98d3a0a3266bc6a50d3a1a1a665c0231995)))) (q (q (q (ReplayFast.packedGroup 6 0x1b442b5420b890612540e485f90d12006c0f380ef25ce36720e4d255129a125400d81c91196079493b88e70c8e075c150828f27b623f44a58219048e18141058bf683931b3c24a801b0c1a0a3c47e914b03ce193c94186872226069c5ef888f04b6507c63b81c8a8af11f424484fd283951562a591829f8329541138a609eff09346d04e479efe391c0fb8fc0a8a70fcc1f78b96a8a346849299342a89f4f6c850914aa89b19f433b86b6a4b3496422c544b896e4762a24c4dd0c2e4bc28e8c0cd23a1511e4e486ff14f9511608784251a25510e12692b8a8830f849784a3d884210e42188a3ca7c3137430592f0a66332341738c78956b10dc2188ab4a63f161487e52f78a6614d435b4c2388fa308a62bc4ad18ad4ba6130897ca4bf1a6c14651d9a212126429c81ce937326e41f889b68ba71a642e951898c1a4aba8b1c6cf0c7144660559078a07700e45e14f718c721b3c2fd4d1d810634727b5c5e50bd6126262bc0231ed511c6387847118ad3dae8ec82ae991f323c81d4f5187e20f9455d4f4f9ed60e7c7b84f4d830a06042a082409e9700e48af4f49824600b414e93e09e8f00e45334f458daa504a7a1c01301153ce629c8f389e830fac5c247b78f6e01ca79fc1b5009206b279ec69b0d5616da79dc56303593ce651d8183009a074268ec3110e350b762c282dc9a3701f41f4918924be33f23e9c1131a391f3e36891588f071f4c70181991af91de630b82168eb30bdc01d475789964cc204fc32d013e3a72384cd1b1319102e29f840b0631127628393b089371224240851887ff102c8c542c7829e446401781ce813f0cbc04f82c7056a0adc1e084b31e9d0b1e04f87cf065e0ad416383c105ca3d32163c49d20c20ad41e083bb1ea23d340028f4a813f1f3c193832f05be0bdc7a28f3d22c60f0483092f7093612047a48f4725d23d040028f42800f027c38440058796132414a861d073e16f43bc8007000a0b1c3ac86dd0eae1ea43d7878307fe178a3e7c327065e3ce417b832f064e1f3c79ccf3f1e763ce49828f449e774c1479d4f3f9e7e4c161e082b49e734c1415b47cf85de3ce23bcc5bd099212941e5861d06f61de43bb86df0f9e4c7a9b8c47f26e104ee09d81d0a3570444130805f2355487e22191b9287e151c37e921f035950fe05c825901c103c621780f0a81b11fca06543d941e4094500522b88122f6a906c1d71e451e4622e920c8ee312042b340f5896e15aa05fc3010c8e02fc61d922b0f2203d43b88342812b032c1c38414811f023c07a809488d311a41d9877d8efa1e62a1dc6c1017610bc914543988420c04915c46b2456101a966c6bd259950de23e84890bf546068c091608ddb094c37640a981124f0c05451078302013488353bd8456429a9a8c6c926a233f2902c6c9240a33f26a2d3bd0bc23512a1ac8f911ee0072a19c537063150c6282850f093150be24984850add50b6a168b03049a2b6aa16c26304922daaa15c0a507c150a61ce83ab1ba5146e24684850a35509e24984850acd509624884830acd4e5e0919396a84725ac5e18caaa843144c99b541f8c1a0852a0ed13b0b6130f62548c3d18892b5656a8ae504422c02a0dc4cb09ed38b67168afc8edf15fc3b747bda5421a0a2aac52b0aa91cbe517843b17b11ca617d83648ce31afc33846ed843a075c32185dd0e5e1ca4376472f8e5e1ccc3de541999fa42ac99a54178bde179c24c541584fa163c35b5413a27616daa08c4d505a94ff606793fca81f182c36b8638a81b123c2fd4317809e0c5a9fcc35727f21c6aa05d3f309320c3420c540988b24ac2a03c0d10cb20902a02c60b21cd1f6e3ed8626a80717141f053eb853e12dc9f5540185922ff29ffc5110b6d4ff6065801ca7f7135497853f981fe0d4c20d53f781fe106a9fac64d0835472e06891caa7e7194432a8498a7e3161438d53ef80a60c62307c4d30c1e12629f6c5350a6e104a9f5c53709314fa6243856aa7cf03b497153e5876e4ba29f1c04b00394f86024801c8f131ddc3c444c189820ada9efc04500961c6a9eec0a500394f6e30583e0a7b314a41844c1b8876099460d53d7a0d611f48da4cfb822a33ea230c02b08c14f562f285eb0d2d4f4e13d860d0d6d47262ad91c8a7a314e42b7531d80aa4c729e5c03327954f3e28384fd09314f3600a80709a37018c68d53cb89c20b629e4c61307c54eee2c39073277607326a3c48708fe147a5decd470bc217745de53c7a78e254c2ef896ca78f17842ee895085872c0416189f0a78b3c6477a83271af14f0e2e685c90d6d4f0630786b7277f17341ee53bd97b217745eb53bb8102061a018d32b09aa00c401990728b83170c2e086b6a7730b9c78a53b7821609b402f80e0a76b12fc2fd53b38222024a8bac11104921baa03fc07f22e94ec6304860709314ebe36587470df242f2950c55d25414eb636a91530c0e1794319459b8af2166a8cac11123294eae2889336a32b465404953a98c1a478a9d0c50327414e9e35185970bd60f8c16790c6a74b17b42cb4cfd8d924a8a261c6c5044e33f426153a3861e0d7a9d0c50d218d301636786808e4b13bc361807b217a1c94602539f85e245ca312c6c325461e6c3ce87d50f5a189434a859c9e3717942cb4e7b8c160f8a1c6c38d0835380678a8f1b074e3b8a6efce7b1c02056c0ac8ddea73b) (ReplayFast.packedGroup 6 0x23f41e385ed121d023600d8011002e50d41a0891300b6228c402807b084e107408981bf11f640e4372836101fe23d4a3384670f3a15c41d7833311fa113441e806101190ebe14f82a127e90ccea33841d0226119c3cd877f054a0ccc3cc8767053a0a8448187650d460ebc1ee837112011d961a089130da21a0c89a85471102018c6984333883a17541d941bf900a044c213841d06660d0448986d100b6228c24a801b037e158c3b28903187e0c046a1876d0ed6236c3c787970c9e11ac23386830d1a1b14860890f107a17b493b88fd03ca183446047658682244c2b1805b002e124414f82a1239606240d841bf900a044c02d88a3053e0a84440806323ea06fc379816d0ed6236c61f91c4884f51b4199c805002e01bc19980b111f90cce14f8341122634a4481805900b6228c03d8113066623ec21386e506c223d2213c05b114601ec14f8341122634a44818113084e519c5894333884e30fc180876d0ed61d943c78797066611ac233839d0d1a10021a0c3410d7e2014089846b0f3a15c402d905711450d061a0883d083a108ca35491d8226348a460c3e511811b9614e829f25cd13ee02d88a30af61b9440243418682151c47c8443053e0a8435f810f100a01848dc846b11b61e648e590cd09f50d0608786bf11f2110c06a865d002e0a6c14f82a1100a01bc3ef846b08aa1e648e590cd0682236a46ec83710ae1bb441948c1a03a24023f7c29b053e1f7c47c47698226455a394c2fb06d51bee36186fa8e1715c43ce846a8df701f42bc84ef22dd1b9608991828dc7497c109457d8d320a322a6d42512b513d614f82a111ba472c48e44cd8a9a4ae2263c28f1035016e145805a86771b143648964857f108c49742a79c9a38440f78e1a81cb0a7c1509326817b0184085829b053a0a7c15084391fc237046e78da91b6a131c36286bf06020f2c1ce896d12c2256c4a9860b2515016e02d85871fd1016e402945d11f623e424a848305360a7414f82a102263bd420e805b1206472c46d80bd01ca244c35f864308d61e6486687ab054e0cec15f890f068220f422488fd0be6176c335831f1fb10d06030943e857f3fa400882bf0a22144c01d42bf9fd23bd420e88050226039448986bf08d61e643d582a1053e016c48191cb0682236a153cef5083a2014a2e88fb0226039448986bf08d61e643d5879705420a7c02d89032396236c7f4807d24924b04153890f057e240415e88f50a220d0636a83410a8e45621a0c64304a619ba15fc5ff20390a9e14e945e81cb0a8414f805b1206472c46d827108b63bd420e88050226517447d88f91fd201f413e86d117821934223883d0d6e23f403080b901ca243c3628d2281cb4f4c30588c112020f9405a86e508cd02f602d89031dea1074402811328ba23ec47c807d002e0a7c1508765017a0ccc072868f0d7e0d0c489876b1782111c3cb806f11fa119c1ce8dbc81cb2014a2e88fb1dea107403e81131a4602f6a2e88fb100a01f447c81131dea10743b2805b12063fa43f7829b053e0a8402c8061107a34a42249315122623f431e86990d7e11ac3cb87990ed61eac1a08343099a15f405e85470e52373205ec59305220a7c15083310cd60a9415383a50bb61764385901320121ebc2d484f52021016e77a841d100a044ca2e88fb11f23fa403e87ef05220fdc18080e50a8e1d9419a833100c6016c02e88810ac6244c22786bf255619041cc87970f3250e43b5878d0f5602f41a08343080219ac266857d0b7a12ac37d87510dc60afc15747658eca1da43b5879d26c60d0a072d45d11f623e41808ef5083a20140898fe905360a7c0728dcd06ca51c423587970f3a425c2b8888100c6370ca348d94a8e31ae436291590a22243a84bd45d11f61e3461d88db02e606c2072c8050226517447c8fe9002e01c403780e5212e1ca639491589deb517447d88f9002e0a7ca36806f2552240c21083011de951be1f5942512010396210945d11f61ae434c846b26461e5c07288daa8db0a6c14f91fca8d74aa44815469833e4a92a33c2a107e60fa448793db120113ee481826b09f5519602c8d22817f108405f517f80c2348a7f4c8f9100a517447d890705360a7c1b486c922fe151c7f4533d87e64cf2a31c5ed21f5518603087a6a8bf17fc30083e3120151762c8945ca38b472c4814781857a47141f48780a8bb0a7414f808906bd516e14d82a120555166305901ca0730a7414f858506bd40ae8158ff3074a40e2a12c29d05420f7a855c6cd254e42ac8ba52e78b0a0d5a954c0c724a9475621e842712c141b60e4884884170a6c14f87df125507260e480c7129a031447380ff016e082c47e880f0d9a0454323906d127650e4495506d853a0a7c1af85910b0a22b44a786e91255082e8e6820a837f4a948ea81be8417072407f80c7129a0a7414f820b06b224ec954892a8417253c0e480ff101e031447380c7129a0a7414f892b06d21ba41055043884224aa63bc08920d91f96465930d1295082e83688ac839303bc24a8483039217ec4a99255129a082c12f88fd125647342159425129e0a3c2a593c72085082e24a8483039217ec4a99255129a0a6c14f84231fa24f1c1058fcf0de224aa105c6bf084619042a392e70cde389c3f281fb0e8a2fdc14788fc839312542418491039217e4344820b0c9e4a0c8898685034e)) (q (ReplayFast.packedGroup 6 0x233414f82a108ea472c0eb88e888eb11d422743d184322332182c3d112b211dc4ad86c5060911de1e880b11096001c0ea892d0cba256424a848305360a7c2fa826b0bba360c7d383211f790c16058884b060a24b21e8c0b110961074147808d013f09748ef4007a84a001c1e8884b016211d404f82ab0612256a155c94b07e2256204fc94b08ea256c24a848305360a8404f89590be6176c7e2839d1f4d027e147808d125a252c23a895b083a125400d8483053e0a84227811523964c5431e91b10bf6079c04f82aa88eb1074226894b07e22564147808d23be12541f88959051e0234367801b04b6091c44988e924de49dc0f2860d283e236c31c43d1800e0f4423a80b1108511d61f2892a88df0f944a943d187ca0f4419e83eb08de254c184895088df001c19e80b101ad100e126808c87a30fac14f8007067a035c694844d083a0f9419fc29b053a25444a683e912320a3c04681150d9a0cfc28882fd06c211ac407893b079b1e7403e86f4867f02343668115129e43943cb879d0ed61e342b887ad079a0f4449d91a3067d0f460468115129e43943ce857128ba22b482b880e879b0c0449d945d115a203c96283271865035e20e83e507d62124429828f0612023442b81150d9e111c2f6884d04b6091c06b882b106e0c0432788470d0644d4a2e854710a234c4417437d853a0a7c150901307963ff2184c28f04be0232003c00707d60c2219ec40317720c846a14309800e50941f886c5129624b408780d5083a0a7c150830512b611548e5873711d10c16408844712aa02ec20e806101b90b0612e88f885570a6c15094291b4a0e7c6d7400781aa006c00380b2813702eca224007a84a107414f82a10cca001c4aa810f2396111c474873712b5001e332829d0542001c5dc809b0796354c0fe83c31b71026e6aa81fd0786374a003c09b000e035a148cfdd07963f5206bc29f0542035c1e58e4303fa0f0c80a40d7853a0a7c71c81fd07863ffa003c3e9000e0f0c1e5839905360a7406b8e2f03fa3f6206bc041053a008419082ab0e921d3c3aa87a9061211bc23a80d71c8207dc7ba40d784d6178a003c399053a0a841e18007200207f471d400781ae0fa408783d104d60a6c15080071c6207f47f8400780820a44150802106420aac3a4874f0eaa1ea4184830508de11d423b82c1067a178c36d8d37000d026e1f4810f0732107414e82a1080601046a1802106420aac3a4874f0eaa1ddc3d4830927b211bc23a852d0a5e026c8d885e31f8a24d42f689388137043c1cc841d07960f341be8ce30136037c37e83c30f4a3ecc35f85e29a870a6c14e82a11f3a0f2c7cc4d318af6460a332c3f70cca0974366810f017610746894bb9853a0a846c983cb1b2d199606a808d21d21152203c0610cc9100e14e829f05423ea41e58fb4867f101c201869307960cfa256c30121b90ac61f4891882e30104190801f095a063c29882b102e21d22589c05f245124964928dfc92cb44346fe49259d12063c6bb492182061ada489c023095a0c749798098921f183410b48f5857e062c241905e900b031411e42bf857e120c83588f500720afc0b0828b011a201475a48f5857e059c460c29b053a3b4a267cfab05c63f2215fceb5057e0a6c14e8ed3057e230424a801b053a37f477384ad004623d40a98165025639643868027099e1c5c09c8203040a079475048f585be004401d48c185363b6a1fec4ad26b50afe6fe82bf11820ff448788f51f8d243e9548421086202c44a648fd82262c4a1fec3fd01da23021fec2bf07fa23f2483c41d22610ff614d829f057e22a44518dfd092a07f41fe878f85360a7c3c78ff691830afc46092431c0a23f2460c2bf092a0a6c14f88c1248622a484888a29183230415f48fd85360a7c8e048a3a51e228c7ef83271b4d23e6147808c9183005c14d829f078601bc454cdd511823f7c1928da6857f37f4454829b1f3e2ee43a687b9120e0afc47c8fcc857f125424188fd127217ec1e192a9057e3f1a483c495090623e47e688fd0bf624e41e1884308763f1a47ec2a11f860a7c7db829b1f3e19746208fcb0cfe3f1c072904a91f307ec7ae48a99bfa23e447e88a892070974480d0e9011923f60fe81f711f60f0c7c548fb803602ca454c8f91112210c135825104ba24e4470805b011a193c07288a921e624bc405856312661b24878870091f337f447c82a103ee3e0247ccdfd03ee07f424a8483053e02c4a12892b1f1624b42fd83711a5224ba47ac1f71f11236e0b2914c91470c7c45148c1863a0cac6df48a3865a36fa440c529063e154241ec60d2841201610c82271186507c49047ef895a04aa3c7cdd90642406a3b6c57b0af21d96454945d12491ba676d831f1de51b9635186990c6913ee1fc92ee884f133c96843418d461a0a199c4e50b6106fe46b930d12b502361a089130666039448181bf00b2016c04689071146201400d8011002e19942109434866706fc02c808d120e201402d88a3083a19920dfc08d120e201402d88a3037e107433288050682244c150842712062f041994427900a109c1fb805b114602344838805083a45843cb90d121d605ac1a0891311f21144374921b11b5109e1a08913089a0cce47c8061107906fe402811300b6228c04689070af60d04489829b054203943f789030a8e13ec8c3841f28de) (ReplayFast.packedGroup 6 0x1e5c52388c483ff206c0ff893503aa254421880070226119c3ce857100c647d445b945d254a2512332c29f0542106c98c84128bc7018c47e41d583aa240400382bf000e1b3495687a30e8a045412d86ea8b7f089c900452f82260f343e944f588f64ab2273c0070906005c248829b053e0afc0c5856b00e2228a263c5850b61130e87687d288ef1b1495687a30e8a0454113828888eb045426144038d8a1c020dfc29d054218040df43099d0637d40c88eba83ab0c244b681d5080511be089920483ab09fc00382bf03160752201c007011a089c68282be8613001c148830887a3097c1138bf68613001c1848269057d0cfe92f8214867b044c87643098612075604680170922016c0c2848303aa47342b44309892a120c2fa8007120e43ea160c57f21b50ac62a782be80e70a4403942ab800e0a460c582be846b0a7415088c9261a24f20ffc007057d06fe30181be83ab001c15f88f512c907268e6840281cb255498688d0817b4a643cc4007a84a0cf40e48007092a120c14d82a107ca0fac05e89512286214c1e385f501ca257c4819339219a1cf44808bf7044a00e443740bd867a0fa41f281c9000e125400d848305360a7c15080bd107e212401c83c7052241ac41185d510ae0c240ea805b105e4534a0f883303ca086c09b8e6b1cbe399c7348e65122637820eac29f054204547cd82250e7e4d3c396884d03fe472c0ea88372296075c41940bd85820cf41f4800705360a8411a82ab05620f1c2ea833f124608d400382a105360ac41e385d5067e109405d84e7219a1e6415581c9002e0a741e889690a220bf440f836100de24e405e894887a3458440f433f884a043c35f8d3e856308d4155810f067a0fa41f2891908de0ac44a791b712550aae1558291800e518a11ac291046a1b3447c4291867a0f94003829b053e0a841e3894d0dca104a11ac33d07ca001c11a80e50bda253211ac5d5067a0fa4003829f05420a448e5925508260cfc22280b70c7a10ec8a5892311e6235c01c81d7016a18144398235043634ec39a4291821e0cf44b08cbb1a2a01642a38291125d0cfe2ea829f0542472c92a8413088a02dc31e914b09ce1bf438187330fc619b4479925d11ad0cf60e4800705360a7c150884b067a252c1e385d5021e0cfc2f6895b08761afc1358d3f12aa472c47484450e6e452c0eb88cc867f0724425833d1296043c150800705360f1c24a848312b217d436280e512aa02ec21289031a250cf61cc82ab91f6072615580b1000e07242638039255225544a5841f067a2334433821b000e0a6c1508f83073a3db219ec03910ce507c8a6805b060b089433041c987ca001c05881c885631afc211800705360a7428882fd101e0d840898c4d1276151c03e946504150aae05884770555001e1589243000d0ac6076800681af3d3c1d5839d1f0d001e003942501ae11d48bb40d781ae0c14003848320d65094158828f0072023419e80b110950cf615883e9107e113448a892304be0cf2182c0d70bc60ac206bc007090641aca1280d7060a125400d81e5000e120c835860d26fd035e003848320d6509406b833f051e452c046803909ea0fa41e844f58432230a06bc007090641aca12830509ea120c003905f20d65094158852f01ae256c1f480391245035e00382b1073209ac06b452f8d9e17b489e864f034a1a0a27ac2b10732001c27a828f011a097406bc29b053a0a847a98f231eaa3d6c06b809da20a0f2c04e85bf0f120dea27ad42512b223bc128833d12690ac61588477284a0aaa23bc3e507d62542158d45908ee131c1f282b0898f252c1f7891a88ef001c23ac483007241aa19fc007090641aca1283058072450a06bc2e705c21c447d74007860a11dc14883c9000e0f941f480d722862464058833f0cfa0cf41468cee867f07548a588c308aa0fdc0eb84f481af0c141f583e508ee0a4420e848309220a8423a8567067a131c19f80d6898f11dc18282910906124423a8567067a19fc1f58007098e01840f881f31ab5131e263825d011911d618283eb07ca11dc00381d5083a0a6c14e852f05fa0d84332810f0db625444a2881b00fa018469184750d7e0c044b6844712bd1b6e36d88f900c2043c3668d2301f209747f046dba29600e414787fd0fea023410f8d008ccb0c1423b83eb07ca199436d880f0fe6113401c828f103e1fd47d0808c8db70c141f283eb0cca001c0ea841d0db6452c01c828f1066208c046821f0cc10cfe2268bc1067d1b6e089830508ee0a4414d829d0a5e0bf42d583e5000e075420e828d011a1b3423587a30e8a452c01c80b111961e5443146658bc62542297c30507d60f9423b82910a2216a44a8881b0a5e01842f1c0b110a514be14e82a11b8a0f2c6d9452d8d96167223bc305000e10741f283eb07d224ac49a891508ee17b431b84e50a2224cc3b69353101511de0ea914b118a11dc058845488ef0a7c15091cb03ae23821bec07d00f61d92148c29b053a0a841be852d05220c9c2978da486fb0a74150847706fa0c846e883cb1b6d14be1e58d9e85230a6c14e829f05420a42296c32d063e11d223bc29b053a0a847f783cb1fad11d614e829f054236c41e58dbc860b5094182894b000e075420e83f107de256448d914b119a11d442582c111f200e4433821f19f511d6182894b07e2256400381d52296))) (q (q (ReplayFast.packedGroup 6 0x47da008c6cd09e9001e00880071d69005e30283d68023001c1488011002e039440c801b0a26230402d4017800e005c15f807101ba018c6bb40dd81ba0444003837d21da4a9a072c0e5000e037402d92a70f3a15c408893250b260b7c241801709220a6c14f836d00e215ac6e688890eda0df48c3819f012103962c984e71015038621a908a80b7004401c805b01bb23e400d405b900e044400386cd08da016c3ce89170ae251743a388a48023004401d80dd0036144400380110906005c248829b09160a7c15f88f5275618dc0c5860d029e01c46f2885f1146433c45440dd800e0afc06e87f510da044c364846f00b6216ca2e886081bb001c47a8dfd02b63c4417d8efe816f1b54289863280b701f408c4025a0b61d1a00dc02503fe0754495801b0cfa509402d880b02261fac3cd802503fe075400d867d1256001c3bf85df076102361138d0480b700940ea805b1255006e012801b053e0a8447091cb125d016e827802500360a7c15091cb11c1009602d80b7004a016c241849503aa17e404640b785360a7c76a408d853e0a84778829f074a3bea039c6c508c9016e0128431003607fc14f82a100b6472c362808d17820ebc41b80b700e60c8406e407385420a7c8e5801b178220dc08783af016e19340ff86c5000e11943cc8767219a0384241849503aa01cc27340e185420a7c8e5883700220a6c43e929320ea01946b48337032a0382046c1ff00360a8414f805b239600940ea8495090617cc47985db01e501ce2fc913480b7016c01281d5000e125424180730be6113ca2d4073800e139ca2e81d5002e124414d829f011a01cc072818500e2486c22888a881cb193c89a407389ce40e403b801b00e50236241849503aa17e2039c0731001016e2738025003607fc0ea8007092a120c36284650f361dfc02d88e51282023422785f90c9e44d42ef80070766005c1508321284a24f41b880711ba502360ff86c5004a0754003849509060a6c04685f31292176c32082711ff5023600d88e509ce075424a84830c9e1b442fc868480b70c040ff84e7004a03948e6805b011906fe03192a480e7001c2f182be80b7089c69a4025800e0a440ff805b0d8e0754150829f0036239c8e5894d111e009442480bb085a0984589880e804b0754447805b004a254c150829f0036239c8e5894d002e124490d818528ba24ec180829f04b63b0a02dc1d503fe001c02d88ad101e0aac11a888e804b075400d88e703fe1aec32e802505420a7c8e5894d085619041998007089e01cc20187970f321e343d584ad24c624ec132945d011a22b413a87a50af647344a7407383aa41b2012c0070561006e10581d500e6006c0ff81bf0d76125424180250be64f1c21b8643000e41b422786650d3210fc14e829b0a96253c0e48fa6887f10dc3218007053e09c421f854b129e07247de443f800e0a7633587e3051a1e7c8a4808c84e310dc18f80bd1b5903ce00380f328b5082e00d81bf087a125424181d5004a17cc003945b003606fc0ff85db092a120c0ea80250be603ce22c800701da1e3a00dc1bf00e6009411681ff03aa125400d80f31092082c04681e70dc62372079c43f255206fc0ea81ff053a0a84495892f01e624b49868270887f0a7c15081d5004a113c98a801b20f607fc0df82718dda2312105c643022a3dfa0dfc0251272009414e82a1087e4c344ad81ff03aa254c0df80f312c106fe01281d512a601cc42b8443054210fc10581ff037e09c4003829f262a153435189490d8a11943cb87a30f4a1d142bf88bb00b6478c9de88728887107495491d4887f00940ff81d512a610fc2218960887f07fc362843f004a01cc42b820b037e09c400392a90a9a10744a484650f2e1e942bf88bb00b6092415f443f804a235c0398857041607fc0df8271000e119c954841d0d8a15344a484650f2e1e8c3d287450afe10fc45d454d804a24e40ff800728ba22ec40f8235057d119e012896103fe07544a9844381e6153221fc05b04422fda105c29f054218f4323931512c101ce039825903fe1aec32180b9000e043c69e8c4b0a8e01641054073804a03540ea807308ae10fc24a848303aa17cc003945b12a510fe2338443087e254a233c939088224aa039c0d5004a0754003801705360a7c22c86650c7a1a6437584670db601cc3ef46f18de23eec7d2831d1f9d1b6e003848309221b6a375c24b051a023236dc2910add119e0ff81d5127224ac0878da08417075401280d508b207fc14d829f04161f7c087893904b23682012c02505422f040ea88fa867709447f0433383fe075414e82a108cd00960ff8007004a0afc49786c5000e2054089823508da22c43d1805b0e8a45d2012c33b004a240211ac1130fa6018c916402583aa19f400391490f2e1e743c68571066630ec11a945d004a22b43a3880e804b001c0ff80f30522001c01291310442092443c433383aa19f432386d104e207fc003829d054224ac079892d261a231430182210666326c2b18249111119f620f9042846b191c368827103fe0754003893b01e608d430183330442158c64d824911150cce36291490f361e5c3ea87a518d215cc19943d786e20f5a233c6010c061f9219dc33b04e207fc0ea829d0542139c49589330eda24bc40580f3083e191c8b084671259039614e82a10c02180c0724467a61a) (ReplayFast.packedGroup 6 0x9c421b824711e109c649b824d11bd08de10b811f024606ac3668115016a016411b824d245e1ffa11bc0b5245e207210bc28b042d0436145810d042f244410b843711ed085e14589110d7e047c09181ab016a0164401807b12390436086930100b21b3405a8c491039043608691df042e10dc21980b11251085e21b8840821b043414580f101aa2eb410b887f10f61b045fc86430e761ccc11b8859016a09d4092812104e222642218137037621dc3bc88910c021e92138c8590242395405a8121026e507c43b421781aa082a086c28b01e203545d6889b11e2043405c828b1222047c09186cd263648a2086c439126d03c60788871042e23540928123047a031442a80b5026e0a2c488812104ba3952078c125024608f4062828b01e2043412f883a84df0084972410d85160494091823d018a03c408f826508ca21fa078c28b016a0434137813701e22162086c125024608f4062823f0c7a085c138811f117e21dc4678831021a10bc158426f8242047c6f181251cc2048c11e80c5047e18f4138828b04de03c410d8e6281e30494091823d018a09c442e886910421b0408680f0856350ec10491ea84df21fc42c8895104e087c21781f50561085e0928121024608fc35182168413151c02c81b2840f121424b85f5024a047c6ce4195906a017c3ff40db81b621ec133883481b7093c1288826817f1b242bc916d254902d605a80db085615341b440b581b602d421581250242048c95e90a903961aac2b9869d0d4a205c03b80ff17f6091414687ff0d92047c0918803022a02fc3fb82491d0e37ec0c887cc817f200c08a87ff0ff602fc13981250242048c7998e97040e39ca05fc8030ffe203408f812309ce093498081ad103a2cdc4048d29017e204a05ac0db016a4af43558bfb0d3a065414688be832b036c95e8121024602d40ca81250d4a072c07f824511b2075c74f419599b24af205ac113075e036c21581210246065405a826f23261b8495e81cb0d5615cc03b8bfb0412231a137c195024a048c0cdce9f045e3a1a05ac22d0d9a09fc215811f0246066c2a6886b016a0934125849512ce213c98081ad257a2cdc49885731a5202fc4ae40b580fa044c215812102464af40e586ab0ae61a9407f8bfb11a602d4110934112c600e46338e7b123e1e044ab40b58d9a09bc5fb8cfb0e86107439c834506860aec17f83e30832255c4ae8605016a0f3a0cac0db032a04940908123257a42a40e586a51a2223aa0cdc42b0242048c8548942832b044c2158125032a477c8c986e111c609c449f84250846211493b8946832b10ac08f812308f2238c0ca887b260206b402c854721e9065608f81230afa43d40ca819b1be515f608f8123032606646f9420984e6049409081230d96044474f8e871cae081e11880fd8466081c10480fc8a9b048409190a8875f036c090812321520eba28dc5ff042d0ebe0908153023e4dd428d828f01b64af43558bfb024604840e58077075e205c48288d30d9a087c8ca43af8d92047c090937509ca049406d92bd0d4a048c0e580ff048a1aac5fd80770ae610ac6fd8e570b3a319c0aa87c507c60ebc8ca873111fe236489388be89f302e47f044f580fa46521d7c0db085620341d7880289cf200c3ff824b0fe1133621d91de895b39b47c981571c39039608880e4895712ac413824b10f512ae12482611069125644b8905049223aa248c22b09de03ca23cc125024608f411f80ff0d4a4e5a215c0890b224e5a06dc8a701b610ac45091df087210c441680b11155119e08a87cc81bf047c091927c81b7036c43a842b04b6228206dc42b1142047c09180df105a043406d88b90d8209940d580f100b222bc4538271243e227a06dc46f01b503c608f8123035a06ac2a3805901e1037e06f841d01b6229c21b8421117222bc36885630c9a1a1a21fc5110b5d037e245889f01b610ac450811f02461fe408886cd08d61e643d581ad0a8e158ca2188b881b711e421588a11172119c416810d087e1d0c38180df115e09c406d889e81bf10ac450810d087e1d0c3818265017610bc06f40db88562284132810d0172036c02c930088cf119c21588a10242089c10c88b5283e2272233c8b9116610ac4508467092a4b0a233c4670916227c321842b11420934365873d0f561244337449582221fe2248c437114d10fe21588a104be049409087c7043210fa245c12502462012241c43923bd11e645984790856228436587f927221d0c37b811f024606ac02c808e88f310ac4508125024644f4123889e88df047c0918f3a88cf152c4534465a43a06aa221c1211ca910ae0928121085610fe108889c88570a3c21f842b113e049445a81d7043a3c8a21fc42b113e094c87488b8885b1af4266442b824a048c2be823e84e3034413844038d8e4652012c025254d0f5e26b816522490ece2a08298875f04542bc80f2874b168c2d585c086fb0fc423c4337a3420ccea248214857f132c251815709f10ac636091e905050aae7778f01063a3b5a150c6cd23290a7e12f8a38853b001c3298657279d0a6e1d5839f1fd90a461d483a707363fc2138c125024619641224235821e10e48bf420ba43a4c020ffc41b082a193422c41d5800e020c04393dc839335cc76a832d1df103ce365918c81cb1b8499a40dd89560aba02dcdfd1e26066c764401b8226)) (q (ReplayFast.packedGroup 6 0x20d467a40058d621a7c0028315106e0c7467a883526ad20de0028537062a345a41ac2f90b6d0c56002853719064dc418a4493886e2c9a18ac31d18f5001634f800305ea001418a8d21063a33fa18ac329064633ca17acd2d0646345a002c47f0926123c8318702800711fc243845b08be4db486a8315106a002c15b936521be0b7c41b8003065e30246098c0b181a129417a8c97000a303a001c835182234b417a8002906f0f1441ac83519fe0cbc603483586520cac60848338c12181c355866d257520c6306941f0c72135c8da482f886e1982054c59108be09f405447a9a416146c37e85b50a0219b23a5c083010e178a154c61d05ce0aa43a7874b0f521b7c833482d80be47ca415c36127fd208e1978ee0903f10dc8ef481d9a9e363c0fa8d8090371af42a592c49033182c31a48179d3e3c1c0fa8dfa8123044c04848158d921672409c11300f645f2203c439080d20461bf83de901f01ec3b4480d822601ec8cb480ba19a4eda404d3910e861bdc3a34807896217ea402c50d0a0611e2401c6c92339200603090c48fff17a41c283c68ffb10dc87240f3844e044407947fb88b62adc05d86cd28891fe602f91be8fef01542a181848fe7079c6ce447b88f61b3c8748a8b10ca1fcc10c8a7504f6507c8a584450c9e486c3fa878f02fe46d23fac1352246135c08347f398a62f0455b847b0bda2abc20f90e90cc22a2a23dd0e9151604546298bc1156e2aec0588aaf06fa107c113847b1cdd1fc6043801c8fdf09848ef47ed822636823f2c3bd25bd0b1661a82c481a7141c14e873301a51f8e63f85b08f9b0edc88f47c988f21f5c28c4719886e5152213c719084d0ee62e283b92235136626c939c8f8f089c65192c2800f001c7a247c5800e47623dec00728951e3e0038f6a8f13001c9504781800e515a3bcc00724ad1276003849c8edf001c9ee476d800e50c23b2c007282d1d4e00393e28e6f001c3de4735800e502a399c00727e5183e003860e8e07001ca0e4701800e4ff237ec00728251bd600393988183001c06046ed800e4e02375c00727411b8e00393a68dc3001c9c146db800e4eb234bc00727611a2e003939a8cfb001c9ea466f800e4f3a336c007239119ae00386968ccb001c3a94647800e315231ec00723c9178e00391e08bb7001c88445af800e31422bfc007247115f6003924e8a9b001c3f6452d800e454a28dc0072275139e00390688957001c3454499800e1f2224bc00721c11256003908e8917001c84d4485800e431a00ec007003911e60038498887f1b5421f446f8bc210cc33644678042355a232c5110887182c99b442d8d4a16da215cd5f02ae362a1e7c1011241038608780e0875f095c216429b87520a6a1c6c57b0a590d16132943a858319347f14275822a5062138c07d276508ce1f4876e8463008c3f742178d9a4ab209dc5870275082e0889334841305849eb40cb81960e32103c6071e3506ee36690328373162468e40fd800e06dc05a914e81e30fa416040df848e409206dd179196d005605a812301b6037c90880fd01b600540788887239a21fc8ef843101622232078c0f108de03f607890e9023e048c10381ad0a8e06ac06d80b502423a1472a81bb01fa205c233880281fb044c09080db1caa048c742827100b203f436486cd120903f605a81b901be08cc0dd823101b609d407e8209120a085c4694209a3ee02d2103c0db04e2081c06f80b504ea049409081230fee225c43f807b0af6044436591991d0a395439d8231046603f43d2851b10ed081e06f80db016a048c90840df824a048c078913d040e21ec06d93cd01bd081e08f8123035a049409180f1227a1ffc06d80b50a8e158c47590e90af64e5446c40db8416091c104820b040e036c127887e85630444379857121a21d043e8868f0511082e1058125024603c489e820711b2036c12d887a846f358c0c68d4a84174734103c0f121d2081a104d0e901e1081e10582470416049409180f1227a02d43ff88eb022215ec12d887b040e4cd411382190411082e092812301e244f405a811f11b2200c482824f10fe4c040d680590a8e006e364801a832b464c86981c0802b082c00a40db88de03c200ac015024a048c078913d016a04840ca887b01b609c472a82330376075c43b821721d221fa06dc125024603c489e80da842f02d413a812502421b348c9873b0a361e920cac125024603c489e80db267e037a00ac0f121d20054092812301e244f4105887f09563a1200ac2170316049409180f1227a005403681951ac5085e0c58125024603c489e801500da085c3f880db0246359c0318840842f095406f40f181e2062c08f8123285e3a2a104c8bd068a23b2103c7410f5a1d0c37b80b5023e048c9998209186504361238219241903c6078934109ca0484103810d016a125c092848509261234108803910ee1fdc44193af112e144c44c82210c06491a103c0f1023e12142498123035a4d0410b8206821b03c4145887f021a048c08f81ad046e0ac21a2c1250242243a158c28b1222125c242890b0bea17747684271824a3a6a11bc48509264d0410bc5130acd0436145887f05162444086825311b10436980848b243903c6078828b021a21fc44d885910f61b0412691930e7602d40928121024639547428137037621dc28d92c0821b03c40868217046e) (ReplayFast.packedGroup 6 0x25d2456c039025922ae7b18f610c3a3d72423c849108e15ba44fcc7f2575224e44f8892914f04d40a486b7041e212423c41ff83fe11420b1c16321b1229636786828deb003437a4895914a225450848a584c6098451548a181d6042244fc26325d1224e4b9826d135122362af86d1074a19cc44644c98992224a0efc1df08f1227634b847a913719e42e0489986be0da244bc5c108f122561368b7e9127128462c44058b421012448c5130daa440c41e869f02a101c622e8070911f1b54327855f0d2e0fe423185830db5223634f847891174cdc31b84b70d2d101600a8501095e169c358847887ab030408443d38146007207bc79b0f2e1e143c683d307aa1a4407b8404911326644d98221133d221e029810891071c0420b487f87c6219a43ec69b0d5616d243dc6a9083121e694a8eba90ef1d941da487580a621ce0278108831f35d46fd818f1d0d21c635b81e481a70034007800b09fa034a437cfe5051121b63998418853b09e414e83f890d742848cf934a90d307dc0f68e9a90cf2c2457a83eb15e52196066886381920072430c6350c0e079242fc58521c5214622e885100de039c356485da1fa412242dd1a121ae40ea158c21f026e0ac242cc27b021120c630686cf22c618d4281850d0a2e1e3c23d858b1061215e041836a90ab183c1f14853861a19549fb835e90a3005422e863d00dd213e07e81d2909b00bc084484b87864b6a27dc31d09f51c8602881088007000c39044d9800613623e4c0030f910e9600183a49093000c97b484780065132422c003220d20fe00194149077000c716483780064f02382c0030e091fee0018b648d17000c34547f580064f0a2e0c0030b811f5e00191848f8f000c9e9477380062bf2395c003124d18ee001863a8d6f000c90346b580064a122bfc0030afd1ac600192088d5b000c88046a780061f5a34fc003224512ae0018c46892f000c255447b8006125a23ac00320ed118e001907c88bf000c851445d800641fa22dc00320dd0fe600186b68213000c08443bf9ea22aca1dac6970c690e46001872105b10e3e94683f886371724109417f805605948d7411b8912120428e410787d22fb2081c4890bf103660ce832d1995019e1df92d68007000c639400985ca0362001c0030e220024001c38f0d5a000c09a82150235000e1c7810709620e3c03381530006324c35a86a70d3e040c356811b07862fec10982150b8e49d422287f508f220c40bf8242852f0f945ce406780ce0c6c14b80678722041c356811b042a135c5fd84b10426171c23c80031926019c353845d0206116c6188c2f076a0f0c051844508c60f2c61292db048630dc6008179033e059452e445b88ba117c356811b042a454410985c70006324c0fb847508f60f0c22d447b8006324c033869f08ba0a346768ce719d60f2c23d8a8b0ff6274223ac6ad023608541c88165020d116e34f86ad0bee201c31c43918d5a04d410a811b071f0a5c18dcc3903f2309214bc1fb193d046e8268297183e07ac61240d98796036497f92d281b30f2c84c40b787e60fac5e2408d89da13c44eb4043822a0fac30087c680071074353869f08b6117c021808d0d0e1a149a2856300060e3c8aa83691a2e33d40ed8d248007107404686a70ee602c405b800308b6046c1f5872a816f010c04686a70d3e1074343856308be0da4693408d8006116c23a83f88093473c509404380061074353869f08b620fc41b804322aa4184340404388b6000c41f808d106e02dc06c804321b201241c8883b185230bc60093670742305c9a38afb032e30da06cc0d9083e2bfc0948aa281b32bec0948aa08093107435886a70d3e116c22f90d507220c6c00a86870d0a0a3456f921b24ee2f7c024904d24d618f2021c04301b202dc41a40d988b6000c41f841d106e0b7c353869f01b21a1a05bc08d016e211206cc6a70d3e036434248458072117c1b28cd2907f02c40464835997200ea394caa908462a8a05bc0b721d211d6058883e86c7002c01d40b786c6000c35680b108ea107c5c18227043208945eb8b49016e2a8223ac6ad08b62e1c1138219044a2f845a58aa3016f02dca0f8513026a041a18dc45b19d233840ed8cea834708a44e5408d811a1ca420e86a70d3e11d4342408d80061ab422d80d505ea109418d81a3106a2e1c04692af17c1210e1f48c90811b0fac22d808d15fd20fe001845b106d20ee22d8c2f1852076c6164837906e10cc20f8be2906f2f642118bd288eb000c08d8729034617542f68a3708ea284c41ac69f05191ca6001845b07f30bd451c842314650d8e5f48c8685eb109421d8be28347000c22d8005800a10d49a640059466107c517400388be001400181a305ea1ca468b42f58006001422f831d07f20d8c41b82f487f30c740d187e905f633d20d1c003000a320c18e81a317d233d20d1c00503460fe49bd8d0687f3117c1fc41a3906a000c641800508be068c1fcc2f706c5068e64b869f0d5a4d5c16f8d2701b234bc318861d03464dbc69241a388ba116c1fc81a2906b20d4001c45b08be4d1c0018312906b00145f482f4862b12e42b54005862a001422f845b0626320a18ac323063a0c5441a883b0b521f9c67f483b8d621a7c2da8837a6ae33d241ac315063a1ac434f85b108be4d5c1b28cf4862b0c5418e82f718f50c5618e86b10d3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3af2614c0211a9530969358646983f13bc75c4c17946a13bc51b48f5896e19e447a4c1397ae2a842778bd4982311f49f44c0f8c220852606d1d30a7206aa3b8c48f0ee1036e5e184e101b5302e7718efb064235fa581cb0313ca1bfc56d49759d5e35ac1908eaa853b1b5414e483184f620c23fcc2610ff111062208f6488df1afc23747c5802a1f123dec0150f79255e12d90ac846f08dc4ab48cb8d3625d242dc55911951746270885a8637174418d42f588720bd23ffc4470ffd1de695e87788dc71bac37144e7802a139a589cb1318e1302608790b290a716244294c0780464a6a600c2ef22e5194617993fa819719440654bfb8abe156400a84788d3f04d434f4bf9833a30f25f6ced71dde0c846ba4be9a10a051c7fc4be392c22baa0efc0c903bd2f86909934a900b00544024bdf9e822e2a390c04d0e4129d653a825d04d644bc5d34bab941e2eaa5e9c2c1088e0ef42094bc5971a10ec5094bb98d8a1afc5d34bad802a18f25d5d2bf16fd0cc6198931308d52da63a482ae96cb402c6e483211fcd2d365a68227044a2a9a5a6ca8504522e2a5a5d19b143d2d1e1bc848120d52d066ba8ed7065a3c12436ce1918ae3da23e6c41b0f9a21b245dc8bb04322d1a59ccb39169a2e2c6788a369673089c10e8b3a966f1fd41f0489f8a26158c44f4b2790664cda0efc01503be090a58fc0a702112c4e0a4815518312c3664c832d18052c2636a8634960f272454f826515052bfe4e48d0115052bf672a81591d992bde1f186af106d2b4e6e3901e956f1aec2ee862695331c440da4a9785c233923c3d45316fa0fc45bb41df82f2077c12040df81be1e1a53aca7507e644a450f4a75944e0fac51448058a362012481c43317191e0636887810b6216044814a71946e2f9c37f8b6880a301440c4472fa50e1cba083ca7107de0fcc0834a5d941e4d62397c72f086610d451c4a49886e10e451040bd8d7e02f42354a47886e10c45cc4a3d95c6089c57a4a3395ea2b8c1108ad2944b319c73d48b78c16458a3c8c6ed07f114b62af86d10a5a12143c846db8a261b6c9a0889f144a274a44fd3410da222dc44f46db8da216dc36d85b2913f4ad43c0889f0d4e1e3a512c13502921b442af8559111a22c236dc583002a1b6a48cc9191955274e9198168921f1b4409a81490242243a3f6c7ed07f1255e4ab905915d92666368868692eb04843518611095525b634b88b10ce60fe24b4c229044a2baa4b3c84d0299259612c8ad892c7170496e495192a20fbc1f88af492c327c41328b0c92bf092c664495d840e17b49d286a30c1214b4485495b8c9e242a4accaf704ca278a4abc25f04ba27ca43dc87b1c2a378c0ac8e2890f721ec0ad81551cf10a0e363828291cf1a8c47349558c22138a4a9c13502961a7e0a4869e92a32bc41f98b04929f136446b494d9b362c1a12acb5704aa285a44ec89d2289252e54f843b139121ee73181571ec1105638084148203040443d4949884210e44e9494784860324438823e928b033c066865a8c6710ec512423396fe2e4c5a08b9f04662c7a003c6d51e7a001c25b8632826f4ca45c1407f826e01fa002ca3d0009250e4a189cb0862273a4a1c435222d17ce2e085f292832eac1f58bae927f0b9c6954837906e4f2423c46138c26138a49ec1551d0110ae2158d4e9277161c9bc49398d2e0a7249bcee51dae0b8477f49359bf6395c0aa8eb0926737e477181f51d3924c600a878f0d0524be20f8a48925b116c00e491b9236318a495ca83043229ba493c4bd056d248e54c83e5152d24869948a84923f300c64c819d1831246e1938f3692334f2c4b54191a6c206440cb8dee8323353c0c88d64922f2ec4511843b23be2dca48acd6b1d76067c7544911922250f2489c18b285a2d5412b8b8c92230984136825516c1243e0a1890492171b44341418d989e063460c49079bf60634743423784b6099c1348a20833349f411b8199032637b2480c18b25d62402482c5590abe121446a47838f0637dc6b6819d1d9d240e3c78c7e8dfb1b442af86fc9203313c93f8c0291ff184410948058a8a11e232bc6570ca6201247dc6c30c5523e625885c10be923de025835e91eb21242b548f3863a4062478c6ab0d3a18d2477c6530cae1db2476d119210923ae26a93c891d31abc1f148e78a8a183a472cd41063a347a471cd0b063a340a448c169005605a499b86af11212386424856891bf1b442d848dd896e0e942fd48db8b82499a46ccb7f0bba2df23f1c6d50fc510b634c842c91af000c16d43bf8b8217e423e861886fb0df41df48d58c220fe2017c02f029d1bd600586f491a7494c1b448d18d9e1f1a467c3f90d3e18440a748cd8a6a194c23c47ed8f22184c23c47dd81f208d2301c603043a32a2172c7dd1c5e0b9471b47dd85ce0b8471f469182261fb434887dc9197161c0db80b504fa157c44e4245a37a0914464c65708f1231e13e84d921ad18568228c8e8c23185430884788b1f1ccc20cc7010831162e0db80b50b1e162c462c76518fd14fe29f83f8918742741ef48c19c9238cc1718e3c917f14e423c48bd80a228ea45dcb39043a2df245cc6ed0d0d22ae026808a8c3f22ac30f8fd30c423f2230fc61f0c463f3245bc6a10d6616c245ac8b51f460b947cc48b585c20b9c7d748b38ade192423c48b18d2e18ca457c06500c6) (ReplayFast.packedGroup 6 0x36726b2c2cd1a51064e7628d7503263a1a5b0c249140d280606080ee849f099c4ab824f1401078e12d824f04d22d82053c1e5014e078a24fc9e113de09d44b842a9893e0eac154499d8a7242548f74907920e3b120e3c1c71b0d21ce4ce88732865357e35a83789aaf0b2463b419b83363b1224bc1350292125a6aace2703f63f426a9c0370039353e01c934898e71a6c63941fd83fa391c0fc81fb1c45350e01c8d39a692218a310cd390c423dea6a0c43928c107f672381fd1c3118863108623205134fe0898f669a7b381c7af48cd919a090a69dc06113e9077e0f281df03c534de7548ebd03e63a6269ac1050d661c6a165c2cb0b1a0d5a698d283217534be38d83590b1a0b6a175c2eb06d934b64eb83eb13a1139e1ad8bc309cd22663a5835c8c8f04f432342eb85d62262213c4271df925ee3238150916b25ec4d344cf916a133c7cf4d2b99ea31d2694c7f106b9349e6ff83fd1db9078613c81e08e4f00b417887269a1f0b9c1708d0e9a4b31e464682e7192923d677f88f51dad339633c8ce49a470bc41b64cb183964be21cbc3c724620e5a0e5d17903964f2c23e8cb09a430b342f14d1f98f2315c60c4a9fa88e2a7a68ec6932305345e563843b13ad3456553840714d1344e84f87731e8602ca688cd6d1d7e0c84761405181de444c0284d0ba2f24c7463b4c2397ae0fac5e847718ee2308c25b93eb25920d7a57fc06b00392a5657f8a94978b29245e24d07848e2c524e2c24713892d5e5ab8251142d139e1ac8357010e49c20e5d1792796139c9c681ca9a0737ec6658ed69a033c049bb8d7487370e6c76c41cf81fa073a679c3e10d5e33ca67fd0ff24cd33d613b827901bd2d2e15d865e941f44a45a540dfa87a283c06f47f181061fc25aaca1304a22d52501c2471405184e335861299430d74041943296db4d749a2461385a2184a3c4c69f0f112d6e2068ca08b9f03a408443ad8e5643da14dd25b0bfa173c941429185220a6a1d1d3931732091c5b6429185222d6c1d683a296b70a445ad8ff696cf2f645c1824d16cd33ce1f08ced8d3633b214dd02b05363fec1ce903099e313bc2cc4cef89de42f2481c431120533b635186ab0fd933ae889837899d301840474ce79dbe1eec8504ce58bd219cc26c878898e71a8c35586af0fd924fe63c893f1919267629b93ee87470e8c7f5491798e6245a4bdc99d049625ea4b4c9691f810ab6156855099c311f4243848906f223fa60ec1eb03ee3072263c4c70b65223e2ac888e969f33841138219169d338e9598ba699c32cf410e8b96898f131c1b24cd996e6089c5d7482d822620b21c8c4850d05000e00181090722020c00e4aef94f231c23add1c31515154e3ad855280db117403649598e122bba457cd6b06563ada44ac89512b11c264578708996f504416d800b010e50cc38d48b9802a22e2376c6ed212531263638c48995318246544ca186960422610cc2103e23282227d407089d260e65b89cb00be260a47bc04511ed0ab684082ac82db270c0b689c4966f2cdc66c832b065a3e3a66ccd8d0652362262fd2832426462a489c91318bd309653d8253152517c62f485f108f12cde7b78f6d065e3612307c8eb08f2183c59b4aaf8b0e3092491caaf12451ba63748f129927161c3bc4c7b99262a0c1138a9c941b283463d46b1a25a1ac4888406599b20194031897899b328bc02f89b692cf1a7c4b34cd381da01d216ad3cb05a9167e3f6859f0d56500c80b4a5394aa29440868a5294e729cc10c8a8897a719345e9470b8e164a92664c96b2792053a557c3e907de2aba579c06117f12bc657883e515e5324e112822916f9218e702886319263b4265dd1df15c932e6395847885ab32ac16a84dd042932de032806312dd074e2c881d29953182c16d41d38112074a163c4d7058d150629e854108e9328e2cd90c90cbd07f60fe8f58993f07ec6fe442388464aac3b4879701f21e348b44c9b8c5e18b423d85c1100d325ea118bc32792052a053c0a70485324e0fd8df6991f2c7c0f348639c0a3aa20bec23f048205f4431492f886a10cc4974c87a2ca2e325b5c24704be2daa63dcc7b16be09645d34a2b94562dfc1358a109497123c5254c7397622dcc1328a229457097c12e8a2a98b32dfc2118b7a884f0f2c2134b6596ca31cc62c4c83a3a2007214fc29f171a09ac509429f84ba0a7a63dca0d143d31ce1958dba883714dc20642458e02106a064c0c9048931a623e915a98c72c7c00e48c18d461ec2172c2e5118130e625b88490ce615a2189c53b0625208e29d83188a7f14fc6b788231db914fe29f8329065635f229fcf19065a35e20e4cc39039114ee29d853e98b714ec2c688c4985b062c6164c599b460c947ed4c55857e128c9014c51a81a474a626c5ed0c6d23d61738f02906f17ac23d46318ada1b3c47a86308b3f167c41b4c3198621fda625c439145525664ac8ae2988f0d1c9818c5a987b23a43f648d584f6235261dd407263930e661c920f1af930e618f83271add30de76d8d77065a3c4a61ad179222231da614c023185130ce243847f0a3930c69408556985f10d42198a2a87af0f5c80782fc985b1fdc5744b5b874240ba1d4ce0107523b6c1d68f0e92db1b3c4b643a987560ea476e4a4b890215a2279d0351fe60b8c801408d811a292c27989d48c3b2d6c9968eb90c3a)) (q (ReplayFast.packedGroup 6 0xf664f9834313e225c40898602868725c40898cf90f461d143cb878d0b260d0c4ee828f13c2086424f43438d920c94147897113c208dc9c843258c1a452c05f88d1255e193c32689e913be27b476f841f22824f6c4f540f1a0ae276a05fc0f113e202fc4f183f3064a27bc2c289e712e203c429789f0864b03c44f880bf13c615cc355933b0f961ce44b884c307b20c9432f40f1817e278c413897102260d0c20e858b13de16142c085870b06279c4ed8da513e6355435f89e901e223144f583810cdd36962c185810d4a1a743c78c050abe1684458458b92e2044c05f89e30d3a15cc355858b255e27a41f78e5b197f139431c458b8ae625c40898da4868725c42b9834313de4d4c2728ca686870d0c366828f13c10d0e4b8858513ce01f42c389db022602fc4f185730d5603c43d98325997e27aa05fc6ab017e27bc19293ab13e102fe2c980bf064b162c4f38da712e102fe4f889ef06860c944f4858b017e279a2c5c6ab21ce36b21a1cca713e10c964b884e50ae61aac0898e5b07ca27ac8738c6707c502fe4b8807d13de1b242b9858b194e13942ce80bf0f961ce41a1832513c9162e4b881130ae643949a990ef09ca162c4ed4dad93d60ce42c285910b1a16246d684c312e136b64b889f113de1b244ed8827022643bc23683e513d21d9447844c393ce16444ed807b0b0a27bc2b986ab02264cf44f190e713d60fac2614da7822601f46d389e51b3e11dc4f04da78d8a15cc35583eb07e227ac4f483e107c60dfc15d89ed0f6610844f24da593e61c644f24d9f9b46367c87489f29b4747344f74d9f92e210dc089854b0e321a4c05e85dd051e27c207ac53701e934363648d0c9b373aac1fe8df486570cac8234d918a42159428e84d30d9e0fe4339863486570cac6c88ff49b2f416c0474ccf999e1d0c3cf926486570cac1948dd69b2b145428981068257007c0954d93830e061407e86b49b1f0d6c63b836128a1362e006803a811700a40454a6d85a222fa3adc75b14d931be1bf838e8ba71a6c2e946678a9640fc3339036978f1a54637465586463f7a136c655174e09b450f434594522df45e3834517952bb699489e0949b255c1278a4c92cb25945764d8999f62b926c3c4cb027117261ed84dd0b921862227d277089d36167608ebf05c23b226c1cf710c6d3606403867508e930e631b9163286d22f63c188bd0331136626c82da940730e412e8a028937126c96e4d699ad2275a6b9d13911f5350e7588f0302b2395a1e7c0531a860f3a59ec22504362cf20edcec71d963afc0ed8ec29aab10d421989f29a9f0484019801c877f0efc1fc48cd802a23326a1c411063134ae112821b15a1040e23e810298c351446854c39a3ae2842350c6a124792b8e61c89e304ba2b8a61cc25b04ce2842479c32911e52b6626f91b4949b2b6412889e09237246c6304a1b8d461a6461c496194363e3232ac96104c609845264413a56244440c3865508251aa635486829437392c0aa8e7c8093012421c8a1a990f1b449c3868296d72dac6434d039496420a67ac38307c1230e4b588c299cb19fc6a1499d933a066262fc6d518bd25562af855912aa2402670c18d18e9240e05181e090e3291c4818b8283c307844384c73a2f600bc0e648c7918e07422fac4b7052617d262fc2dd0b6d31461d2856c987b47341d290e90ad9303663993bf187926ee62f8c0e92fb2fb468147dd8fba3f8248fd1b519c24b1a436c43b087226ea41fc977086e25f21d2c0391a86418400a8d43074a12dc2ae86730cf221b441f878921d209f42b1891f0bf229e444d859106d23ac248fc3a51a86005425b855d0ce619e4436883f0ac609f41d6891f19ca494c1b482fc907f1e3c34b883e90db0e942ae8d43096e005443680151a860e943c4803918191e2633c86730aba12dc47f8c0f0b8e1e22606c3a521d2350c25b8d4f181a29e42fc8df51d52171c0f88e98981b353c6a183a50cf219cc4a990e90ac6062c16f839914f237d463883ad1bbe315c8308eaa90db1e3c34b850322c511ce34f8150874b00e41d240099caa002476043a5874a350c6288473016234ac428447388e60e946068d4288e7457c6a143a59a860e9423985110bed11ce1d2855b1a86005444585f6874b350c8308039002a350c8e683a509fe14442d385a10cda17040588cf4874b00546a18037073247342ad84b703160b7c445926718d211cc8af88ff14f2053c7548ddf10da22741d24885886e10e44ec4235846a03e44424cf584f633d453c8cc49a7b044c19848fd80f623f262fc8a711fd311e056849698431c842f14c1d86f236725f4ce271e6a07b47af4b599a7a35540fc81f71c992b8693d8d671b3a09e435b4a1b8842286a50cca1904a22d6249cc5170c6d247e2f486730cf21e22482c5071271240613d8904911b156444648bf98e6414a44fc55718bd227660e8c208db70bc462340c9913e1b6a00cc0190191078e0f18ae08a7b240448f41c78a7a071a1e9c12507a5224609188be89a3134444e47cd8e661f321dfc69b077d0b162898890852b0a5416248e78d56239a49cc6d5127124163688904800f001c2d9488d8242223242ec2df10b9229e09288a68e6f005439b4afd95fa3aa2521cbe9195524c6367893092bb00544ae46fd8dfa16ca447c279111d24be4978a429ad3109455f4d678bfa) (ReplayFast.packedGroup 6 0x14dc1ff91110fee16bc3f6945118610ffe257821b0a2a1a142d085a7002a140429b84790fea170415b85a9063a15bc3f683ff0ffe2f0403a84051b2a24941488ad315f5101625785370d0a16842d380150436140423c85c1058e1034202927a87ff32dc6509344858f0b1c00a85a10436140448086850b5212bc18e856f08c614e40b386170a26145448388671dfd0b1e10d85010b4e168425780150ab626ea10dc2c7074a1e4c27f85110d0a169c2d0821b0ab21e4c47c88628437169c2d084af002a15bc23c821b0d6e367218ec53511650b1e34285a90b4e16842578015058e156c24e86a3063a135433687330fea0f8465b431d863a169c146431d89321a14163855b093a158c3f485a90b420ffc18e8357217219641f68ec4863b01648288ed71d8a3bbc307831d0d5226d45da8b7f0d9a01f448e46a984be2dd44cf81130d7e1c2a307cbb104be2dca1ffc7e9058e1a142ad849d0932158c2d485a70b4212bc00a860f07fe3bfc7628bb116e609345b1890515ee2502307c6850b52169c2d084af002a0d741ab804f10e6183c20586590e6634047048bab09fa250476443ff97da0ffc68044998d0a0b1c2ad87e90b52169c2d084af002a24dc3078650858f1e4c2d484af058e15bc342849d0cee126432785a11e72005426884d50c921a8c326821b0fd2169c00a8d8b06c620d457b882316ca06641cb832515f50b1e3f486850b52169c2d085370a7221246a3860d0c160b1c3288793106a063c49a893712f912762d384af002a118c395849d0a3d1a8613b827b15dd1a162d48c848d07005444c460385e645ca15fc2f7260904e6265875d0dba1b9c3d78139043a0afa2fcc26b04be271a2ebc7ed09b116560208c41242a47fa25ac16103690e461c883a526ad0e4683083908937171c6af43958d12173c79386a887234e245f784b5036903ae1ca80eb09361a22075c391007212c41ca8391002a03ac3678505090a1a1c24dc0ed072a2a62075c0eb0162126a1cac39101d600542b2855d072a19e433983a506da142464287fa8a1317943b6439581d60e941b6839102ce07f21c8c0eb072a15941c84395872a214407686a0896b03b434443418d360d021cac395095e12d40da44d3874a06d21cac0eb15320e461d290e306da32146c84103967a29ca075c7110ac6040c359858719ae16140da80eb00d6022c08441038da2040c2d881b501da22e2081c595089a237c36890c3239a040c24085070a1212c44ad890b0d460e441098d8b03cd0e4653c84811b160e5475a83e1020d040e2ca844d11be1b448e68015020612141c888d509a50e46368801511be165422681030722123c91a8d810a2209f413c80ed06c631f2269c6d1002a0e443c7847912c629e42e3889d1989040e00a848709fa134c08184d70c76303c93d459591be1b4400a86890d421a1c25885c10dc202c42fc4577802a1b849c34555820612fc44b426fa42a09ba297c01f25ea04aa261d2e5242a1552252c6d922b10f663379384849f0db434185a912ba156489a8365002a47341ec86af191a093c4338a6d10fd093e13c824f18e90f661b68683239a0d942c280150ab216a44ae913500ea1a1422387ed18c223544818683246626744338ad71d690d0e7c68de712c10c961cc911b05210b0625d84b710c5086e36884b10ce615642d0889b197100c6929803083af02ec89f40f385ee4b5a078c1350292048441b40bf817e075c4f440bf81e202fc4f884c313c20f644f780f309de13b41a189c081e7089c75c40f1817e27c426189e107b227bc3658971022220a441284e5044e03cc99a821b0d2a15d42bb873f0e861d043ea879f0f5a2adc313859913e617542eb84a50a8e42341608324817f0f644f784c313c225c405f852f138203c427293af13b64ea410c89dc81e302fc29789c107b227bc26189e10d9625c408886370bda086411b89dd27224ea43a186f701e102fe1ec89ef098627843658971017e13d44f340bf92e2130c4f0811107b227bc99a87430dee03c413e80bf104e45e437a8c208b1704d4929449f846e3aa2192c59513d9086e34d84c313c20f644f786cb12e2086c19284f513d6278c87389e687b325c426189e10222127c4e086030b1615c43a090a707b2144c4ae458b92e242d404989e700ee162c06489f08c07130c4f089f30c06207c4f24603898608da24fc52f098627844b886cd054213d403b807b13ce276c2c589f113ca09f426189e10cc2107405f849f13da20bc4f986d10c9a0fe42f6860910b6424a2c5c3250436278ca0089ea8a5f130c11289e0893f130c97e89e0868700e44f1421b87d6086a192c3f304350c06180918e83af25c4089821b07e20f941f789f113d6278c3058e7b280a0aec4f3807d03ae27cc6aa92490af24eac4f741d7a7b6182c05f88270d9e1b8c3e383f9213a277413b827913c2277c4ab81d71949086e10d8325046e2bb2192c3431b45086e1a189ef043647344f0421b8436127c4e0821700221e5c115878d064a27c210dc9dd093e270410d801113c2130e6cf89e4893f0d0c4f791cd13c2004406483d9844e27c21e8c27d0da20fe431d8485027e4eea1a1c34313e2164c1e889e1044e127a1e8d0e9068627c44b8811319f21e8c3a289f307b227742ee83d113c2130c92689c109de1892261c971022633e43ce857101e1))) (q (q (ReplayFast.packedGroup 6 0x61213bc563190d093600f84a90985090e3328c7e83d32e0c5cc854b172906367cf8fcb01b238920c1c03510c9060679f806f03690526121830a820323b46a74069825a2ba2020c67706d900fe6388101008200fc0f68c18807f00fc7a58926808307bc64e403f830231c401f84e504f609dc020806925aa22ea034c069031a3d2c64e4101996a31b2034cc790042016401f814918e2056460c853d17661c3c36f87a880834cc401fc101008200fc63c827904fa300c1908c81260e1f2c0d54041807e010464a806903030404601406998f20c846408c8919090106080803f161a31e201fc03f18f2052413c827b04fa325463a8c4f260e320402091ef25b2060c0c08c991806123c00981e918da01a41028c7080d3067c13c827b04ee2b3c568824b049a1652020c27d04f24c1c6408c7903160404601802100821ce406a80690dde1c4c3888c7916261fb239ccc7504f209dc10d403f82d631e413b81010f962c4c6708c19180608c401f87130dde47fc06a873884df00d400e4197894e065c1378cbc8fdb08c460c47cb8e2232523d4cc4319191dc62509240862b0c545fe93208edb1fc41ac475d987644423a9c3eb1cdd1ce613c821b18e91cd616f9173099d1ca675488631bee1114434470b8af60702100d24504011bd637a803a874f11e424288490d0d0afe77b831f064e07cc6d583a7057e1c2a386c0ed195a212a385cef706460c9c0f98dda874f0e9c6e546f980ca222a163c015058d10a6253888083af10a40eb4071820201c2007c00f1ac91176080845c887f0d8421f46e781064e8a36dc1151a7d1ade2588c9a89a312bc26846b3a84e1dc2156c4a705591ac613c894680db0404036417d802a05f2357c5ed180916d62db80650b691aa60bb843c8d431ec44d846858da2131a33bc58506c9061639081848cb300545004653a70e005436886810bd21c0a328c0a507bd18661dd915c8c07260c05f8cc312fd17e62fc8a9304ba27620ded0d1037913761f083df09ba0b622f9cea91d9a056c6fb45f181261be440a45cb8bde143431b45af8d8a1b345be45678ace1b2c3608be48acf2e2435e8b8c81234b2c04842cb8b1a1c6c07f835709aa13841658d3502d21f5a2a2d103194e151227fd0b70e69115e45092e287fb07b475343a7864e4032127c437189506e601c81b90abe0ada0dcc1b9089a00e41d386d10ac6019412783fd12b235d2127c1b90abe113433b867f00721b4412743f782d21a7c94841b980ca0fdc2d181b90ce6193c22b8169121e49ea22bc55f0ac6417a0dcc56324660fdc2d180390abe15643688065002a05a409a869f02922fec2f887f503710fde368806507ee0ff62db858510b90fde1d380391d62032468091cd19b10e9e2b180b100e90e8605f8439217d0e6e84288a719550c2e74d8ed103de3aa2183c30707363b6a183c3a1074e3c22121cd3703d607e4753422f848613fc32985fc83e72144080c101193a063613c827b18ea496c0f98c6c82030404388818d05be249c692418d8202457c13d827700724b5445d8c70820331c40c6810104f609dc96a8a78831b0634080860311d21fa463c8c8d1626321413c827705f6248c05885ed14ba2a5c54f418d8d42040608092d904f641340a4827918e2313c6368c75045e08140c68ace8203054c0c58039124e31e460c810107320f0c2d783fd191a0b9c183893f1a1e239402586da860f062c01c892718f230640a9810107320ff464685af05c20ef41e186af07c202c432892e311c504060a4813502d200e460c827b209a0c1c08085ca820b1dbc1854101991a00d41fb8101020a2f6c1b58c6707be36521fbc01525c602b43a941058d660414357810106be2f6c185c3e10ca10c1e2588039124e31e40a9818b183208c4386875504f6413407693e70b960c1c84381ad007a19fc34283670ace115c19c852507ee0c2c66681ed195d172e65981ed19a116be1cc83c51a3d169e8cf91fb23491686985818889ff08f491d81dd08f212760a18c0e893311141e1847b897e0dd4022927488c7477c4d1423b88421ca2022c0ad018a09e411d843d02120114704443d802a15fa11dc43d0475113e026808a8537031414d823c887b02b40628279002a507c42c884d01fa1fc4455817f22064a0a11dc0b1015a005411d87f10d6908ee00a8279113e113c82681e5053623c424484810b9611ec11d4405a09a218211dd09d04764c5a1ffcca712d90c5629b8314824b0494984805518c50f460ab8c54863b048458f831d1906323a18ec121163e221c00e42c790ca4452155c43d2599086e5aa825d048e281208cc6c507e6046209fc27d0ab2157c00a85a307a233b4a2885ab22f2494c6308d8f186a04fc06886b083730adc1e340658b52086c2d080650d0a169c00a87a90b821adc0b38d9c80cb086c0b382c70436140428986850b52169c2d084af002a0c7423180650c321adc2e0881680cb1a1400a84af0436140418e8463058e144c28a85a919da14e403291cd0fd2241c49b8a331d6101963428015095e086c280831d08c633b42d385a10a5a0ffc16385130a2a16a42e487e918ce00b438d93f9037201dc20284990be60a4499782ab12a226e45d48bd70c7a019466a44998436144c34285a70b42236c1e34405802a15f498b43ff8436140428a86850b52169c2d084af002a) (ReplayFast.packedGroup 6 0x170c42f83f883a3039458d822514cd06fe0bf80e51636299c5918421044a06fc99b8b3109e23ae20dfc63725ae4f845db412981ca299c21086cf0252458c881860d049104a609484210d9e265458d811101ca299c05a84e501d627e4112825d05021cfc3a1871d0dee057c1388127165606fc31a867d08ea193c39441bf88421b3c35186090c0e18b439b412981ca2c6c53384211596058c58892c7043e05d43c981291be903961038b31084206fc36780e51596095c588817f164602d41c98b1b03a2098c282850f07d2121459687931032167c10c822f0a820c221c9c28f0841098e4ca8cfd0f461d1421090ab17fe11da103c1bf01ca2b2c12b8b1102fe2c8c2108513239a2c6c0e8c421116e2cb41f482191a0906fe59a80e5159610844ca81bf166230ac4fc8045162a26540898207166906fe0bf8b2301ca2b2c2108513239a2c6c131932907d24cdc3058b2c81cb108405a80e503a22cc2072c421051e265458d82571622039410c827481cb05fc59185931636108405a83e9165a39ec9ed821901ca0b4c0ea827d037e27e212bc421051e2c6c210817f164606fc4fc80451a0e513c99483e9165906fe12e848282ff3d1c0df8b3108420a3c58d86cb02a605fc0ba81351786325c1128b2d132a10841478b1b02220a247568eb50e7e0f2c3988eb3041a0e4c12b417f85f605fa12bd14b162105fe21082570a2e299c0bf89350842095c28b850d20d5095e210803914ce00dc0ba92c7029a183461c424992a605d2103c2570c8646cc59441bf884226542888113040e2cd435f824906c22ca4595843708d61e742b886fd037e2b2a37ec99502261afc21b846b0f461d1421086d5016a473458d86391066183453387951621092621085110b66081c59a8995074a2b2c59486bf086e442a103c4210a2202d410382490df91f5e2af85590e2509262108511132a02d41b08b29165601f48e68b1b0d9a092456583a50f010926210899523ce1fe4124847793f2011458a442188421fec58d44218ffe1f5c23b8b33165220bc3308011166a10e421083eb0da227e45978b2d216244cc5fd90c28fff2ccc3fd822716351fee8e687d68feb175489b448389062ca23ebcb3316621f5c53384ef132a044c23b80b5045231ac59680370df62cac87382c90d560f7c3e587ed8f521dba3ebc03908ef2ccc59183f308ed1f2e1ef81d506bd11de145847716351f26272817484c309fc56e826116c11af635e929c86e70dcc5f944e38bba3e5201fd21709c600fa215c7e9005605a2072cb1b16622cac0728994874f0e9c21541558f9205540ad8e7e874f0e9c0aa815b1ac11f2672781591bd10e9e6ac81591a9100fe01f83a6887b00fc21e4457807e115a18ec03f06390ffe01f83fe8f5300fc43a4721807e1c822aac03f0aa9175e01f85d689b300fc26c43bf807e0efa3c8c03f18410eb601f83ac8b9f00fc2e7478f807e344a3bcc03f16b51dce01f8962800700fc0014739807e259a2cfc03f0b3d1ade01f86b68a8300fc2a0472b807e286a318c03f0c6114ee01f853a862700fc189452d807e14b238fc03f11b91c4e01f896c8e0b00fc4a746ef807e24b2356c03f11ad1aa601f888c8d4f00fc4234677807e1f22332c03f1091191e01f88448bfb00fc41d45fb807e1c122f9c03f0fe9170601f85c08b6b00fc3eb457f807e1dca299c03f23d9136e01f872a89af00fc2bf44d1807e1ab2257c03f0d4d11d601f847488b700fc22d43f9807e0fe2084c03f0211109601f88ce848724bc212843508762fc20f3c03f0e4206220b1c1630c1a458c01f801502c620c4a0f860d09ae079c28986e10d4e134449841e7a83e00540b188310d9e452c0f3941f09ae1b3c8a5801503ba193c3e3866512620594619416382c6090c099828f03c61ca20b1c1630c6d079e01f81651b16079c382893b0235058e0b1941e8487507c121863702c7058c4314243a2960774a0f8015095e090c26d85db02fd136e01f84d7119211d2121c4af20be507c015914b03ba17ec121828f008a08dc7668df70be63b2426d83c51d7d136e01f8399002a0b9c62b8c211d1512be022914b0bde0dd2121d14b03ba507c00a84af09b6090c29984b708f112be25791030f8e1b542b644afa2960774a0f801509ae12bc23c889123f203fc3e2817e8b2f244405f895f12c914f67678d6d065a3afa261c539074a15ba1ead33d09da2f1a1a0c6390a1e21da190c2c10add0c2e01f8721125909f601f83d484f7191c3bc4239807e158c36887910b6107462898b26839b16142da41759bbe08e4929815302ea362c649830a82eb00dc11c925302ea161c1b48d4282eb054c096915f269208e40e681d102e605d403b8afd05162eb406f82770d120d04505841d042a165c3b48a79183e22d211cc1530262054c0968d4303e609ec0a9827d029200fc0519349036208e4354427b82a64d240a98afd04fa09ec1b6939f051600dc31b861d06d2126410d8a0d246e0c840d893070391126601f801503e618f439081b0864323dc037430b86d6350a13ec15322bd09ee0a9827b22be052213dc153269241ac95a8481042a17f2117c03f095e18bc316850510921e3c4704141a2be04cc25f811f0b8e413424c822f0e3e0504607860d21f2157490b422f8b8e0de48af8133097e047c432822e84f333ac1ba4185807e)) (q (ReplayFast.packedGroup 6 0xe44e58977006e005408991cd146a305c37d8a2d059249e466489ff0ec227dc0448c7703a614cc380931c87b700e44e583db045628dc232840287b725dc01b803907b628b4a0290e7059228dc3558cc912ee04441ed8a2d0d9a0a243a186f700220a843a383f100ee27dc517835f03a6204498e4403946a046e21087a30e8a25dc73d82bb080628b4420860b0d9609fc9c8821b088a1b3c327811b1031111613f86cb053e4e42210c9771cf60aec2018a2d280a288c305821722c20fbc51791dd255e0e3a201c1110d9601f42bc865f1946432c3d9877509ca1d149c88669116e28e21edc11100fa13d485a84030d1e1bcc51b876b243239ea1cbc3c508410e2661183f107ca2f72194ce1f1f290c2e72f81571e5905660ac8dea85b34ed402680b285a700541f0802d06c61dba13cccf7102909466cb87d283b72dac0ed4231878e17cc1cb40858ac60e5403a405b97f61a0202ac2c10f89012e014835e806325041f483f317b9002e0b3800b0062144c28a8065002a365401a87910bc611740d78084806337f475a81f71d91002e194850b0a2a01940a980150b26002c7898dfd0952016c01885510f7e1c5475a823103f63b6c4938f1480631494294852b1de63a2402a885519e600b43b7400b8a2a00c402582d30016004c995808305b20e6428a850b056e0594194851300ca054c00a81f30f220944473827885b3005413e80b285a7012c018850b0a2a019400a82d907c221f4473836505a60d3c18542d98096005416c802d0c790b6628085150a26142c025915d07b600541c0837f076e178c058867705a60e3c1b28f008097012c28a8065089a0f8a025c031002a16143e540318a16019428080150062012c42a848f089649a2025c0310096005403282d9068e0b4c43e8311a856007216cc031002a140428a82d908ee4b8a018c1650a16144c28a80650a0200542228031185a0e240d78951117e115c00583112655115e00a857c889b0d9443e43898a16140400a8055225a150c6798389063111162858015088a150c42a44458652144c28a806502a6005457481af12a20e6405883df0fca186440883b71a4e1bb458543298a161454032801503e60adc29f8b410392115c15785ad065211149f283de8653019428a850b056e059c0f981c902ca11349298c2d0652144c0da8866889b07cc28a806506ca113222bc1f30a2a01942d2844d8fce2d02225d12d03590ca6285851500ca112c15b8eff0dd23b6c789836506520d2c22b8f0e8897142c28a8065056e30da222c48f18190ffe026807487bb21b441f431387ba0d3c928408b8696022a13cd1cd03e6085457481af15a909de09e868a84a321e46cd424d8e122fe20f8c3a50cca4df431841c7838e271c1288a7a838f09744e2414d8cd6022a078c25d15cd03be25884db0a39031e34f814c8187005428d40b5836e02d42ed408595d2219a026c0b1072a1114026808504ee005405680c3083a112c33d867501d2173c96d92ed0f0603f43f88739018e1aac1c8817512fe293c52c8a5f14ae204c61f40c7810a013487485a1072a0fe418981c70392486c56d8ae5048e3622061c085072a111413b90e901aa0ffc13c9277089a335c70480ef018e030c0f8928916a2121c078923483e31e0c32e81f115be3b3c6fb8d6d1d0a0cbc126444da42e0e561ca808500e10e5613b867f088a013404290e901de444c05880c7072a168475b8adf1d5107c66ff8ecb03e23a8a222c04d010a04bc13b404d87fe09dc026867f0311013602683ff81ce02b422e843c83271c846c9404d809a062601a8658809b09dc00a865d01aa113433d8675031202b483080e9009a0fe41c892b5007217f426b87a910ae1652026c44d010a09dc355819302c6084c91a85c7009a11120c9c08501d209dc83080ad089a00548269277007217f426b8041038e1ea40c9439188ea1dca0c4c08519a505ee015827c81d7113491a4085872203ac13b80b1246a07cc05680b104ee00540da81b122be108493b817b0c7a062404285cf19ae09ea0bdc00b093103ae13b839101d600542f585ed22c602b424592170e1a03a40d8817b08790e4607580150aba15941ff8563074a03ac1b683911d6209dc00a878921d223d445d427784ee218c0a4905f090211fc02683788b2b37347778ec51dae3c146ba819f0b2916864b481631a56295410c8a50872b039c06288bc84ef066c05680eb04ee00541b68369074a1fc41ca419b9e0e3b140fc8eb08327064c5f6819b15b5070e7c88e1b03ea3caa0a8c0ff038605442d0911d286d170e6178633177d0b5e26e82d689e3156437c449b873a3b1a241c55b0df111ee25885c108f111de00680e7000510a616483de84f3171c13c442188f611121c9c49b06e90c2625885ad08ea136c28f42af868e0d92138c2e709420aba131c3bb0569095e00a8696849316a40e8422fa62241942144207894e4c3a0f2c8f30caa3fd20e8c2fb06d906fe3c192251d15013605692772436357c0268d9282ff03f4084415f802a09f20aec0150052020c31e4129802a00d413e4127802a0d3c016827c823719f41fc40e588420a3c58d8129166a1b044ca811101ca05fc5338421037e13940e882890e7e1d0c38e86f702be05741388127026a2caca0f82070236362c0f28f308237046c3038b08840f18b440384b10c5e) (ReplayFast.packedGroup 6 0x329a043c087002a1d2c00a80ef005a0b2c26685ef070103be00a835d06b21aac34e86a50b0a16242c68105068203ba043c08705960c342588311005a0d7401a885e862304240af80a101650c3600a8ca708561c6c1ae92f10f5200b49f08310859718dc082c01511e21c6c1ae87a9005a4f840824087802a03fc04180870fe216d41e9876f27b602b4165835708a618dc282850f061a0ed42e9847888a7021c07f85b5002a020c3b787f107a602b49ed82cb06ae0d548a58089082a10ac948430d861a0f3e0028451079d10ae23e84890c12360a20ac5050d6d0d5e00a83570d4a329c4788589048a1424121c45304860f3a165c08706a60b2c16d43cf9c8a007c6e443bb846e081a153c2f706d9070e15381c280a7014c0844101995604041f142c39182477210fc0150bc602bc10f42bd98ba322a143c53b24e20f3a103c2870fd2081c1e28636840f081c2608397050e0f041e28689097a1fa430f83bb058600b4015842b07be21ec5568ac715762a7415e8fb31f62198c7d642c38fd20a1c1e2861f07820eec1cb803b0d120054058803509b6178c3c8845d082a06cc57482c316b113b627684c0884f109c76444bd897a13fe17b800086b30d6462d835c89eb00dc05784cd0ed912f6143801509ea130415b847f090212f4057874b02121fcc06680d110ca0c6402544f58082000226dc03509990e063a5871b1a5e0e0433544279d52188c7664397a6e600021bbc3a50e2615a2143c2b5040f0bdc762420589620a1a101c13907e622520cdc6ab0b920d7a0a0c15d02bd012e016804a821b2a0c537810d14f9000626d8eff06ee3c0c758819b22be054c0b08e57072e3b5c62187af0e2e05040008d87040608148268e9e82833bfc26d8eb10336457c0b08e5706ee3c0c1cb8ed718861ed43a888f502823c1410381f31ae90e5e26d819b22be058472b81531d623bfc1cb8927078a291474f82df05b23b94102842689db00e409843778e22136a0a0c19b09b60ddc26d8ec51d6205040f58e9e89b73ac46fd81f71d890b6605285c505b1095612a8adc89ab135414344d7873244ac148438d8ce60e32170c2e1022e45ac603427185ce1d5c91f8270899b1ea42f144a9806e219224ec0150e964fc224cc04d271d0a9e0fd82a6890743c467e44658d361a8c35592830bf5053600a85db02990596090802b0eb205840b281f310f20bdc13182b5124e18dc75a8791035e0db495b886688af12cc970431f9d863afc18f8ece8897121c23f828685af0d3c16b43fd818e05d211dc23b154610dc56042bf857e4102136c2b708fa4bc2130c56b06d214dc63b425584c209520fdc1fb07f904e61368be2804f0db41d28c51009a01d416f836906720bec17881750896469c3018d711aba352c6b58d7b004e04e43d0444b86da0e9417d89d28807339462842878a3e002c28c421b84363b2a10fc721039d020604085110016161c37a40818daa161c00a9159043e020422584028103115c2c380150daa456431b93370b8217bc3de860d010215f4143445f9d920b9c75f44578daa456400a84870df1113601c83648897503431b4403802a1be21ffc1130be10f6e13284cc833b12a40ce852e87ab0ffc2b6438d8cf20fe2184c01508fa121c24e42a180160c2214ec5ff0f490a1e36a85b118e614e43b288b0843f1f5c3c0407180e20662004cecd1d8e3a6c0048ec883a71b345dc41b98cea19ec1fc41a3801606e446f85bb0ca5065600585b2828f051c0d18a13032a00420d1d1cd0345051e0a38a3107d6046a0d1c1471462046c1f5811b0c36068c4e58c17146a06540a38a310c0223ec3ec879f08be25da0d1c1a31426065408d814714620fac00841a388ae046a0cac1951426046c30d846503450656113811a828f0654509844b0236051c51183f3032a0044509419592ee051c08d844d028e288c08d811307aa473451a414783a60f6a0a2c8ef2205046e1438a35146e25dc08d8145051e1834a0f93a9142604d44fb857b00f606543e890d10f860a7c1c686cf197d051651b8145051e284a0a2c9ff04320a1c51a811b12ee09d420180391445046e1438a35146e272c1508a13023628c4241814513fe181410f87950e7e1cec39890d1041a429414e41458542284c4e58225146e507c2418287146a0a84509811b146225dc42090a704ea198420183e5083a288c51785cb23120e3c40689f7028e051438084fe89070a1c1b489cb0542284c1128eb085430a3c51b4287a39a0a1a14ec58b13ed0a1e24c82a1145a16145098a3710820044994821b050e002c14e89cb0c1a087c4ff4287850e12645098977146e1b548ac802513ed0a1e50986cd12ee126495187a30e8a4ca410d8a371082223c51c8287090602fa24cc2a1145a16145098a370daa100c4158a22880728dc1f4840314610a865098a370542126441e821913fd12664bb8a1308ef1b3427a42a192ee284c4e5807d044a0a82232ca3708af473401c845688bf0fac67e444d889a288a22bca23089a288c51a897702260f52226c9770d8a0fcc951879d0f5a473451a84ed217a27dc114821d139649344ff444b8806089c51b440384fe005430593db08061b5431a93370b8a19bc47585070b0212bc22f83f904361ccc1c791de87b70f6c50944458bfe166431385470fe9074e0e98421a80a2894a0741d3946e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a409883a50b6904c609380c1015a02c496d81b4824f03140608003015a41ac0f9934908fe049c0988003224205ec0ba815e826303140018b4702f60844145915f269207cc8908131166e18dc53c417b800641ac23e80ad002a15340bd415fa2be04c405883a91541049e2e781b101fa079a062c0c50182000c056815f2692049c06080ad03560a6c24b823282bf03040af817783e606c20afc0c1018a02b4093c1770879030600180ad016200540968071009a030402286b501fa1fc41458127089e3a2a093c5f7057a168475e40c1800602b4060810901fa191c0268071025a0a2c0f18ea91d161682060c28b01d2013400180b103c603042d0894d1ebd0306073804d00e2000c09680ad01622ba40c9848f281a1fca038c071015a14e40c94071851601c400185a10162013475481e3008a33fc15e8ebc80e3000c096807080070a2c0af82c5000618dc0568ca704f604cc13b81688007057c16280b1009a18dc2158ca705b24aec05680b1002a00e401a92d703e6030431e827d00061ea442b89371b9a049a16cc2c502be02c42158637009a503400a86f909290ace08a8113134d08ce056821108ca08520e9c7f106c9057e119803901620b140268035002a057c34580ad0fe2074c16a896b020e3ad42fb8f151da60acc64f4233807202c4162804d006a00540af868b015a1fc40e982d512d6041c2fb8bbd1e29074e03b85f7046613741b781d3177a22ec75e41d385b23ad43c383ef03a60fcc8ca89be85b3265c5a7814107de074c01292a30f361dfc67185e108660ec2119c5f7020e4d0c75a88bb132e2d3c0a0802503a6044c11985e10866401c81e82e308d109de00a8276858b00e4000800b06d906360c68d9884db161c427425b84ba096c05f4269a35a0a4208cc1130231021e17d8086833b0c9c0ce4259873a0b820cbc32d032d094e3618cee829f12340a740278a22009a007c2ef04d90036006800e84970ef416c411f823e155211ac061046907ee089842282b30204162415582aa12b20a7c47d0c25048e091879081770ca405d815b02b104860908489029e123c2e388fe820b20740fd81051ab502ee49e8e50813f02ec5308253013e345c56389d7131203e6416926501f2202c3cc40bb84a6275c05d8a810172027c56382590d7e0c344c440bb954e02ec534809f158e094c4eb898900f649ca05dc09f158e1afc12989d723762a4413289890fba2a9a04fc25313ae092c1348a6106222a4405d87bb1ad2027a05dc0bb158626241298d1513ad0c464c4824b04d2298405d8ac304a6275c8dd8d1484d3094c4eb826908722a9a134c0bb1586094c4eb82cb1311092e5408aa70176262412989d70172343419d40bb84a6275c4c491cd15221b34125831104d2473454886cd0ac6262412989d70c9e2664223825d157e2a9c05d8fe086234734548825313ae2acc21a831104ba33ea188c269239a0c441be8a7920f2508c67390848623094c4eb8ab3239a2a4412e914684972a0412580b9061b3f845534269954e298412989d708721fbc8e68a9084a70c44186825314c209a45538437239a2b0c1298a61215e2622129c25306232a440268ac70682207c553425386222b0c0268ac71312044c1298a690af61c64553425386222b0c0268ac723762a0432182531312044c5538351886e2d721a0ca9104be2b1a188c04d158e2a9c8e68a9104be207a186c04d158d0c1e1b2800085fb0da400042e586da0002165c26723210a86554823b08761d8c0a342718fd2000417b81f3124e18742608271072e06d43c18b0084e313fc3f389270c6d09262a586bc848b12841384243860e3c2c787839d1db9087e2d282a083db2df412e8a2883672d1410c8b7682830504113899a82832c3c10e8b1c8137026c5c341278ace2c845b989ab0c1e2022086c36b000104160f78d4c81e7127c3c185a081a7037c0b981b2810f0db4013c00b004e141c835803b0056507c47886d515c1009e005803b09a2019428384fd0daa18b4013848f0a8214ec257880501a602c4a06402789fa1b5400a847b0b4a000200fc5bd073e0f2c1bd401d804e0294050800d002a0074057810902ba0d441a5808701e60414881824503fe001400f4105802a0bec20a8d8a810f02bc051863708ae0412013c0150fe2009c14781b50f06058c08686370196413404380b3017e08dc1e183bd17d22c2c21c92b11605043600e82fb1852218c82689271d3a3aac0f68df8810f18dc147801d028204a40588127008a00ac01b80f30726507c0438bb70e6a07dc1724087821a0fb443d401f810e36a400f8e34810f008c2334027803a021c00680a10146452c0138d8b02120224162836c81df1b9420a9102804f0bc41b083a505f6314416091030d9e09842398026810f00543f8801d010e1c9c016939f05e20c449f08791043e4abc16281ab0ad9021e00a87f1010e032c359858506be14dc37c40cb809a17b40594087849218da029c6d5098d007616580ef010e005401b940518a6032c6539103003a02b422d8053048a0f3a029c353259e0bf200ec7f1003a014c38d40cb810e00dc077801501961fc418840cb81de021c28685030596005400980ad08b61adc33e8355029a032c12142cb81de021c00a863711e245c41798d2901460416614893281df021c00a8037099a1d2c27a871b05e6) (ReplayFast.packedGroup 6 0x76c0e281e317d601545fa82650d8207c43a1939083e3005402a8bf50f3e000c9328a3e83c726f436681f10e861e7c0f1820187d24a8a0f8c003147e26f412e939083b700e40018a3f04ba076c5f588431775076e00a81db00aa2fd40018ccf147d015645b851700a9076e5f981db0e862fcc363879f137a000c51f810b08d6079e21c804483c700e45dd41db8d8e000c1428a3e83a30a2c5ca41c5844e2fca0dfc68d0d2616720d5c5af136628a411a8bae834f0e94183419399f628420c7c48b071905b62658770829f12240a1814e826f47f4022411b8b460002064c45f1d99030625982ed09a901563678e7b27b6206445b85c50bd6105433590fc808b01145d4803900a9011602282df05c9011602a800b239a030436a80c9008a0fa431c860b17a1032606080c900a903068e68b830b7e2f5a02acaa100aa030414789b71706044409b86cd026a089443784e502362f644db80031836051a09bc9b702ea1f24a0f851116922f543b0800111a6039208dcaa102ea04d4026814700aa0a3c5c180c1154224a44188225050a2d24807873f1cf61cc41068bd081832ea402a82e5136e0a3c5c180c1004a020407240c180aa0a3c5c189b715420fa40408bd101ca39ec3a38bc30562507c5a4404597b22e0c30d813716ce0994022811a80ab2a845eb805501822ea44db86c502260fcc23687a30e8a05b2060c00105f603020b6d1cd277a2e0a060cbd700aa00043628361179a26dc550817500560bc41818cc9071101560008bd717aa1b0c6098aa1136e0db41b4811301822e0c0b682750cc2082c02a8389083a1cfc3a090e70faa1eb4678844507f503061468193031e03043698bd883271b645c1816d17ae48045d4869b000200447dc8388831f1a6c5c1816d17ae1b1c4db811105121d0c3cf8bd518264d545e687d324020e248738ba8818326dc5508bd5051e2f5c06080e50e4a094c03d8b490f8643443858135067d0306000836d182600044db8bd506d2494c0c78389018244cc892418f97ae19746a2862482ff427c2bf80b3014a0b5a0bdcbc3201e4684521907881231b5c048415fa13a42846558be081c7074400040e1800602ca05fc2fb02bd01f603e800313a901f60bd8ab1130e042c05f809f00fa29fc21a87eb0f324334070407d817e027c0bd8ab10bbe01f455c83e7130e042c06a84350fd633743cd8a8f0efe0ec4874836f06e2502455e40bf82f62ac403e8ab907ca10d4147817e80fb261c085817b156210d40718ac500fa02fc04f8cdd21d22a3a05fc987021605ec558843501c62b1403e860b017e05ec558843502ff2a3c12e913080fb05ec5588987002a0fbc1f88a9b013e501421086e30d9e182c73d8aab151e0fe415d807d0d9a15cc3d940e38d7e05ec5588435130e042c13580e3013e4f6c73d836f057605fc1f78a9b280a2aac03e87b324ca1a4c3cc87ab08dd05fe604877d0881038e0bd8ab10bc209ac21a898702161a443f58da107e208743cd87990c7e19c453b872d219a185c1008af301c505ee0bd8ac5031e09ac0bd8ac5031e1afc0bf418f93aa063c04f817b158a0a2c54785dd044e010c9a78ab905862af20c7c987154a05ec562800313aa063c1478a8e831f1afc13287dc81f310ec07c417f930e1f74552417ba1d22a3c02689d504ba05ec5fb8743009a27544c38aa5003620020bdc2270432027c8c48a7682db2a841158bd682631b2c8d5412f809a285a093c00306e9043e0268180821b062c0df40f59d92126c75f40e98c6e027a05fce7b08420b4a048c6970c71023608580610491015611584ef09220a2434a87da8037006c0268ab50162006e4428943129210e420e801b013e03a40488055011a272202ac01b013e25bc4108055074a0dfc3018d2d04a10246074841d129210e44a1801b1042158c30180750122272402a837f1a5a35da048c0e90ac6180c20e89490872250c4b7801b013e1b1408983f3012211b405f80fb0f360dbc1bf8785253e2742074c41d129219344cc841d129210e44a1801b01ea2724074837f070e34b434483b906564b8c0f240f5887210744a489430036027c16f808d87e602342909020817f4c9c5b692b10b72158c0428603017e104c8bc816d1ac503a6410932700b700dc26640558c9a105c07f9327256216e45b693ed074a061c03a80bf00aa03d40978361031d01561d283c71a420c5200dc8210c9a1b3c2f686af003616e499383c716da4fb425c85e3056e1a5c5e481f08037193435785470bda1b3c4b78385255e03a430483a500b6180c4ea90f5003627344e1808900a903a632686cf0bda4abc304805b05c9039e4bf80bf0c06039c36686c514aa0a3c04f40e7821e107482e40c59efa2dc45d340c186d249e41b640ad82ea01ae30e809e80a30c8c9ec40038516030400183a500a1000e0018051818201ac6238130800701ac0018051015a071437a40ad80d60304623812703550146060806b188e03a40938051035501ae08682e500d60434056826d024e031406080030b6a0d8c0738c7c821b01ac09380c1074a06b2035c127018202b4035817f01ce04320afc0870a4104362698c9324a60432035c0c5260e03a406080b100a2057c03587070b4e013423f848f2256503415c81db0de2135c1d1415f818203a40288131824e06d2028c1a70a720142074c0c10006)) (q (ReplayFast.packedGroup 6 0x214053cb7d16f20fac08e408580ae01ec45d8c7b0016001451e92b5042a04d49bf8747035a1bcc0b581bc8107002c8ac4081962e089c592405780ae267a032c4c10391011e45d801518f601940418059000a31ec0059387000222ec30b896b20f22464080834d068e011c46f91c724b2020448b83451e1e188c15f4083800200540328617001600144b5907912320d341a388df24b202049e2891680cb32ac0a18617210a04a400083130156074a02bc227136500ce002800b0f9d006657b8106802735ac755802102f9001600091cd00320d840199357009a005427885630ab2157c2d5858500262bdc02b83f90d4e18ec1c686490c9a076c118800504aa041c7e340578066156400085ab002600542af80190b0a2bdc1b09357009a02142d484f10ac601944658175205a015a032c0330ab2157c00a86110d4600042d5801906c216a42b1813f24660fda02bced312b235da019c0190b0a004c019835f010603fc00083610b5200543e5815d03aa1d2c037935703fe1c7c1348637008a041c4544033803200041b085a900264d5c769801900020d8429b83210ac2005437c806500ae16ac2c2828d006501968e6801900020d842d4801326ae2edc0018a2b1d51015e29b80010b56004c00a801906c21614190856115ee0d8c18c91cd0df24d5c1a585a9021200fc001841b0822103c068802b11aa05d404f902d014e29743628eb5016613cc0a640198002069c160905f0032168c0d382c10b561a9c032801500ae1564389867f015a11344654057834e000c16083210526309c29b83650026005401b845908aa204438087cc8033015c0d3844d06ca00dc00c87a9264100668e682c126e616ac2d18065002a00642ac8713010a47f406d88cb084a1aa431d86491839036e042804d0b46004c00a817512aa180c1118d6a803316ac8e682c126e6168c0328013002a164c1908c270a6a163c00c817504763b7478b8dff0046036c0f991fc8033309c2c793d1095646d4453868b039e1edc00c91fd1226051202bc05705be004c03293572091015e2d4937300ad036e77484c91db9029e00d82a0806700cc45d405780263b4a019c3091375004e00180570026029c61392fb002600cc0538c2700ae01941b08bc918be3cf408d84bb096e02b401c80db09ce449410985d10249046e01980a706c247340098c27098615bc29b93f101fe23342cb8039234e1ca2053c0a70da200cc03282f10b6d029e02b802d05b9015e0198015059e015c08d852c80af004c01982cf0526019422192330bea07f46b385a30b560b041cd4033a2e6019402b82d50b0a00cc6558617029e41e4053890f030900ce8d08032814f015c16a88ed20f200540ea826f0f524fc202bc013006613848d093cb196214e42c280150a5a0c82019c06513a6004e03280150ac615841d2855b0df205ec009842d1e7a00cc0b48c0f034a00b402b82db091231a40538e1280af000c00a91cd19e64964040815f047e037c7df40338ab60e942b0801509c200cc8d093cb0cda161402b8cf3071625ea02bc31b20f1004e2d585a30ab60e942b080150026138401991a10cda175c2e68cf2802716ac2d1855b074a158400a802d0bae1a8c00984890b9a5102009c17b00ca05a40d2801503520e94157855b0b4615842d5802d0bae072c60785630006004c2f1817e802700b4009894503c2015c11e834f05ae196c9a1837f0f1d05ee00a855b0df247341d285610ac601940bd8175013e000c2fc8426830b161400a85ab0be61994336832082fb3ab475c84c91d5502b60b480ac82c70a9c000415982c60be40ac4163a5da18da0acc7e900ce18da0a8cb7f179602dc648414d829a1f74444414d942227f411081928297347405e4145871e3b2a079c5e91495032e8d48ba68167051c542892104ca2aa2040cc6f0e5d01b64578eaa807f00543d4834b0ddd00266c58003016600ec015917321d2002401f892722be032c290836d20924dd463d8a94807f1a249a4836d03f900261e183c101c60db431b8621209206aa003c133000600540b1828f209a00fc1cc83bd0bda179c11b806d0ada056437c8081004e001c9cf848702960022036c003051e00fc2f68237078a058c826813300da00543c180f3006a136c091891b041a2c0a01fc003051e04cc0368015007e08440798003051e00fc1dd80b3014a4f6c0508013213e058c826813300da005401c8144807f000c05980a50142004c2bf8163209a0a3c09980150bca17ac88e814d149a00fc33f818f27da00145f4403f802a000c036813302c641342bf909f0166004c05080a527b617942f5814d007e0a3c88e8a4d15d205440a985a11d51054600a800300da04cc0b1904d0afe427c0598013014202949ed85e50bd6053401f8ae9051e447452682070d9e294c01c841501de063438284ce807f44742f586cf0bca061c0a88f4d147615043258175118e05a43c180e7007d05160a98237286e503435682111b0a06340c28187028a05f2108d40d0df2340a0c6cae915e20632106c015030608f2105c40306d907c62bd807b07fd079e73b8e71073a39d20f1c04d08a1076e19280a50521074600a86e108e9071632b910280ab015414781c480ab2fcc0e883730bee015403e82291d79074687481c5800628fc0f38b9500aa0c1403e405583a2000c51f89bd002a) (ReplayFast.packedGroup 6 0x14172414f810605a20a6c005074a0b920a2c2071c41030600284a4801b0d8400640b780362a12006c585001a001421f80b70d06030405640b7801a45c4056400d839a1b440018585001a051405b93df00dd05160018459028a115205bc585001a07343688003000a1f840a3814d0db202dc765414d80061cbc17a814581d20c3c24e40b780060a7a00ac015016d050e00a8d528033005400c4091802a02420a0c0150389016e00a805a827f005420a40ef802a03ba09dc01506ed04e600a84a8826b00543f64133802a2bfa095c01507b104a600a8418824b0054441411f802a247a087c0151a51041e00a876e81f7005437540f5802a19f2075c0150cd503a600a85e281bf005424240b78daa1c0a055d3ed096e00142b540a58022003c76940838e2202ac1458003002a0294125892722be00d404180df1456060c47a8ed305ae0422055c7110516000c00a80a522be00d404180ab1406193c43282c70482048c09340ab924e02aa052c46102ea029430e80e8815723d4769800f06d902962768003051600d404181670c6e1874507865d0156054c05280b71d6a3af475582a91d7102de0f681f91dc64ee478f40a583e60292055c7a907a60522052c97503f2302a041c2071d7e07cc6b680211d923aa42308e55002a00ec0a981671d9a109c265824503b203d43f68d1080cb0ef402bc0a501c1011e002938707f9010e1128227013d00ce00284c68023002c0198005256a4e1c08f806504fe011c00a80110cc2107402186d10346424c2578107097e167a021c065023e09fc023800b214e1d0c3cf8661000a4ad4021838f0b86477451580ab199e0542021c11f00ca09fc0238661083a07cc0c4403380ca09fc0758033008628ac0874043800a03ac041869b0066047c032827f008e010c5e580110cc202dc1f8841d07c60f845df818903960e0c7a44043823e019413f8047008620bc5d74043800a03ac04186990d72047c032827f008e010c08882890e7e1cc402b807701f641cc09d8135252e20bc5a1405780ca001407580830d72047c13f80472329010e32e85dd0086015c9a786a1135d043e48b824f23bd03ae08f806504fe011c754806504fe03ac0018a2a81d700140878065025600140998e8b023e019413f804702721cf43918133024a01640b583b30532068409f807501d604a209fc11f00ca09fc02381390e861bdc02c811123ea0a641d9811f00ca09fc023807516421984075849282730a0c1408111136504ce0928059023e01944c68af518922b22095c27f271e0134571412580ca09fc0928499024a0354032800502662ba44c68111023e09fc0238af519b61cec8688ac900f6002c0a985931d9a04e42518d6d02561c3c36f84f7283613140e04139800a164c6f88e2b040e35440cb8e20824b00140998ae900ca09fc5718df70016019413f8ae31d9a054c2c984a31ada04ac38781250dbe41c409c413380ca09fc00581530b2604cc5718ecd1bee128c6b68125188a11c409cc593049903ae002899901d6242a099c0d500ca09fc026938f1bee019413f938f0fee054c6b68125033a3b0a092c0051d9d019609291cd0272047c46c800b000a4e1c95a80650bee1e1c78a4065808e267c08988d916fa31945bc8b7f0d76001409f8133271e28ac94193230f622c5c03d891d00b22dcc98e8065036904ce5be81330c8247745bd413f883a331c62c4139823e04948e688d916fe2df44cf8047001600145a983ed0c861a440898b77270e1bfc6328a1116f21ec462c8133a21e47c2094c9ab131a153c4da4125800a002c342411fa842002c08ec00525690456010816c819f00141ea40cd9506252c58391de8083001400592b5032a003c8e68003002a010411c80cd022a09c47698916819b0054002800b256a06540208239060e003c01a800308b2115437385e2801f47340018005263e040418380cd023a033c8d0800f032a494c1a3811f14ea0c7c018411f801e0404001811f16723ad208fc307068e040400288a31d6a079402c899711fa050208ec00b000a237a067c307000a033c1a38194819f00d40018015019e116422a870123ba1a8c8e340cf860e0b44066800b02024c7c08d8015000a033c26082b50e961c6c08e816502d1047615a84c1239a002c00292b5252233d413d8ad6819f040401a91cd0006033c0a3800b023a005400293871d6e106417a411d801600540028047270e10641c78edd1e1e0b9c78b40cf800a07cc3ef40cd800a4c7c005833311be000c18380ad068e0cdc0b08015069e23b4137811b239a3cfc03a8109019e033458584550b2e086c10387de823707cc0028783023e473408e811b0316000c0998637008e03248e6811d0236062c00287e3190e080c449818b027209440cf8614823f13040f9811e823b04740c58793023f00143c1411d8016062c41a4013976e004a08dc00503e6245208ac3070b0a00140ca8015006a07cc01f835f0fbe1d2c15a4101804e0014029402595d626440128acc81ff4cdc43f40db800a06c2059d235023d02b600285b2814f00140ca4085800a15b2040c061244d015e4d989b5135a097c08a83f1086618a2023c8bb000a31ec02380810016492c8ac404780ae16bc023807b010a029c08887f920ae15c43ce8003015728a451383eb042d029e2d780a6810b015c03d85af008e))) (q (q (ReplayFast.packedGroup 6 0xbdc00181f30b26007401286d10276011c5a68012804b051c1ed8025155208ac5f34025828e198466783dd08ee2f3a00cc0190022009c2ab81f3000a06bc016802905ee00940f9800500664d7c00e898f08ee2be2019c025000600b401482f70066031c060804f02ea030436c800b236a00ac26f8287021100a6012800b005247342d0403383e6002c52b80e700d900b606380ac804f009c014c55703e6036a013c00b02590096012818b03e6002c0028068804b155c00cc00d0023000c005803b0056001400881750032014c03540198022002c01d802b22e6249c0ba91cd001600cc3688ed301990046005803b239a020c1b181f3000a009c3f48011040a160c183804b2716006410f8b4d081614fa008c1f3004e112c3f4800b0076362c014836322e6001418385850096043c18c8109006a103c1e3802c8017000c00882df0016010403a400f87b6051a005c039001e002c052400f814e003c17b800b029e0c1c15a813d024645e2007c00b001e00e4052400f80160474045803900de4734005811d001e046c07f8025124e1872037c005015606d2008c039002100661628018807f386c1a18cca80330bec01882a300be01dc0378087017e21e42c985a50b5a0c1c19c8d6b26be3aec11780451d5e00fc1a3844b0962006475a403f806200fc75e406f85f60d8c001806e80ef07cc6fa80bf239a000c2c9805f10f20e6401882a3004601dc9af8ebb0aa6197424f407780be06d2018ceab09da00c40004049836e08b408f4031809203cc3f481690fd20bdc493863701e63ad498281f3180200c2033ce671c2e055c7bb403184c60f7c018902d074e0cbc1a1404980be3aea01fc3ab1d6900d62068779062e0422016c2910a7e011200ec9a1022600d45c486c9005a0b9401c8143003a1ea41818cf9170243bc58c8c771a460d6a01ac9a1022600d45c2803f006e003401c800117022a147dc82f1216a185c1ef865119921bcc59d810721a201fc390826d163100fe5b9811b02022b945c5800100820fcc9cf8eb512d6088a01ac9a1006a2dcc08d810107d22b945c58eb50082088c6c58aaf023201ec58c40358006051c4d08113001a2e0485a85710f3a00d4057804507ca346201ac003028e2684089800d170242d42b8879d24ca2e34368800105f6050c3d480e11342044c02f8c4d17a62e2c0248752803b000c0a38a8513422e2407186c905ca00dc016801d170a2f7c1f291030c6e011400383c318a60a7c092809a805b000c0a3845b015e01dc02284350ed100760718b8902861ea400e8b8b27b6019431b401d9342044c27786fb03e22e046ab8b18802b4d4467c86951ae50026003805f114a19243259385025603ec17240078bca17ac00380c301c6329a003c0070bda1b3c0e8813f072203ec0044007800e02742f285ed116e4b3c88f8242800f17942f58015000e000400e82fb194d00762f586750d9e0fe412b860b000e00042f285ed009a0bc417e8451223e214a003c001016a19d433f809d0d9e019c1b380f507f211d43058ecd005a0324041803502a6186c03280070e1a00fc0c584b5003a246c0f383d102da0512064c0b50002019c33a836701ea11d414786cf07f218243e39125019100b60a6802d099d032675480c902ea24aa05ac5e50bd602d406180eb05f902d605a86cf0519037e33f8180816b17ac33a86cf07f2182c3e3809d009a02d412d824704ba054450489fb0432037a05ac5ed0cea013404e86cf0f8e17ac003815107f218242f281df0c1628640ac911f01de02d406fc3e51d6902d60fb81eb1c1e382c1ce8e0c813b17ac2f6804d0d9e0a3c06f80b5013a039450b8b5704ce0544078409d8222037c36780b507f217b414784750f8e1794026860b02063ad430d8129223e427c0ac8f231eb6053404e8f5519520bc47ac410382b2040a0a6c2df0299040e0818039006a06cc0a6c4d9099d044606f86cf00be1a1a077c0ab20d50396077815104b502d602f80df0d9e02d420e8686816b17b414785e50bd602d4061805501ca04444078462822317b42f285eb0186015405a80e5051e01340a68979142e044436590f108d505362f6828f0bca17ac05a80c300aa039412e814d134505463e383f90d6205e412b414da1e2200a00ac0c303a20052085cb5701df091c12e8a0681bf053407785eb01be1a8c36786390a060022077c5ed01dd00560028014801f00e4007408182160202045c7e9266d013e027808a829b00142bb413b800a1f3a09bc3952185034e06982368253028c202412189020482077c6a501dd03ce9b98164818f0bec00040ab8072020a042c2ff080101c619e8cfc80bf054401c814d010a053469c800500be03cc25b804d21d219fc8d38071112201d40cc85a1077a3adc05583a080e30014608405f82a20534002800104164dcc02f824307522f6c3958037026a04a202fc07102a200140009373029a033c10580c7026e054c49c82fb0c3a26fc5208b0501f2017c6b78d771af235ec6bf8439055104de06791a705f618dc30e89bf14822c1404f805f244635ac0ad8d7a818f053400082c102a200143958137198219e409d8153075a00dc178817504c2031a09dc14d000a054461e805500e200e44c28a8914b604c44e74137829a00140a8800126e60b04067820b05f6329c09d8537026d01c60a6807082a3) (ReplayFast.packedGroup 6 0x190402789810226007c2a585dd0179008e00e8a93009e26048b0879d0f5a008c014881b14ca1eec6124027804e008c06a81c6804f017c014802f02ed008e014805f009e26040898177005e29ec013802900be05dc011802f80522604027817314ca02dc407402980362952013c04d1526190c1a8801c804729ec02789810d92271c05c8fe10039007e00f800f013d007e5418981013e0024549804f0226007c73d93db05760dbc0fd8a8d06fe2a241f78d090f361d7c01182e8803f2a0c4c0809f009e1b2454583e90402346c038879b150e01ec3c28a65003e0aec8d0941f0eb5008e4c080091526013c9ed836f03f62a341bf8a89054a0072010c5270c821914846401f80524a0200cc0190391004e0138082802300445d389a7005a004c50f801f163a148c00e401f80222e9c4d3802d0026287c07c8aeb003a02343dd8b5e802700445d382b3005a017c00e80cb086e1ff43cc879d0ece1eac3d6881b163a004c22490270052008400f8059066a0bfc04a8c77233e0b345af8133075e2baa00fc013089200b400e89a700222e9c15987fd0f3a1eb440d8b1d0f321eac21b80cb00be37740318aeb0f762d7c06292cc802700b400e89a700222e9c15987fd0f3a1eb440d8b1d0f321eac3b3843701961b2402f8b9700262e4400f802305fe415469e8aeb0f762d7c32182ab017a17541d5866708123baa011c5910112007402f8c7706b6011c01488a305920a5a00fc02d003a00445d382b30ffa1e743d6881b163a2e5c0098b910f321d9c21b80cb00be0164699833516fa0bfc63b82c9173a0f940769036802700b400e8011174e0acc3fe879d0f5a032c364859a8023269c016801d009a287c2038439163a0044068922105962baa008c02d0d92269c5af91db09f100060348031004e017c16f8039006e006c0008e1d180e315c3a4877b00263e5c0fa8f2f024e0f4c02d8053007a11747bc80111d2a36340aa853102e201240b7401385be01a4018805f004e000470e8c070e921d540328f850026016c02983c31ef23a5427d8f8e8027017c00082df004e00c40348e1d00ca3e1460387490eee006c62b80031d6a0dd42bf8f2f022e4b4c7b983c905e617440aa4001804e37d40188003006e01a41518eb5004e017c16f8023180e1d3c3c5800101d2016c029845d19be06449b58ccb055a004c00f80110c6e00bc1fa83c9007e0f1c4359261038500fe32e83b708aa472c538402f89de138a00fc069006e0004074845d00620a8c02f805b19be008c013805303224dac00982df199600f460387490eee1d543bd8003007201941e18011028e00bc090801f021204e41bc811f036e2dbc7478e931d1a0264748401f8cba02bc01c854d003e31a2017c03f00ce10bc028401f800600dc074845d00620a8c02f805b19be051c00880530b9615140488ccf0039000616f805f004e00c40348003024e03842bf80a1003e07cc0228001002200ba000cc070e9a1ee42fb865d0002447487488791882042c7ab402f807200c4151805f05be186c8a5842b005e0152022c06900620a8c0368044803f038404b812700ae07cc16f80690062301c3a487771d6a009c08280d9003e3e1c753825925a63dd41e482f30ba202ea00fc2df00d200c460387490eee3ad40fa8f290b7a007c1bd8f2507920bcc2e8830a80d300c41518eb5073201a402b80d680d300c475a839d00ca3aca02ac1751d72394c9af81151ad5009e7a588ad004e049c0a44027804e014e01b8122804f07cc02f81b08037006c086818b019e009c00dc18b015604b2007c009001e014c00d8aa880a7003c549800313b2013c4c5813114c61b2436d846b23be29748788139028249b4535400f8006014c00789c680a70f6c93289810f3a15c4674801c801f000c007804f001b017c003c54b001900060038000800b001402a404f800a01f2025c00503d1011e00282ea808300140dd403b800a2e3a01ac005134900ce0028a1c805b00145d1402b800a2e6a014c00506d9002e0028ba4800f00141b6800b009a001c33f802b00ea00443c18175005100ae005804d01bd00a601c80e680170134971800b0cfe4da2005c0290cf64c74223800a800f00a40dc8007088e00141b4834706da342c01c8ad8800f19ec01481b90cfe001c97680b303c604dc015802d041e00ca016c0290cf6001c97681e3026e00ac059867f005a00ce0c0875c805b00141b48347005219d4003867b11860efa015c0070cf602cc33a867f083a34c474581ad21d201d4526853d197500a6002834906d1009e02f8782804b00141724021800a0da2009c4a721121f02006cebb001a380c0fb8ece801b020c0f98ebb09da0034009802b02c2457c1eb8f2103de3a94051812d168e077410480fd0639004e78980051cba13b40f98d7d1dc2008475d8025048a004a012c4ed1dc20e741d58f0d04963c82006c1f31afa13b477080211d76020c16f82fb1e263c7431180251cba05d40b682450392003429f402589da020c17d8f1d1d763c4c31182f11dda07cc6be8ee100420b7c01581611992457c79083ab01ba1d3c3c581ef220a3a947868127076e04d44354019800a058a009c0e31e39004600280e2801b0eac1ce8f2124563c32005c5c1016600249da4005800200640f9800500220bdc0e4800b0022000417d811d275600dc8e6800d05e2)) (q (ReplayFast.packedGroup 4 0x13ac27490230aea017401782ff068e0cc480287a1052a1b742ec8b68802f003400a80030066120c4fa4015802a003600e89a9001a00d200ac041004d00460118019004a005400889a705662e5c5d0841f22c21e5c877876b0f1a2c7400b801b173a45041b883e516be03dc15d80211722022463b86b505fe305450f4021883e0f348b0401b934e49e44b58b4b1721005e00f8023004a005400c8b9705661b244d380111742107c8b090ef163a00c427484eb0f3a1eb43cb876b0f361e14486890900362cfc1398017173a00dc5c885790cbe0c0415d83e30b36008414e40378022006401290e708521a6c0544031934e00445d0841f22c21e743d687970f1a1e6c3c28549037e2e440448031167e00dc5ce801787ca005a01bd0e70852066c1b78084806300445d09279173a45040eb8b5f0d6a287a00ac0230032007c277801513460fc401880730f361f5413c83f109de1b2434a82290c5500c62198435135201344b94015803a006400a843110e210e409740158046007c27791810062018411481130046007c2778019002a0fc4097804a80631e9c011402f86b60bc463b4019804a007402f81f300b60062016cd3b132500a62cc854b135235045104027846a0072011c025005a007c1148000803f02dc01389c7009a00745498023151a) (ReplayFast.packedGroup 3 0x941458005000200e40018225001d001600080390086000e009800d0226002402080150022000c005800508660f94012802b280a00ec1e6846a8007007400680130226002400a801100be291c872879d0ae2000c0038a21173202041f28b93004a50145cf4013801a0074004805f0162044c0208a4908d61e742b8801319d2024c0478033144201ec02c802d0a961c64069869322cd0036004800c802b0054004c00900210056006801f002a005c012800305be0104181811300be00cc50a8a21107233f4038879d00f200745e287ad0052152c38c87a70296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28055 : (runProg 6 (evenMask 217) (s28055,get4 s28055 0) p28055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h40 h48 h68 h72 h74 h76 h88 h90 h94 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u75 := (R u76 (R u74 (R u68 Z593 68) 74) 76)
  have u80 := (R u76 (R u74 (R u68 Z602 68) 74) 76)
  have u92 := (R u76 (R u74 (R u68 Z605 68) 74) 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4004 u72 72),Z7786,(R u1 Z3 1)⟩,⟨(R u26 (R Z1313 u10 10) 26),Z5127,(R u26 (R Z1313 u10 10) 26),(R u26 (R Z1313 u10 10) 26)⟩,⟨(R Z2316 u47 47),Z6036,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3024 63),(R (R Z7212 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4272,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1627 u24 24),Z5256,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2527 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,Z7396,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z749 79),Z4532,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R Z5388 u102 102),Z1873,Z1873⟩,⟨Z2680,Z6568,Z2680,Z2680⟩,⟨Z3455,(R (R (R Z7548 u24 24) u40 40) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z1070,(R Z4773 u72 72),Z1070,Z1070⟩,⟨Z2112,(R Z5717 u102 102),Z2112,Z2112⟩,⟨(R u127 Z2834 127),(R Z6959 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,(R (R Z7673 u92 92) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4122,(R (R Z7824 u40 40) u108 108),(R u1 Z42 1)⟩,⟨Z1401,Z5147,Z1401,Z1401⟩,⟨(R u48 Z2350 48),(R Z6186 u92 92),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3087,(R Z7238 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4326,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5278 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6402 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4584,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,(R Z5464 u102 102),Z1931,Z1931⟩,⟨Z2698,Z6624,Z2698,Z2698⟩,⟨Z3525,(R (R Z7566 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R Z1100 u24 24),(R (R Z4850 u72 72) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2141,Z5745,Z2141,Z2141⟩,⟨Z2886,Z6993,Z2886,Z2886⟩,⟨Z3763,(R Z7693 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4154 u102 102),Z7849,(R u1 Z201 1)⟩,⟨(R Z1496 u94 94),Z5176,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2367,(R Z6252 u94 94),Z2367,Z2367⟩,⟨(R u63 Z3127 63),Z7264,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4428,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,Z5306,Z1783,Z1783⟩,⟨(R u113 Z2577 113),Z6446,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z951,Z4632,Z951,Z951⟩,⟨(R (R Z1999 u40 40) u47 47),Z5607,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2744 113),Z6690,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R Z7612 u40 40),Z3617,Z3617⟩⟩,⟨⟨(R Z1154 u24 24),Z5057,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u74 Z2180 74),Z5774,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u113 Z2940 113),Z7012,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,(R (R Z7717 u40 40) u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z262,Z4224,Z262,Z262⟩,⟨Z1514,Z5206,Z1514,Z1514⟩,⟨(R u48 Z2466 48),Z6320,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3191,(R Z7321 u94 94),Z3191,Z3191⟩⟩,⟨⟨Z695,(R Z4480 u102 102),Z695,Z695⟩,⟨Z1820,Z5362,Z1820,Z1820⟩,⟨(R u113 Z2636 113),(R Z6496 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,(R (R Z7529 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u68 Z999 68),Z4708,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2062,Z5662,Z2062,Z2062⟩,⟨Z2792,Z6929,Z2792,Z2792⟩,⟨Z3661,(R (R Z7640 u92 92) u94 94),Z3661,Z3661⟩⟩,⟨⟨(R Z1282 u90 90),Z5077,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5809 u102 102),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u26 Z2984 26),(R Z7176 u92 92),(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3875,Z7744,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4014 u72 72) u102 102),(R Z7797 u40 40),(R u1 Z18 1)⟩,⟨Z1356,Z5132,Z1356,Z1356⟩,⟨Z2326,Z6068,Z2326,Z2326⟩,⟨(R u127 Z3049 127),(R Z7216 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4280 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1631 u24 24),Z5261,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2531 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3228 u94 94),(R (R (R Z7406 u24 24) u88 88) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z4545,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z1896,Z5406,Z1896,Z1896⟩,⟨Z2685,(R Z6584 u108 108),Z2685,Z2685⟩,⟨Z3462,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z1075,(R Z4782 u72 72),Z1075,Z1075⟩,⟨Z2121,(R Z5722 u102 102),Z2121,Z2121⟩,⟨(R u127 Z2846 127),(R Z6978 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3725,(R (R Z7678 u92 92) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4127,(R Z7831 u40 40),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u26 Z1409 26),Z5155,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2355,Z6196,Z2355,Z2355⟩,⟨Z3094,(R Z7245 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),(R Z4336 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1733,(R Z5284 u102 102),Z1733,Z1733⟩,⟨(R u49 Z2548 49),Z6410,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3256 127),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4594 u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1941,(R Z5474 u102 102),Z1941,Z1941⟩,⟨(R u49 Z2706 49),(R Z6640 u40 40),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3563,(R Z7572 u92 92),Z3563,Z3563⟩⟩,⟨⟨Z1121,(R Z4858 u72 72),Z1121,Z1121⟩,⟨Z2148,(R Z5754 u102 102),Z2148,Z2148⟩,⟨Z2897,Z6997,Z2897,Z2897⟩,⟨Z3769,(R Z7697 u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1502,Z5186,Z1502,Z1502⟩,⟨Z2381,Z6280,Z2381,Z2381⟩,⟨(R u127 Z3151 127),(R Z7284 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4440,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,Z5317,Z1796,Z1796⟩,⟨(R u49 Z2597 49),(R Z6454 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R (R Z7517 u24 24) u88 88) u94 94) u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z964,Z4648,Z964,Z964⟩,⟨Z2006,(R Z5618 u102 102),Z2006,Z2006⟩,⟨Z2755,Z6901,Z2755,Z2755⟩,⟨Z3632,(R Z7617 u40 40),Z3632,Z3632⟩⟩,⟨⟨Z1174,Z5063,Z1174,Z1174⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨(R u113 Z2952 113),(R Z7018 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,(R (R Z7724 u94 94) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z272,Z4234,Z272,Z272⟩,⟨(R u26 Z1518 26),Z5220,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6344,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3197,(R Z7337 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u74 Z704 74),Z4492,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1840 u4 4) u40 40),Z5368,(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2654,(R Z6504 u94 94),Z2654,Z2654⟩,⟨Z3335,(R (R Z7535 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z4728,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5678 u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2801,Z6936,Z2801,Z2801⟩,⟨Z3675,(R (R Z7645 u40 40) u92 92),Z3675,Z3675⟩⟩,⟨⟨Z1287,Z5081,Z1287,Z1287⟩,⟨(R u48 Z2247 48),Z5826,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2997,Z7186,Z2997,Z2997⟩,⟨Z3881,(R Z7752 u40 40),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u72 72),Z7805,(R u65 Z27 65)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5138,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2341,Z6096,Z2341,Z2341⟩,⟨(R u127 Z3057 127),Z7223,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4290,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3237 63),(R Z7428 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4550,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1913,Z5436,Z1913,Z1913⟩,⟨Z2690,Z6596,Z2690,Z2690⟩,⟨Z3491,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z1083,(R Z4797 u72 72),Z1083,Z1083⟩,⟨Z2131,Z5730,Z2131,Z2131⟩,⟨(R u127 Z2852 127),(R Z6982 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3738,(R Z7684 u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,Z7839,(R u65 Z127 65)⟩,⟨Z1464,(R Z5159 u102 102),Z1464,Z1464⟩,⟨(R u48 Z2359 48),(R Z6216 u108 108),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3118 u108 108),Z7251,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4352,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,⟨Z1737,Z5295,Z1737,Z1737⟩,⟨(R u113 Z2569 113),Z6420,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3260 127),(R (R (R (R Z7505 u24 24) u40 40) u88 88) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z4610 u102 102),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R Z1945 u40 40),Z5491,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2719 49),(R Z6656 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R Z7577 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z4863 u72 72),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2159 u10 10),(R Z5760 u102 102),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2907 u88 88),Z7001,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3794,(R Z7703 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4180,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1506 26),Z5195,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6296 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3162 127),Z7291,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4452,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z5341,Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R (R Z6466 u40 40) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z969,Z4668,Z969,Z969⟩,⟨Z2013,Z5645,Z2013,Z2013⟩,⟨Z2776,(R Z6906 u94 94),Z2776,Z2776⟩,⟨Z3639,Z7629,Z3639,Z3639⟩⟩,⟨⟨(R Z1180 u88 88),Z5067,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,(R Z5796 u102 102),Z2198,Z2198⟩,⟨(R u113 Z2958 113),Z7025,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3847,(R Z7729 u94 94),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z4250,(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5238 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,(R Z7343 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),Z4510,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u68 Z1851 68),Z5375,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6536,Z2666,Z2666⟩,⟨Z3380,(R (R Z7540 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z1048,(R Z4752 u72 72),Z1048,Z1048⟩,⟨Z2084,Z5707,Z2084,Z2084⟩,⟨(R Z2805 u102 102),(R (R Z6950 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3684,(R Z7651 u92 92),Z3684,Z3684⟩⟩,⟨⟨(R u26 Z1293 26),Z5086,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u48 Z2254 48),Z5846,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3008,(R Z7191 u94 94),Z3008,Z3008⟩,⟨(R Z3978 u72 72),Z7758,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4040 u72 72),(R Z7810 u108 108),(R u65 Z31 65)⟩,⟨(R u26 Z1395 26),Z5142,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2345,(R (R Z6178 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3068,(R (R Z7231 u40 40) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z421 1),Z4306,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5271,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3248 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4564,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5455 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2694,Z6608,Z2694,Z2694⟩,⟨Z3505,(R (R Z7562 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1093,(R Z4828 u72 72),Z1093,Z1093⟩,⟨Z2136,Z5737,Z2136,Z2136⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6987 u94 94) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3759,(R Z7688 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z4145,(R Z7845 u108 108),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1490,(R Z5164 u102 102),Z1490,Z1490⟩,⟨(R u48 Z2363 48),Z6232,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R (R Z3122 u92 92) u108 108),Z7257,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4366,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1763 u66 66) u102 102),Z5300,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u113 Z2573 113),Z6434,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3264,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z941,(R Z4620 u102 102),Z941,Z941⟩,⟨Z1977,Z5598,Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z6672,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7598 u40 40),Z3613,Z3613⟩⟩,⟨⟨Z1141,(R (R Z4874 u72 72) u102 102),Z1141,Z1141⟩,⟨Z2170,Z5769,Z2170,Z2170⟩,⟨(R Z2911 u88 88),Z7008,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3813,(R Z7708 u94 94),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z247,Z4190,Z247,Z247⟩,⟨Z1510,Z5200,Z1510,Z1510⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6304 u92 92),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3166 127),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z691,Z4470,Z691,Z691⟩,⟨Z1814,Z5352,Z1814,Z1814⟩,⟨(R u113 Z2632 113),(R Z6480 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z979,Z4688,Z979,Z979⟩,⟨Z2025,Z5657,Z2025,Z2025⟩,⟨Z2781,Z6914,Z2781,Z2781⟩,⟨Z3647,(R (R (R Z7636 u40 40) u92 92) u94 94),Z3647,Z3647⟩⟩,⟨⟨(R u26 Z1239 26),Z5072,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2214 u47 47),(R Z5801 u102 102),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2971,(R Z7030 u108 108),Z2971,Z2971⟩,⟨Z3863,Z7740,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4264,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5245,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2521 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3214,(R Z7350 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),(R Z4520 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u68 Z1860 68),(R Z5382 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,(R Z6552 u108 108),Z2671,Z2671⟩,⟨Z3399,(R (R Z7544 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z1058,(R Z4761 u72 72),Z1058,Z1058⟩,⟨Z2105,Z5711,Z2105,Z2105⟩,⟨(R u63 Z2814 63),(R (R Z6955 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R Z7665 u92 92),Z3699,Z3699⟩⟩,⟨⟨(R u26 Z1301 26),Z5095,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2300,Z5855,Z2300,Z2300⟩,⟨(R Z3015 u90 90),(R (R Z7205 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨(R Z3990 u72 72),Z7764,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4006 u72 72),(R Z7787 u108 108),(R u1 Z5 1)⟩,⟨Z1341,Z5128,Z1341,Z1341⟩,⟨(R Z2317 u47 47),(R (R Z6046 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3025 63),(R (R Z7213 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4274,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1628 u24 24),Z5258,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2528 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3225 u94 94),(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4536,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z5389 u102 102),Z1885,Z1885⟩,⟨Z2681,Z6570,Z2681,Z2681⟩,⟨Z3456,(R (R (R Z7549 u24 24) u40 40) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z1071,(R (R Z4775 u72 72) u102 102),Z1071,Z1071⟩,⟨Z2113,(R Z5718 u102 102),Z2113,Z2113⟩,⟨(R u127 Z2837 127),(R Z6960 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3718,(R Z7674 u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R (R Z7825 u40 40) u108 108),(R u1 Z45 1)⟩,⟨Z1403,(R Z5148 u102 102),Z1403,Z1403⟩,⟨(R u48 Z2351 48),(R Z6190 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3091,(R (R Z7241 u40 40) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4328,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1712,(R Z5280 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R Z6404 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3253 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4588,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,Z5466,Z1932,Z1932⟩,⟨Z2699,Z6628,Z2699,Z2699⟩,⟨Z3528,(R (R Z7567 u92 92) u94 94),Z3528,Z3528⟩⟩,⟨⟨Z1108,(R Z4852 u72 72),Z1108,Z1108⟩,⟨Z2142,Z5750,Z2142,Z2142⟩,⟨Z2888,(R Z6994 u40 40),Z2888,Z2888⟩,⟨Z3764,(R Z7694 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4156 u102 102),Z7851,(R u1 Z213 1)⟩,⟨(R Z1497 u94 94),Z5177,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2368,Z6256,Z2368,Z2368⟩,⟨(R u63 Z3128 63),Z7266,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4432,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1786,Z5310,Z1786,Z1786⟩,⟨Z2594,Z6448,Z2594,Z2594⟩,⟨(R u63 Z3269 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z952,Z4638,Z952,Z952⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5608 u102 102),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2745 113),Z6696,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R (R Z7613 u40 40) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z1167,Z5058,Z1167,Z1167⟩,⟨(R u74 Z2181 74),Z5777,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u113 Z2943 113),Z7014,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3826,(R (R Z7718 u94 94) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z263,Z4228,Z263,Z263⟩,⟨Z1515,Z5207,Z1515,Z1515⟩,⟨(R u48 Z2467 48),Z6328,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3194,(R (R Z7332 u92 92) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R Z696 u10 10),Z4482,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1821,Z5363,Z1821,Z1821⟩,⟨Z2645,(R Z6497 u94 94),Z2645,Z2645⟩,⟨Z3325,(R (R Z7530 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1000,Z4722,Z1000,Z1000⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5663 u102 102),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2794,(R (R Z6932 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3666,(R (R Z7642 u92 92) u94 94),Z3666,Z3666⟩⟩,⟨⟨(R Z1283 u90 90),Z5078,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z5810 u102 102),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2986,(R Z7177 u94 94),Z2986,Z2986⟩,⟨Z3878,Z7746,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4016 u72 72) u102 102),(R Z7799 u40 40),(R u65 Z24 65)⟩,⟨Z1364,Z5135,Z1364,Z1364⟩,⟨Z2329,(R Z6076 u40 40),Z2329,Z2329⟩,⟨(R u127 Z3050 127),Z7217,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4284,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R (R (R Z1653 u80 80) u88 88) u92 92) u94 94),Z5262,(R (R (R (R Z1653 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1653 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3229 u94 94),(R (R Z7409 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),Z4546,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z5411,Z1897,Z1897⟩,⟨Z2686,Z6586,Z2686,Z2686⟩,⟨Z3465,(R (R Z7553 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1076,(R Z4783 u72 72),Z1076,Z1076⟩,⟨Z2125,(R Z5723 u102 102),Z2125,Z2125⟩,⟨(R u127 Z2847 127),(R Z6979 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3729,(R (R Z7681 u92 92) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4128,(R Z7833 u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1412,Z5156,Z1412,Z1412⟩,⟨Z2356,Z6200,Z2356,Z2356⟩,⟨Z3096,(R Z7246 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),Z4342,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1734,Z5289,Z1734,Z1734⟩,⟨(R u49 Z2549 49),Z6412,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z887,(R Z4596 u102 102),Z887,Z887⟩,⟨Z1942,Z5481,Z1942,Z1942⟩,⟨(R u49 Z2707 49),(R Z6642 u40 40),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3564,(R Z7574 u92 92),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R (R Z4859 u72 72) u102 102),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2150,(R Z5755 u102 102),Z2150,Z2150⟩,⟨Z2899,Z6998,Z2899,Z2899⟩,⟨Z3773,(R (R Z7700 u94 94) u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4168,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1503,Z5190,Z1503,Z1503⟩,⟨Z2384,Z6288,Z2384,Z2384⟩,⟨(R u127 Z3152 127),Z7287,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4444,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,Z5320,Z1797,Z1797⟩,⟨(R u49 Z2598 49),(R Z6456 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z965,Z4652,Z965,Z965⟩,⟨Z2007,(R Z5620 u102 102),Z2007,Z2007⟩,⟨Z2767,(R (R Z6903 u24 24) u88 88),Z2767,Z2767⟩,⟨Z3633,Z7619,Z3633,Z3633⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5064 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,Z5788,Z2191,Z2191⟩,⟨(R u113 Z2953 113),(R Z7019 u40 40),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3831,(R (R Z7725 u94 94) u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z281,Z4242,Z281,Z281⟩,⟨(R u26 Z1519 26),Z5221,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6348,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3198,(R Z7339 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z706,Z4502,Z706,Z706⟩,⟨Z1845,Z5371,Z1845,Z1845⟩,⟨Z2660,(R Z6512 u94 94),Z2660,Z2660⟩,⟨Z3341,(R (R Z7536 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z1023,Z4731,Z1023,Z1023⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z5679 u102 102),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R Z2802 u102 102),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3680,(R Z7646 u92 92),Z3680,Z3680⟩⟩,⟨⟨(R u26 Z1289 26),Z5082,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u48 Z2248 48),Z5840,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3002,Z7187,Z3002,Z3002⟩,⟨Z3885,(R Z7754 u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4030 u72 72),Z7806,(R u65 Z28 65)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5139 u102 102),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨(R u127 Z3061 127),Z7226,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4292,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5267,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3238 63),(R Z7430 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4552,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1918 u102 102),Z5441,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2691,Z6598,Z2691,Z2691⟩,⟨Z3495,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1084,(R Z4802 u72 72),Z1084,Z1084⟩,⟨Z2133,Z5731,Z2133,Z2133⟩,⟨Z2859,(R Z6983 u94 94),Z2859,Z2859⟩,⟨Z3746,(R Z7685 u92 92),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,Z7842,(R u65 Z130 65)⟩,⟨Z1465,(R Z5160 u102 102),Z1465,Z1465⟩,⟨(R u48 Z2360 48),Z6220,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3119 u92 92),(R Z7252 u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),Z4358,(R (R u74 (R Z510 u66 66) 74) u90 90),(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,⟨(R Z1759 u102 102),Z5296,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2570 113),(R Z6422 u40 40),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z4612 u102 102),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R Z1946 u40 40),Z5492,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2727 113),Z6660,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R (R Z7581 u40 40) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R Z1127 u94 94),(R Z4866 u72 72),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2162 u10 10),Z5766,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2908 u88 88),(R Z7002 u40 40),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3797,(R Z7704 u94 94),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4184,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1507 26),Z5196,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2397 u112 112),Z6298,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3163 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4458,Z669,Z669⟩,⟨Z1809,Z5342,Z1809,Z1809⟩,⟨(R u113 Z2622 113),(R (R Z6468 u40 40) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3294 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z970,Z4672,Z970,Z970⟩,⟨Z2016,Z5653,Z2016,Z2016⟩,⟨Z2777,Z6908,Z2777,Z2777⟩,⟨Z3641,(R (R Z7633 u92 92) u94 94),Z3641,Z3641⟩⟩,⟨⟨Z1181,Z5068,Z1181,Z1181⟩,⟨(R Z2210 u47 47),(R Z5797 u102 102),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2961,Z7026,Z2961,Z2961⟩,⟨Z3854,(R Z7731 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4252,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5240,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R (R Z7346 u40 40) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),Z4512,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u68 Z1854 68),Z5376,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6540,Z2667,Z2667⟩,⟨Z3392,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z1051,(R Z4757 u72 72),Z1051,Z1051⟩,⟨Z2095,(R Z5708 u102 102),Z2095,Z2095⟩,⟨Z2806,(R (R Z6951 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3686,(R Z7658 u92 92),Z3686,Z3686⟩⟩,⟨⟨(R u26 Z1295 26),Z5087,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u48 Z2259 48),Z5850,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3012,(R Z7195 u40 40),Z3012,Z3012⟩,⟨(R Z3980 u72 72),(R Z7759 u108 108),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4044 u72 72),(R Z7811 u108 108),(R u65 Z32 65)⟩,⟨(R u26 Z1396 26),Z5143,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2347,(R (R Z6180 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3071,(R Z7234 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z424 1),Z4310,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5274,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R (R Z6396 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3249 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4568,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z5457,Z1923,Z1923⟩,⟨Z2695,(R Z6612 u108 108),Z2695,Z2695⟩,⟨Z3506,(R (R Z7563 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1094,(R Z4836 u72 72),Z1094,Z1094⟩,⟨Z2137,Z5740,Z2137,Z2137⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6990 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3760,(R Z7689 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4146,(R Z7846 u108 108),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨(R u48 Z2364 48),Z6236,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7259,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4368,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨(R u113 Z2574 113),Z6436,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z948,Z4624,Z948,Z948⟩,⟨Z1989,(R Z5599 u102 102),Z1989,Z1989⟩,⟨(R u113 Z2738 113),(R Z6676 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7601,Z3614,Z3614⟩⟩,⟨⟨Z1142,(R (R Z4875 u72 72) u102 102),Z1142,Z1142⟩,⟨(R u74 Z2171 74),Z5771,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2912,(R Z7009 u40 40),Z2912,Z2912⟩,⟨Z3814,(R Z7710 u94 94),Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z251,Z4196,Z251,Z251⟩,⟨(R u26 Z1511 26),Z5201,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6308 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,(R (R Z7317 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z692 u10 10),Z4472,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1815,(R Z5354 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2633 113),(R Z6486 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z985,Z4692,Z985,Z985⟩,⟨Z2027,Z5658,Z2027,Z2027⟩,⟨Z2783,Z6916,Z2783,Z2783⟩,⟨Z3649,(R (R Z7637 u92 92) u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u26 Z1242 26),Z5073,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2229,(R Z5802 u102 102),Z2229,Z2229⟩,⟨Z2977,Z7031,Z2977,Z2977⟩,⟨Z3864,(R Z7741 u40 40),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4266,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5247,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3215,(R Z7389 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),Z4524,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u68 Z1863 68),(R Z5383 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2673,Z6556,Z2673,Z2673⟩,⟨Z3403,(R (R Z7545 u24 24) u88 88),Z3403,Z3403⟩⟩,⟨⟨Z1059,(R Z4766 u72 72),Z1059,Z1059⟩,⟨Z2107,Z5712,Z2107,Z2107⟩,⟨(R u63 Z2815 63),(R (R Z6956 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R (R (R Z7668 u40 40) u92 92) u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u26 Z1303 26),Z5115,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2303,Z5868,Z2303,Z2303⟩,⟨(R Z3016 u90 90),(R (R (R Z7208 u24 24) u40 40) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z3998 u72 72),Z7765,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4008 u72 72),(R Z7789 u108 108),(R u1 Z9 1)⟩,⟨Z1343,(R Z5129 u102 102),Z1343,Z1343⟩,⟨(R Z2318 u47 47),(R (R Z6048 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3037 63),(R (R Z7214 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4276,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1629,(R Z5259 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2529 113),(R (R (R Z6374 u24 24) u40 40) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3226 u94 94),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z754 79),Z4542,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1893,Z5401,Z1893,Z1893⟩,⟨Z2682,Z6572,Z2682,Z2682⟩,⟨Z3458,(R (R (R Z7550 u24 24) u40 40) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z1072,(R Z4777 u72 72),Z1072,Z1072⟩,⟨Z2115,(R Z5719 u102 102),Z2115,Z2115⟩,⟨(R u127 Z2840 127),(R Z6972 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,(R Z7676 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4125,(R (R Z7826 u40 40) u108 108),Z88⟩,⟨(R u26 Z1405 26),Z5150,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u48 Z2352 48),(R Z6192 u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3092,(R (R Z7243 u94 94) u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4332,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1723,(R Z5282 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2546 49),(R Z6406 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,Z5471,Z1933,Z1933⟩,⟨Z2700,(R Z6632 u40 40),Z2700,Z2700⟩,⟨Z3536,(R Z7569 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z1109,(R Z4856 u72 72),Z1109,Z1109⟩,⟨Z2144,Z5751,Z2144,Z2144⟩,⟨Z2891,Z6995,Z2891,Z2891⟩,⟨Z3765,(R Z7695 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4158,Z7852,(R u65 Z221 65)⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨Z2373,Z6260,Z2373,Z2373⟩,⟨(R u63 Z3136 63),(R Z7274 u40 40),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4436 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,Z5311,Z1788,Z1788⟩,⟨(R u49 Z2595 49),(R (R Z6450 u92 92) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z960,Z4644,Z960,Z960⟩,⟨(R (R Z2002 u40 40) u47 47),Z5610,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2750,Z6700,Z2750,Z2750⟩,⟨Z3619,(R Z7614 u40 40),Z3619,Z3619⟩⟩,⟨⟨Z1168,Z5061,Z1168,Z1168⟩,⟨(R u74 Z2182 74),Z5778,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u113 Z2946 113),(R Z7016 u40 40),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3828,(R Z7722 u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z267,Z4230,Z267,Z267⟩,⟨Z1516,Z5211,Z1516,Z1516⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z6332 u108 108),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3195,(R Z7333 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R Z697 u10 10),Z4484,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1826,(R Z5364 u102 102),Z1826,Z1826⟩,⟨Z2647,(R Z6498 u94 94),Z2647,Z2647⟩,⟨Z3327,(R (R (R Z7532 u24 24) u40 40) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z1006 68),Z4724,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),Z5671,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z2797,(R Z6934 u92 92),Z2797,Z2797⟩,⟨Z3671,(R Z7643 u92 92),Z3671,Z3671⟩⟩,⟨⟨(R Z1285 u90 90),(R Z5079 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u48 Z2243 48),(R Z5815 u102 102),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2992,(R Z7183 u108 108),Z2992,Z2992⟩,⟨Z3879,(R (R Z7749 u40 40) u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4018 u72 72),(R Z7800 u40 40),(R u65 Z25 65)⟩,⟨Z1366,Z5136,Z1366,Z1366⟩,⟨Z2330,Z6080,Z2330,Z2330⟩,⟨(R u127 Z3051 127),Z7221,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4286,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5263,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2533 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),(R Z7411 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4547,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,Z5417,Z1911,Z1911⟩,⟨Z2687,Z6588,Z2687,Z2687⟩,⟨Z3488,(R (R Z7555 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1081,(R Z4789 u72 72),Z1081,Z1081⟩,⟨Z2128,(R Z5724 u102 102),Z2128,Z2128⟩,⟨(R u127 Z2849 127),(R Z6980 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R Z7682 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4130,(R Z7835 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1447,(R Z5157 u102 102),Z1447,Z1447⟩,⟨Z2357,Z6204,Z2357,Z2357⟩,⟨Z3099,(R Z7247 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4344,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨(R u49 Z2551 49),Z6414,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z4600 u102 102),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1943,Z5488,Z1943,Z1943⟩,⟨(R u49 Z2712 49),(R Z6648 u40 40),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3566,(R Z7575 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z4861 u72 72),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2153,(R Z5756 u102 102),Z2153,Z2153⟩,⟨Z2902,Z6999,Z2902,Z2902⟩,⟨Z3774,(R Z7701 u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4172,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1504,Z5192,Z1504,Z1504⟩,⟨Z2393,Z6292,Z2393,Z2393⟩,⟨(R u127 Z3153 127),Z7289,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4448,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1798,Z5325,Z1798,Z1798⟩,⟨(R u49 Z2606 49),(R Z6462 u92 92),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z966,Z4656,Z966,Z966⟩,⟨Z2009,(R Z5623 u102 102),Z2009,Z2009⟩,⟨Z2768,Z6904,Z2768,Z2768⟩,⟨Z3635,(R Z7623 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R Z1177 u88 88),Z5065,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2192,(R Z5789 u102 102),Z2192,Z2192⟩,⟨(R u113 Z2955 113),(R Z7020 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3832,(R (R Z7726 u94 94) u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4244,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1520,Z5236,Z1520,Z1520⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z6350 u24 24) u88 88),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3200,(R Z7341 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u74 Z715 74),Z4506,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1847,Z5372,Z1847,Z1847⟩,⟨Z2664,(R (R Z6516 u94 94) u108 108),Z2664,Z2664⟩,⟨Z3375,(R (R Z7537 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z1025,Z4732,Z1025,Z1025⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z5692,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R Z2803 u102 102),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3682,(R Z7648 u92 92),Z3682,Z3682⟩⟩,⟨⟨(R u26 Z1290 26),Z5083,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2250,Z5841,Z2250,Z2250⟩,⟨Z3003,(R (R Z7188 u24 24) u88 88),Z3003,Z3003⟩,⟨Z3886,Z7755,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4032 u72 72),Z7807,(R u65 Z29 65)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5140,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2343,Z6172,Z2343,Z2343⟩,⟨(R u127 Z3062 127),(R (R Z7227 u92 92) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4294,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5268 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3241 63),(R Z7432 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4556 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1919 u102 102),Z5447,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2692,Z6600,Z2692,Z2692⟩,⟨Z3496,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z1085,(R Z4806 u72 72),Z1085,Z1085⟩,⟨Z2134,Z5735,Z2134,Z2134⟩,⟨Z2860,(R Z6984 u94 94),Z2860,Z2860⟩,⟨Z3756,(R Z7686 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4142,(R Z7843 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1470,(R Z5162 u102 102),Z1470,Z1470⟩,⟨(R u48 Z2361 48),Z6222,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R (R Z3120 u92 92) u108 108),Z7253,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4362,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1760 u66 66) u102 102),Z5297,(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,⟨(R u113 Z2571 113),Z6426,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3262 127),(R (R (R (R Z7507 u24 24) u88 88) u92 92) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z917,(R Z4616 u102 102),Z917,Z917⟩,⟨(R Z1948 u40 40),Z5493,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,(R Z7584 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R (R Z1128 u88 88) u94 94),(R Z4867 u72 72),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2168,Z5767,Z2168,Z2168⟩,⟨(R Z2909 u88 88),Z7005,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3799,(R Z7706 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4186,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1508,Z5197,Z1508,Z1508⟩,⟨(R (R Z2398 u102 102) u112 112),Z6300,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3164 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4466,Z671,Z671⟩,⟨Z1812,(R Z5343 u102 102),Z1812,Z1812⟩,⟨(R u113 Z2623 113),(R Z6472 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3295 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z972,Z4676,Z972,Z972⟩,⟨Z2019,(R Z5654 u102 102),Z2019,Z2019⟩,⟨Z2778,Z6911,Z2778,Z2778⟩,⟨Z3642,(R (R Z7634 u92 92) u94 94),Z3642,Z3642⟩⟩,⟨⟨Z1235,Z5070,Z1235,Z1235⟩,⟨(R Z2211 u47 47),(R Z5799 u102 102),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2965,(R Z7027 u108 108),Z2965,Z2965⟩,⟨Z3860,Z7733,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),Z4254,(R (R (R Z299 u66 66) u72 72) u102 102),(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5241,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,(R Z7347 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z728 15),Z4516,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1856,Z5380,Z1856,Z1856⟩,⟨Z2668,(R Z6544 u40 40),Z2668,Z2668⟩,⟨Z3395,(R (R Z7542 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z1052,(R Z4758 u72 72),Z1052,Z1052⟩,⟨Z2096,Z5709,Z2096,Z2096⟩,⟨(R u63 Z2808 63),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3688,(R Z7659 u92 92),Z3688,Z3688⟩⟩,⟨⟨(R u26 Z1297 26),Z5091,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2266 u12 12),Z5851,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3013 u90 90),(R (R (R Z7203 u24 24) u88 88) u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z3984 u72 72),(R Z7761 u108 108),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4046 u72 72),Z7813,(R (R u65 Z34 65) u66 66)⟩,⟨(R u26 Z1398 26),Z5145,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2348,Z6182,Z2348,Z2348⟩,⟨Z3085,(R Z7236 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4318,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5275,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3250 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4572,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1929,Z5462,Z1929,Z1929⟩,⟨Z2696,Z6616,Z2696,Z2696⟩,⟨Z3510,(R (R Z7564 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z1095,(R Z4847 u72 72),Z1095,Z1095⟩,⟨Z2138,Z5741,Z2138,Z2138⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6991 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3761,(R Z7691 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z194,Z4148,(R Z7847 u108 108),Z194⟩,⟨(R Z1494 u94 94),Z5173,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2365,(R (R Z6238 u24 24) u88 88),Z2365,Z2365⟩,⟨Z3124,(R Z7260 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z631 15),Z4422,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1770,Z5304,Z1770,Z1770⟩,⟨(R u113 Z2575 113),Z6438,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z949,Z4628,Z949,Z949⟩,⟨Z1990,Z5601,Z1990,Z1990⟩,⟨(R u113 Z2739 113),(R Z6684 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R Z7605 u40 40),Z3615,Z3615⟩⟩,⟨⟨(R Z1150 u24 24),(R Z4886 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u74 Z2172 74),Z5772,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u49 Z2920 49),Z7010,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3816,(R Z7711 u94 94),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z260,Z4210,Z260,Z260⟩,⟨(R u26 Z1512 26),Z5202,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6312,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,(R (R Z7318 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z693 u10 10),Z4476,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1817,Z5356,Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z6488 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,(R (R Z7527 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z4698,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2028,Z5660,Z2028,Z2028⟩,⟨Z2788,(R (R Z6918 u24 24) u88 88),Z2788,Z2788⟩,⟨Z3651,(R (R (R Z7638 u92 92) u94 94) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z1274,Z5075,Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R Z5805 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u26 Z2978 26),Z7032,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3866,Z7742,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4268,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5248,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,Z7392,Z3217,Z3217⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4528,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1865 u108 108),(R Z5384 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2678,Z6558,Z2678,Z2678⟩,⟨Z3451,(R (R (R Z7546 u24 24) u40 40) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z1063,(R Z4767 u72 72),Z1063,Z1063⟩,⟨Z2108,Z5715,Z2108,Z2108⟩,⟨(R u63 Z2820 63),(R (R Z6957 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3708,(R (R Z7670 u40 40) u92 92),Z3708,Z3708⟩⟩,⟨⟨(R u26 Z1306 26),Z5117,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2304,(R Z5910 u94 94),Z2304,Z2304⟩,⟨(R Z3017 u90 90),(R (R (R Z7210 u24 24) u88 88) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R Z4000 u72 72),Z7774,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4012 u72 72),(R Z7790 u108 108),(R u1 Z15 1)⟩,⟨Z1355,Z5131,Z1355,Z1355⟩,⟨(R Z2319 u47 47),Z6064,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3045 127),(R Z7215 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4278 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1630 u24 24),Z5260,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2530 113),(R (R (R Z6376 u24 24) u40 40) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3227 u94 94),(R (R (R Z7404 u24 24) u40 40) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z755 79),Z4544,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,Z5402,Z1894,Z1894⟩,⟨Z2684,(R Z6576 u40 40),Z2684,Z2684⟩,⟨Z3460,(R (R (R Z7551 u24 24) u40 40) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z1074,(R Z4781 u72 72),Z1074,Z1074⟩,⟨Z2116,(R Z5720 u102 102),Z2116,Z2116⟩,⟨(R u127 Z2841 127),(R Z6974 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3721,(R Z7677 u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R Z7828 u40 40),(R u1 Z104 1)⟩,⟨(R u26 Z1407 26),Z5151,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2353,Z6194,Z2353,Z2353⟩,⟨Z3093,(R Z7244 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),(R Z4334 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1729,(R Z5283 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2547 49),(R Z6408 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3255 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,(R Z4593 u102 102),Z864,Z864⟩,⟨Z1934,Z5472,Z1934,Z1934⟩,⟨(R u49 Z2705 49),(R (R Z6636 u40 40) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,(R (R Z7571 u40 40) u92 92),Z3543,Z3543⟩⟩,⟨⟨Z1112,(R Z4857 u72 72),Z1112,Z1112⟩,⟨Z2147,Z5752,Z2147,Z2147⟩,⟨Z2896,(R Z6996 u108 108),Z2896,Z2896⟩,⟨Z3767,(R Z7696 u94 94),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1501 26),Z5185,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2380,(R Z6276 u108 108),Z2380,Z2380⟩,⟨(R u63 Z3140 63),(R Z7277 u40 40),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4438,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,Z5312,Z1789,Z1789⟩,⟨(R u49 Z2596 49),(R (R Z6452 u92 92) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z961,Z4646,Z961,Z961⟩,⟨Z2004,Z5615,Z2004,Z2004⟩,⟨Z2753,Z6712,Z2753,Z2753⟩,⟨Z3620,(R Z7615 u40 40),Z3620,Z3620⟩⟩,⟨⟨Z1171,Z5062,Z1171,Z1171⟩,⟨(R Z2183 u108 108),Z5781,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z7017 u40 40) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,(R (R Z7723 u94 94) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z270,Z4232,Z270,Z270⟩,⟨(R u26 Z1517 26),Z5215,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6336,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3196,(R Z7335 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u74 Z702 74),Z4488,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1832,Z5366,Z1832,Z1832⟩,⟨Z2652,(R Z6500 u94 94),Z2652,Z2652⟩,⟨Z3328,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u68 Z1012 68),Z4726,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5673 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z2800 u102 102),(R Z6935 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3672,(R Z7644 u92 92),Z3672,Z3672⟩⟩,⟨⟨(R Z1286 u90 90),Z5080,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2245,(R Z5816 u102 102),Z2245,Z2245⟩,⟨Z2994,Z7184,Z2994,Z2994⟩,⟨Z3880,(R Z7750 u40 40),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u72 72),(R Z7801 u40 40),(R u65 Z26 65)⟩,⟨Z1382,Z5137,Z1382,Z1382⟩,⟨Z2339,(R Z6084 u108 108),Z2339,Z2339⟩,⟨(R u127 Z3056 127),(R Z7222 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4288,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5265,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2534 113),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3234 63),(R Z7426 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4548,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1912,Z5432,Z1912,Z1912⟩,⟨Z2688,Z6590,Z2688,Z2688⟩,⟨Z3489,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z1082,(R (R Z4790 u72 72) u102 102),Z1082,Z1082⟩,⟨Z2130,Z5729,Z2130,Z2130⟩,⟨(R u127 Z2850 127),(R Z6981 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R Z7683 u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R Z7836 u108 108),(R u65 Z126 65)⟩,⟨Z1452,(R Z5158 u102 102),Z1452,Z1452⟩,⟨Z2358,Z6212,Z2358,Z2358⟩,⟨Z3108,Z7248,Z3108,Z3108⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4350,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1736,Z5292,Z1736,Z1736⟩,⟨(R u113 Z2568 113),Z6418,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z913 u66 66),(R Z4604 u102 102),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1944,Z5489,Z1944,Z1944⟩,⟨(R u49 Z2717 49),(R Z6652 u40 40),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3572,(R Z7576 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z1125 u88 88),(R Z4862 u72 72),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2158 u10 10),(R Z5759 u102 102),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2906,Z7000,Z2906,Z2906⟩,⟨Z3793,(R Z7702 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4178,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1505 26),Z5193,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6294 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3154 127),Z7290,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4450,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,Z5340,Z1799,Z1799⟩,⟨(R u49 Z2610 49),(R Z6464 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z967,Z4664,Z967,Z967⟩,⟨Z2010,Z5636,Z2010,Z2010⟩,⟨Z2773,(R Z6905 u92 92),Z2773,Z2773⟩,⟨Z3637,Z7627,Z3637,Z3637⟩⟩,⟨⟨(R Z1179 u88 88),Z5066,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2197,(R Z5795 u102 102),Z2197,Z2197⟩,⟨(R u113 Z2956 113),Z7023,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3842,(R Z7728 u94 94),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z4248,(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5237,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3201,(R Z7342 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4508,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u68 Z1848 68),(R Z5373 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,(R Z6520 u94 94),Z2665,Z2665⟩,⟨Z3378,(R (R (R Z7539 u24 24) u40 40) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z1046,(R Z4751 u72 72),Z1046,Z1046⟩,⟨Z2083,Z5700,Z2083,Z2083⟩,⟨(R Z2804 u102 102),(R (R Z6949 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3683,(R Z7650 u92 92),Z3683,Z3683⟩⟩,⟨⟨(R u26 Z1292 26),Z5085,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u48 Z2253 48),Z5845,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3005,(R Z7190 u92 92),Z3005,Z3005⟩,⟨Z3930,Z7757,Z3930,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4038 u72 72),(R Z7808 u108 108),(R u65 Z30 65)⟩,⟨(R Z1393 u75 75),Z5141,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2344,Z6176,Z2344,Z2344⟩,⟨(R u127 Z3063 127),(R Z7230 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4302,Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5270,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7437 u40 40) u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4560,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),Z5454,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2693,(R Z6604 u40 40),Z2693,Z2693⟩,⟨Z3498,(R (R Z7561 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1086,(R Z4827 u72 72),Z1086,Z1086⟩,⟨Z2135,Z5736,Z2135,Z2135⟩,⟨Z2870,(R Z6986 u94 94),Z2870,Z2870⟩,⟨Z3758,(R Z7687 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4144,(R Z7844 u108 108),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1471,(R Z5163 u102 102),Z1471,Z1471⟩,⟨(R u48 Z2362 48),Z6228,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R (R Z3121 u92 92) u108 108),Z7254,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨(R (R Z1761 u66 66) u102 102),Z5298,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u113 Z2572 113),(R Z6432 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z922,(R Z4618 u102 102),Z922,Z922⟩,⟨(R Z1950 u40 40),(R Z5589 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2732 113),Z6669,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,(R Z7587 u94 94),Z3595,Z3595⟩⟩,⟨⟨Z1129,(R (R Z4869 u72 72) u102 102),Z1129,Z1129⟩,⟨(R u74 Z2169 74),Z5768,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2910 u88 88),Z7007,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3810,(R (R Z7707 u94 94) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z244,Z4188,Z244,Z244⟩,⟨Z1509,(R Z5199 u102 102),Z1509,Z1509⟩,⟨(R Z2399 u102 102),(R Z6302 u92 92),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3165 127),(R (R (R Z7313 u24 24) u40 40) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z679,Z4468,Z679,Z679⟩,⟨Z1813,Z5350,Z1813,Z1813⟩,⟨(R u113 Z2624 113),(R (R Z6476 u92 92) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7524 u24 24) u40 40) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z974,Z4682,Z974,Z974⟩,⟨Z2024,Z5656,Z2024,Z2024⟩,⟨Z2779,Z6913,Z2779,Z2779⟩,⟨Z3644,(R (R Z7635 u92 92) u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u26 Z1236 26),Z5071,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2212 u47 47),(R Z5800 u102 102),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u26 Z2969 26),(R Z7029 u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3861,Z7739,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z300,Z4262,Z300,Z300⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5244,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2520 49),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3211,(R (R Z7348 u94 94) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),(R Z4518 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1857 68),Z5381,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,Z6548,Z2670,Z2670⟩,⟨Z3397,(R (R Z7543 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z1057,(R (R Z4759 u72 72) u102 102),Z1057,Z1057⟩,⟨Z2104,Z5710,Z2104,Z2104⟩,⟨(R u63 Z2811 63),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R Z7664 u92 92),Z3697,Z3697⟩⟩,⟨⟨(R u26 Z1299 26),(R Z5093 u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨(R Z3014 u90 90),(R (R (R Z7204 u24 24) u88 88) u94 94),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨(R Z3986 u72 72),(R Z7762 u108 108),(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4048 u72 72),(R (R Z7823 u40 40) u108 108),(R u1 Z41 1)⟩,⟨Z1399,Z5146,Z1399,Z1399⟩,⟨(R u48 Z2349 48),Z6184,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3086,(R Z7237 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R Z429 u10 10),Z4322,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5276,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7494 u24 24) u40 40) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4578,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1930,Z5463,Z1930,Z1930⟩,⟨Z2697,Z6618,Z2697,Z2697⟩,⟨Z3517,(R (R Z7565 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1096,(R Z4849 u72 72),Z1096,Z1096⟩,⟨Z2139,Z5742,Z2139,Z2139⟩,⟨(R (R Z2885 u24 24) u40 40),Z6992,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3762,(R (R Z7692 u94 94) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4152,(R Z7848 u108 108),(R u1 Z200 1)⟩,⟨(R Z1495 u94 94),Z5175,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2366,(R (R Z6240 u24 24) u88 88),Z2366,Z2366⟩,⟨(R u63 Z3126 63),Z7262,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1772,Z5305,Z1772,Z1772⟩,⟨(R u113 Z2576 113),Z6444,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z950,Z4630,Z950,Z950⟩,⟨(R (R Z1998 u40 40) u47 47),Z5606,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u113 Z2743 113),(R Z6688 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z7608,Z3616,Z3616⟩⟩,⟨⟨(R Z1153 u24 24),(R Z4887 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2179,Z5773,Z2179,Z2179⟩,⟨(R u49 Z2932 49),(R Z7011 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3817,(R (R Z7714 u40 40) u94 94),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z261,(R Z4220 u102 102),Z261,Z261⟩,⟨(R u26 Z1513 26),Z5203,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6316,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3185,(R Z7320 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R Z694 u10 10),(R Z4478 u102 102),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1818,Z5358,Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z6492 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,(R (R Z7528 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),Z4704,(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z2029,Z5661,Z2029,Z2029⟩,⟨Z2790,(R Z6920 u92 92),Z2790,Z2790⟩,⟨Z3654,(R (R Z7639 u92 92) u94 94),Z3654,Z3654⟩⟩,⟨⟨Z1280,Z5076,Z1280,Z1280⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z5806 u102 102),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u26 Z2981 26),(R (R Z7174 u24 24) u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3874,(R Z7743 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4270,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1606,Z5255,Z1606,Z1606⟩,⟨(R u113 Z2526 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3220,Z7395,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z748 79),Z4530,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5385 u102 102),Z1871,Z1871⟩,⟨Z2679,Z6564,Z2679,Z2679⟩,⟨Z3452,(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1064,(R Z4768 u72 72),Z1064,Z1064⟩,⟨Z2110,Z5716,Z2110,Z2110⟩,⟨(R u63 Z2826 63),(R (R Z6958 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3710,(R (R Z7672 u40 40) u92 92),Z3710,Z3710⟩⟩,⟨⟨(R u26 (R Z1311 u10 10) 26),(R Z5118 u102 102),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2313,Z5914,Z2313,Z2313⟩,⟨Z3018,(R (R Z7211 u24 24) u88 88),Z3018,Z3018⟩,⟨(R Z4002 u72 72),Z7775,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28055 ok28055)
